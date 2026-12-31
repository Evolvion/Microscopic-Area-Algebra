"""Convert the REVTeX article into a linked, offline MathML reader."""
from hashlib import sha256
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
LABEL = r"\\label\{([^}]+)\}"
DISPLAY = r"\\begin\{(equation|align\*?|multline\*?|gather\*?|table\*?|figure\*)\}.*?\\end\{\1\}"
TOKENS = re.compile(DISPLAY + r"|\\\[.*?\\\]|\\(?:section|subsection|subsubsection)\{[^{}]*\}(?:\s*" + LABEL + r")?",re.S)
CLAIM = r"(theorem|proposition|lemma|corollary|example)"
DEMO = {key:topic for topic,keys in {
    "rim":"scan-rim",
    "scan":"sec-intro fig-scan scan-main energy-single energy-budget scan-exponential scan-explicit scan-scalar",
    "geodesic":"sec-geodesic ads-response ads-main ads-price ads-pairing ads-cross ads-overlap",
    "nonlinear":"sec-curvature curve-states curve-target curve-main curve-price curve-limit curve-vector curve-dual curve-inverse curve-witness curve-many sec-nonlinear br-chord br-main br-estimate br-kernel",
    "uniform":"sec-allpulses all-tests all-weights all-main all-price all-bounds all-limits all-one app-pulses sec-wardpair all-wick all-ward all-gram sec-greenpair all-bessel all-hankel all-vector sec-allunique all-dual all-energy sec-alluniform all-uniform sec-allpoint all-source all-smooth all-example all-point",
    "orbit":"sec-orbit orb-law orb-tests orb-main orb-price orb-gap sec-noise noise-main noise-law app-orbit sec-orbanchor orb-anchor sec-orbward orb-ward orb-generate sec-orbsum orb-bessel orb-sum orb-total sec-orblimit orb-graph orb-cayley orb-action sec-orbunit orb-unit sec-orbnoise noise-kernel noise-bound",
    "thermal":"sec-orbthermal orb-kms orb-thermal",
    "current":"sec-orbcurrent orb-current orb-compression orb-domain orb-local orb-wick orb-affine orb-saturation orb-dual orb-share",
    "profiles":"sec-shape noise-arc noise-single noise-constant noise-mixed noise-gram",
    "packet":"loss-window sec-direct loss-direct loss-squeeze loss-floor loss-eliminate sec-finitepacket cert-packet cert-bounds finite-nat finite-loss finite-even micro-binaryloss app-packet cert-profile cert-inputs",
    "cuts":"joint-universal sec-microscopic micro-slope micro-nested micro-floor micro-cost sec-binary micro-binary micro-rate sec-cutcode code-norm code-main code-distance code-gap code-energy code-compression sec-joint joint-main joint-error joint-sharp joint-budget",
    "sectors":"app-many joint-many many-limit many-trace many-finite",
    "band":"sec-band band-main band-inf band-transition band-limit band-toy fig-band band-match sec-bounded budget-class budget-packet budget-main budget-upper budget-lower budget-variance",
    "parents":"par-section par-local par-one par-localbound par-ratio par-eps par-huygens par-lag par-sharp",
    "radii":"sec-radial sec-matrix th-radial th-equalizer eq-row eq-duality eq-Z eq-log eq-solve tab-uniform",
    "pair":"sec-correlated eq-gamma th-correlated ex-two",
}.items() for key in keys.split()}
def require(test, reason):
    if not test:
        raise ValueError(reason)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc","-f",source,"-t",target,"--wrap=none",*opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:2000])
    return job.stdout


def references(cited):
    bib=(PAPER / "references.tex").read_text().split(r"\end{thebibliography}")[0]
    parts=re.split(r"\\bibitem\{([^}]+)\}",bib)[1:]
    entries=dict(zip(parts[::2],parts[1::2]))
    require(set(entries)==set(cited), "Reference mismatch")
    rows=[]
    for key,n in sorted(cited.items(),key=lambda x:x[1]):
        rec=entries[key].strip()
        rec=re.sub(r"\\entrydoi\{([^}]+)\}",r"\\href{https://doi.org/\1}{doi:\1}",rec)
        rec=re.sub(r"\\arxiv\{([^}]+)\}",r"\\href{https://arxiv.org/abs/\1}{arXiv:\1}",rec)
        rows.append((n,rec))
    html=pandoc("\n\n".join(r for _,r in rows),"latex","html5","--math-method=mathml")
    lines=re.findall(r"<p>(.*?)</p>",html,re.S)
    require(len(lines)==len(rows),"Check the printed bibliography")
    items=[f'<li id="ref-{n}">{txt}</li>' for (n,_),txt in zip(rows,lines)]
    return '<section id="references"><h2>References</h2><ol>'+"\n".join(items)+'</ol></section>'


def article_source(name):
    """Expand local inputs, keeping the EOS punctuation of each display."""
    src = (PAPER / (name+".tex")).read_text()
    if name == "article":
        src=src.replace(r"\input{references}","").replace(r"\input{layout}","")
        src=src[:src.index(r"\edef\lastmain")]+r"\appendix"+"\n"+src[src.index(r"\input{supplement}"):]
    return re.sub(r"\\input\{([^}]+)\}",lambda m:"\n"+article_source(m[1])+"\n",src)


def anchor(name):
    return name.replace(":","-")


class Reader:
    def __init__(self, markers, pdf, notes, library):
        self.stem = "article"
        self.file = "letter.html"
        self.pdf = pdf
        self.tex=article_source(self.stem)
        self.name,self.email,self.date=[re.search(r"\\"+k+r"\{([^}]+)\}",self.tex)[1]
                                      for k in ("author","email","date")]
        self.title=re.search(r"\\newcommand\{\\fulltitle\}\{([^}]+)\}",self.tex)[1]
        labels,self.cited=markers
        self.page_counts = {pdf:labels["LastPage"][1]}
        self.labels={k:(n,str(page)) for k,(n,page) in labels.items() if ":" in k}
        self.notes,self.library=notes,library
        self.used, self.topics, self.data, self.images = set(),{},{},{}
        self.units,self.links,self.toc,self.menu,self.eqs=[],[],[],[],[]
        self.appendix=False
        self.claims,self.par,self.sub=0,0,0
        self.section=self.topic="abstract"
        self.heading=self.number="Abstract"

    def protect(self,html):
        self.links.append(html)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def unit(self,source):
        def link(m):
            name=m[2]
            number=self.labels[name][0]
            return self.protect(f'<a href="#{anchor(name)}">{esc(number)}</a>')

        def cite(m):
            nums=[self.cited[s.strip()] for s in m[2].split(",")]
            detail=", "+esc(m[1].replace("~"," ").replace("--","–")) if m[1] else ""
            return self.protect('<span class="citation">['+", ".join(
                f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>' for n in nums)+detail+']</span>')

        s=re.sub(r"\n\s*\n", "\n", re.sub(LABEL,"",source))
        s=re.sub(r"\\eqref\{([^}]+)\}",r"(\\ref{\1})",s)
        s=re.sub(r"\\(ref)\{([^}]+)\}",link,s)
        s=re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}",cite,s)
        s=re.sub(r"\\rm\s+([a-zA-Z]+)",r"\\mathrm{\1}",s)
        s=re.sub(r"\\hspace\{\d+mm\}",r"\\qquad ",s)
        s=re.sub(r"\\\\\[-?\d+pt\]",r"\\\\",s)
        s=s.replace(r"\nonumber","").replace(r"\notag","").replace(r"\noindent","")
        if s.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather")):
            kind=re.match(r"\\begin\{([^}]+)\}",s)[1]
            s=s[len(r"\begin{"+kind+"}"):-len(r"\end{"+kind+"}")].strip()
            if kind.startswith(("align","gather","multline")):
                nested="aligned" if "align" in kind else "gathered"
                s=r"\begin{"+nested+"}"+s+r"\end{"+nested+"}"
            s=r"\["+s+r"\]"
        if s.startswith(r"\["):
            s=s.replace(r"\hline","")
        s=s.replace(r"\qedhere","").replace(r"\smallskip","")
        require(s.strip(),"Empty passage in "+source)
        self.units.append(s.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self,doc):
        marker="ZZFIELDBREAKZZ"
        tex="\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        html=pandoc(tex+"\n\\end{document}", "latex","html5","--math-method=mathml")
        parts=html.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units),f"Converted {len(parts)}/{len(self.units)} blocks")
        result=[]
        for part,raw in zip(parts,self.units):
            txt=part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:140]} / {txt[:140]}")
            require(txt.count('<math display="inline"')==raw.count("$")//2,"Inline math "+raw[:140])
            require(txt.count('<math display="block"')==int(raw.startswith(r"\[")), "Display math "+raw[:120])
            require('class="math ' not in txt and "data-reference=" not in txt,"Unconverted "+raw)
            txt=txt[3:-4].replace("<mtable>",'<mtable displaystyle="true">')
            txt=re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            result.append(txt)
        return re.sub(r"ZZUNIT(\d+)ZZ",lambda m:result[int(m[1])],doc)

    def table(self,src,loc):
        raw=src.split(r"\begin{tabular}",1)[1].split("\n",1)[1].split(r"\end{tabular}")[0]
        raw=re.sub(r"\\cline\{[^}]+\}","",raw)
        head,body=raw.replace(r"\toprule","").replace(r"\bottomrule","").split(r"\midrule",1)
        def rows(chunk):
            return [r.strip().split("&") for r in chunk.replace(r"\midrule","").split(r"\\") if r.strip()]
        columns=len(rows(body)[0])
        def render(chunk,header):
            items=[]
            for row in rows(chunk):
                width,cells=0,[]
                for item in row:
                    span=re.fullmatch(r"\\multicolumn\{(\d+)\}\{c\}\{(.*)\}",item.strip())
                    width+=int(span[1]) if span else 1
                    value=self.unit(span[2] if span else item) if item.strip() else ""
                    if not header:
                        cells.append(f"<td>{value}</td>")
                    elif span:
                        cells.append(f'<th scope="colgroup" colspan="{span[1]}">{value}</th>')
                    else:
                        cells.append(f'<th scope="col">{value}</th>')
                require(width==columns,f"{loc} column count in {row}")
                items.append("<tr>"+"".join(cells)+"</tr>")
            return "".join(items)
        return (f'<div class="table" tabindex="0" role="region" aria-label="{loc}"><table><thead>'
                +render(head,True)+'</thead><tbody>'+render(body,False)+'</tbody></table></div>')

    def new_section(self,text):
        title=" ".join(re.sub(LABEL,"",text).strip().split("{",1)[1][:-1].split())
        label=re.search(LABEL,text)
        if text.startswith(r"\sect"):
            require(label is not None, "Missing section label")
            self.section=anchor(label[1])
            n=self.labels[label[1]][0]
            self.topic=self.section
            self.number=("Appendix " if self.appendix else "Section ")+n
            self.sub=0
            name=self.section
            self.toc.append((self.section,n,self.notes[name][0]))
            self.used.add(name)
            self.menu.append((self.section,self.number+" · "+title))
            self.heading=title
            return f'<h2 id="{self.section}"><span>{self.number}</span>{esc(title)}</h2>'
        child = text.startswith(r"\subsubsection")
        if child:
            self.detail += 1
        else:
            self.sub += 1
            self.detail = 0
            self.part = self.section
        postfix = f"-item{self.detail}" if child else ""
        slug=anchor(label[1]) if label else f"{self.section}-sub{self.sub}{postfix}"
        self.topic=slug if slug in self.notes else self.part
        if not child:
            self.part = self.topic
        self.used.add(self.topic)
        self.heading=title
        n=self.labels[label[1]][0] if label else self.toc[-1][1]+"."+str(self.sub)+(f".{self.detail}" if child else "")
        self.menu.append((slug,"　"+n+" "+title))
        return f'<h3 id="{slug}"><span class="subno">{n}</span>{esc(title)}</h3>'

    def passage(self,src):
        label=re.search(LABEL,src)
        which=anchor(label[1]) if label else None
        page=self.labels[label[1]][1] if label else None
        require(len(re.findall(LABEL,src))<=1,"Multiple labels in "+src[:140])
        category="prose"
        if src.startswith(r"\begin{figure*}"):
            loc="Figure "+self.labels[label[1]][0]
            category="figure"
            caption=self.unit(re.search(r"\\caption\{(.*?)\}\\label",src,re.S)[1])
            file, height, alt = {
                "fig-scan": ("scan",228,"The rim crossing, two area profiles and the spacelike frequencies outside the energy cones."),
                "fig-band": ("interpolation",252,"Matching a frequency of three with frequencies between one and two. As the order rises from zero to eight, the error at one falls below one ten-thousandth while the squared norm exceeds a trillion."),
            }[which]
            content=(f'<figure><img src="guide/{file}.svg" width="992" height="{height}" '
                     f'style="max-width:100%;height:auto" alt="{esc(alt)}">'
                     f'<figcaption>{loc}. {caption}</figcaption></figure>')
        elif src.startswith((r"\begin{table}",r"\begin{table*}")):
            loc="Table "+self.labels[label[1]][0]
            category="figure"
            caption=self.unit(re.search(r"\\caption\{(.*?)\}\\label",src,re.S)[1])
            content=f"<figure>{self.table(src,loc)}<figcaption>{loc}. {caption}</figcaption></figure>"
        elif src.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather",r"\[")):
            number=self.labels[label[1]][0] if label else ""
            if number:
                self.eqs.append(number)
            loc=f"Equation ({number})" if number else "Formula · "+self.heading
            counter=f'<span class="num">({number})</span>' if number else ""
            content=(f'<div class="formula"><div class="display" tabindex="0" role="group" '
                     f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category="equation"
        else:
            claim=re.match(r"\\begin\{"+CLAIM+r"\}(?:\[([^\]]+)\])?",src)
            if claim:
                loc=claim[1].title()+" "+self.labels[label[1]][0]
                title=self.notes[which][0]
                src=r"\emph{"+loc+(" ("+claim[2]+")" if claim[2] else "")+".} "+src[claim.end():]
                self.claims+=1
                category="claim"
                self.menu.append((which,"　"+loc+" · "+title))
            elif self.section=="abstract":
                which="abstract" if "abstract" not in self.data else None
                category="summary"
                loc,page=self.number,"1"
            else:
                self.par+=1
                loc=self.number+" · Passage "+str(self.par)
            content="<p>"+self.unit(src)+"</p>"
        if not which:
            which="p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            if which in self.data:
                which+="-"+str(len(self.data))
        require(which not in self.data,"Duplicate anchor "+which)
        key=which if which in self.notes else self.topic
        if key not in self.topics:
            title,note,target=self.notes[key]
            self.used.add(key)
            topic=dict(title=title,note=note)
            if target.startswith("checks/"):
                require((HERE.parent/target).is_file(),"Unknown computation "+target)
                topic["certificate"]=target[7:]
            elif target!="-":
                topic["module"],topic["direct"]=self.library.target(target)
            self.topics[key]=topic
        item=dict(label=loc,topic=key,section=self.section)
        if key in DEMO:
            item["demo"]=DEMO[key]
        if page:
            item["page"]=page
        self.data[which]=item
        return (f'<div id="{which}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        text=self.tex.split(r"\maketitle")[1].split(r"\end{document}")[0]
        text=text.replace(r"\bookmarksetup{startatroot}","")
        src=self.tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]+"\n\n"+text
        src=src.replace(r"\appendix","\n\nAPPENDIX\n\n")
        src=re.sub(r"(?=\\begin\{"+CLAIM+r"\})","\n\n",src)
        src=re.sub(r"\\end\{(?:theorem|lemma|proposition|corollary|example|proof)\}","\n\n",src)
        src=re.sub(r"\\begin\{proof\}(?:\[([^\]]+)\])?",
                   lambda m:"\n\n"+r"\emph{"+(m[1] or "Proof")+".} ",src)
        src=re.sub(r"\\lead\{([^}]+)\}",r"\n\n\\emph{\1} ",src)
        src=src.replace(r"\begin{itemize}","").replace(r"\end{itemize}","")
        src=src.replace(r"\begin{enumerate}","").replace(r"\end{enumerate}","")
        src=src.replace(r"\item ", "\n\n• ")
        src=src.replace(r"\smallskip","").replace(r"\noindent","")
        src=src.replace(r"\(", "$").replace(r"\)", "$")
        self.raw_count=re.sub(r"\\begin\{picture\}.*?\\end\{picture\}", "", src, flags=re.S).count("$")//2
        chunks=[]
        def prose(raw):
            for par in re.split(r"\n\s*\n",raw.strip()):
                if par.strip()=="APPENDIX":
                    self.appendix=True
                elif par.strip():
                    chunks.append(self.passage(par.strip()))
        end=0
        for match in TOKENS.finditer(src):
            prose(src[end:match.start()])
            text=match[0]
            if text.startswith((r"\sect",r"\subsect",r"\subsubsect")):
                chunks.append(self.new_section(text))
            else:
                chunks.append(self.passage(text))
            end=match.end()
        prose(src[end:])
        require(self.eqs==[str(i) for i in range(1,249)], "Numbering mismatch "+str(self.eqs))
        require(self.claims==51,"Claim mismatch "+str(self.claims))
        require(len(self.toc)==20,"Section mismatch "+str(self.toc))
        content=self.mathml("\n".join(chunks))
        require(content.count('<math display="inline"')==self.raw_count, "Lost inline math")
        require(content.count('<math display="block"')==sum(s.startswith(r"\[") for s in self.units),"Lost display math")
        return content+"\n"+references(self.cited)

    def render(self,header):
        start=self.heading
        body=self.body()
        toc=f'<a href="#abstract">{start}</a>'+''.join(
            f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in self.toc)
        toc+='<a href="#references">References</a>'
        menu=''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in self.menu)
        template=(HERE/"reader.template").read_text()
        payload=json.dumps(dict(items=self.data,topics=self.topics,file=self.file,pdf=self.pdf),
                           ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
        intro="""<h2>Where to begin</h2>
<p>Select a passage for its explanation, LaTeX source and related proof links.</p>
<a href="#scan-rim">What happens at the rim?</a>
<a href="#scan-main">What does a scan cost?</a>
<a href="#micro-nested">Can nested areas be central?</a>
<a href="#ads-main">How sharp can length be?</a>
<a href="#orb-main">What fixes the full price?</a>
<a href="#orb-compression">Why does the norm survive?</a>
<a href="#orb-dual">Which algebra is the dual?</a>
<a href="lean/COVERAGE.md">What does Lean check?</a>
<hr>
<details><summary>Waves and recovery</summary>
<a href="#energy-single">Use the finite-packet bound</a>
<a href="#energy-physical">Restore the physical energy scale</a>
<a href="#scan-vector">Follow the quantum recovery step</a>
<a href="#scan-packet">Build the standing packet</a>
<a href="#stencil-nodes">Interpolate across the rim</a>
<a href="#loss-direct">Remove the unknown variance</a>
<a href="#loss-window">Check the allowed area fluctuations</a>
<a href="#cert-packet">Check one gravitational packet</a>
<a href="#finite-nat">Test one nat of radiation</a>
<a href="#tab-scan">Check bounds at larger errors</a>
<a href="#cone-finite">Use three spatial positions</a>
<a href="#scan-sample">Use a single pair of states</a>
<a href="#scan-upper">Check the scalar construction</a>
</details>
<details><summary>Lengths and fluctuations</summary>
<a href="#curve-main">Measure a second derivative</a>
<a href="#all-main">Test every exterior pulse</a>
<a href="#all-limits">Compare the two limits</a>
<a href="#br-main">Recover a finite classical length change</a>
<a href="#noise-main">Find the least vacuum variance</a>
<a href="#orb-action">See what locality fixes on the orbit</a>
<a href="#noise-arc">Compare flat and arcsine profiles</a>
</details>
<details><summary>Cuts and readouts</summary>
<a href="#micro-binary">Compare two binary areas</a>
<a href="#code-main">Follow the code construction</a>
<a href="#code-energy">Limit the energy of the test</a>
<a href="#joint-sharp">Test any commuting pair of readouts</a>
<a href="#joint-universal">See the universal binary limit</a>
<a href="#band-main">Find the energy cost in a fixed band</a>
<a href="#budget-main">Build the bounded radiation readout</a>
<a href="#budget-scalar">Verify the scalar variance</a>
</details>
<details><summary>Nesting and radii</summary>
<a href="#scan-grid">Compare finite grids</a>
<a href="#scan-locality">Derive compatible expectations</a>
<a href="#scan-finite">Test two states on a finite algebra</a>
<a href="#alg-bits">Test nesting with three bits</a>
<a href="#par-one">Check what one parent forces</a>
<a href="#th-prep">Construct a shared state</a>
<a href="#th-contrast">Test the vacuum variance</a>
<a href="#th-equalizer">Solve the allocation problem</a>
<a href="#ex-two">Compare two radii</a>
<a href="#th-repair">Pay the fourth-order cost</a>
</details>"""
        editions=f'<a href="{self.pdf}">Article PDF</a><a href="#app-information">Appendices</a><a href="paper/article.tex">LaTeX source</a><a href="lean.html">Lean proofs</a>'
        values={"HEADER":header,"BODY":body,"TITLE":esc(self.title),"NAME":esc(self.name),
                "DATE":esc(self.date),"EMAIL":esc(self.email),"START":start,"SOURCE":self.stem,
                "TOC":toc,"MENU":menu,"COUNT":str(len(self.eqs)),"MAP":payload,
                "EXAMPLE":self.labels["eq:solve"][0],"INTRO":intro,"EDITIONS":editions}
        for key,thing in values.items():
            template=template.replace("@@"+key+"@@",thing)
        ids=set(re.findall(r' id="([^"]+)"',template))
        keys={anchor(k) for k in self.labels}
        require(keys<=ids, "Missing anchor "+str(keys-ids))
        require(self.used == self.notes.keys(), "Unused notes "+str(self.notes.keys()-self.used))
        print(f"{self.file} · {len(self.data)} passages, {len(self.eqs)} equations, "
              f"{self.claims} result{'s' if self.claims!=1 else ''}, {len(self.cited)} references.")
        return template
