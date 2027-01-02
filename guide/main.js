/* Offline calculations alongside the article. */
(() => {
  'use strict';
  const byID = id => document.getElementById(id);
  const write = (id, value) => { byID(id).textContent = value; };
  const percent = x => (100*x).toFixed(2)+'%';
  const text = (x,y,label,anchor='middle') =>
    '<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'">'+label+'</text>';
  const axis = (x1,y1,x2,y2,style='axis') =>
    '<path class="'+style+'" d="M'+x1+' '+y1+'L'+x2+' '+y2+'"/>';

  // Orthographic grid on a unit ball. The rays lie in the plane through its centre.
  function drawBall() {
    const radius=96, tilt=0.28;
    const paths=['',''];
    function gridLine(point) {
      let last=-1;
      for (let j=0; j<=144; ++j) {
        const [u,v]=point(j*Math.PI/72);
        const x=Math.cos(u)*Math.sin(v), y=Math.sin(u), z=Math.cos(u)*Math.cos(v);
        const front=Number(z*Math.cos(tilt)>y*Math.sin(tilt));
        paths[front]+=(front===last?'L':'M')+(radius*x).toFixed(2)+' '+
          (radius*(y*Math.cos(tilt)+z*Math.sin(tilt))).toFixed(2);
        last=front;
      }
    }
    for (let k=0; k<12; ++k) gridLine(t=>[t,k*Math.PI/12]);
    for (let k=-5; k<=5; ++k) gridLine(t=>[k*Math.PI/12,t]);
    byID('meridians').innerHTML='<path opacity=".2" d="'+paths[0]+'"/><path d="'+paths[1]+'"/>';
  }

  // Equation (2). The parent radius is 20, so N_R(0) = 10.
  function rimExperiment() {
    drawBall();
    const offset=byID('rim-offset'), times=document.querySelectorAll('.times button');
    let t=0;
    const edge=()=>Math.sqrt(1-t*t)-1;
    const response=s=>Math.max(0,-s-(s*s+t*t)/2)/10;
    const x=s=>437+420*s, y=s=>222-8000*response(s);
    function update() {
      const s=Number(offset.value), cut=edge(), hit=Math.abs(s-cut)<1e-8;
      const pos=hit?'On the rim':s<cut?'Inside the ball':'Outside the ball';
      const value=hit?0:response(s);
      byID('unit-ball').setAttribute('transform','translate('+(34+96*(1+s))+' 126)');
      byID('ray-up').setAttribute('y',126-96*t);
      byID('ray-down').setAttribute('y',126+96*t);
      byID('ray-down').setAttribute('visibility',t===0?'hidden':'visible');
      // The nonzero arc is exactly quadratic. Its control point is the
      // intersection of the endpoint tangents in the plot coordinates.
      const arc='M332 '+y(-.25)+'Q'+((332+x(cut))/2)+' '+(y(-.25)+300*(cut+.25))+
        ' '+x(cut)+' 222H542';
      byID('rim-response').setAttribute('d',arc);
      byID('rim-fill').setAttribute('d',arc+'H332Z');
      byID('rim-slice').setAttribute('d','M'+x(s)+' 30V222');
      byID('rim-reading').setAttribute('x',x(s));
      byID('rim-reading').setAttribute('y',y(s));
      const label=s.toFixed(4).replace(/0+$/,'').replace(/\.$/,'').replace(/^-0$/,'0').replace('-','−');
      const fraction=value>0 && value<.000005?'<0.001%':(100*value).toFixed(3)+'%';
      write('rim-value',label);
      write('rim-cost',fraction);
      write('rim-position',pos);
      offset.setAttribute('aria-valuetext',label+', '+pos.toLowerCase()+', response '+fraction);
      write('rim-description','At time '+t+' the rays are '+pos.toLowerCase()+
        '. At offset '+label+' the response is '+fraction+' of the parent radiative cost.');
    }
    for (const button of times) button.addEventListener('click',()=>{
      t=Number(button.dataset.time);
      for (const choice of times) choice.setAttribute('aria-pressed',String(choice===button));
      update();
    });
    byID('at-rim').addEventListener('click',()=>{
      offset.value=String(edge());
      update();
    });
    offset.addEventListener('input',update);
    update();
  }
  rimExperiment();

  // Orthogonal projection in the band [1,2]. Evaluate its Fourier integral
  // by the spherical Bessel series to avoid subtracting large coefficients.
  function band() {
    const n = Number(byID('order').value);
    const legendre = [1,3];
    for (let m=2; m<=n; ++m)
      legendre[m]=(3*(2*m-1)*legendre[m-1]-(m-1)*legendre[m-2])/m;
    const values=legendre.slice(0,n+1);
    const norm=values.reduce((sum,p,m)=>sum+(2*m+1)*p*p,0);
    function sample(u) {
      let leading=1, re=0, im=0;
      const x=u/2;
      for (let m=0; m<=n; ++m) {
        if (m>0) leading*=x/(2*m+1);
        let term=leading, bessel=term;
        for (let d=1; d<=18; ++d) {
          term*=-x*x/(2*d*(2*m+2*d+1));
          bessel+=term;
        }
        const amplitude=(2*m+1)*values[m]*bessel, angle=3*x+m*Math.PI/2;
        re+=amplitude*Math.cos(angle);
        im+=amplitude*Math.sin(angle);
      }
      return [u,re,im];
    }
    const points=Array.from({length:271},(_,i)=>sample((i-135)/60));
    const radius=Math.max(1,Math.ceil(Math.max(...points.map(p=>Math.abs(p[1])))));
    const x=u=>253+u*94, y=v=>109-v*91/radius;
    let s='';
    for (let i=-2; i<=2; ++i)
      s+=axis(x(i),12,x(i),206)+text(x(i),226,String(i));
    for (const v of [-radius,0,radius])
      s+=axis(41,y(v),465,y(v))+text(31,y(v)+5,String(v),'end');
    s+=text(469,226,'u')+axis(x(1),12,x(1),206,'guide');
    for (const goal of [true,false]) {
      const curve=points.map(([u,f])=>x(u).toFixed(2)+' '+y(goal?Math.cos(3*u):f).toFixed(2)).join('L');
      s+='<path class="trace '+(goal?'sea"':'orange" stroke-dasharray="6 5"')+' d="M'+curve+'"/>';
    }
    const [,re,im]=sample(1);
    const error=Math.hypot(re-Math.cos(3),im-Math.sin(3));
    byID('band-plot').innerHTML=s;
    write('order-value',n);
    write('band-error',error.toPrecision(4));
    write('band-norm',norm<1e8?norm.toLocaleString('en-US'):norm.toExponential(3));
    byID('band-norm').setAttribute('title',norm.toLocaleString('en-US'));
  }

  const sup = n => String(n).replace(/[0-9]/g, i=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(i)]);

  function scan() {
    const ticks = Number(byID('accuracy').value), eta = ticks*1e-8;
    const scale = Math.floor(1e8/(1100*ticks));
    const exponent = Math.floor(1/(500*eta*Math.LN10));
    write('accuracy-value', (ticks/10).toFixed(1)+' × 10⁻⁷');
    byID('accuracy').setAttribute('aria-valuetext',ticks+' times ten to the minus eight');
    write('window-size',scale.toLocaleString('en-US'));
    write('cost-bound','> 10'+sup(exponent));
  }

  function packet() {
    const eta=Number(byID('calibration').value);
    const B=Number(byID('excursion').value);
    // Use the rounded upper certificate for q and sqrt(2). Work in ppm.
    const range=2.415*B*0.016, profile=32;
    const total=Math.ceil(10*(eta+profile+range))/10;
    const gap=104.3-total;
    let bound='Inconclusive';
    if (gap>0) {
      const raw=(gap*36000*(20/21)/B)**2;
      const exponent=Math.floor(Math.log10(raw));
      const unit=10**(exponent-1);
      const n=Math.floor(raw/unit);
      bound='> '+(exponent>=6?(n/10).toFixed(1)+' × 10'+sup(exponent):
                  (n*unit).toLocaleString('en-US',{maximumFractionDigits:4}));
    }
    const limit=total>150?225:150;
    const x=t=>12+t*456/limit;
    let graph='';
    for(let i=0;i<=3;i++)
      graph+=axis(x(i*limit/3),32,x(i*limit/3),83)+text(x(i*limit/3),104,String(i*limit/3),i===3?'end':'middle');
    let at=0;
    for(const [amount,color] of [[eta,'teal'],[profile,'ink'],[range,'rust']]) {
      graph+='<rect x="'+x(at)+'" width="'+(x(amount)-x(0))+'" y="43" height="28" fill="var(--'+color+')"/>';
      at+=amount;
    }
    graph+=axis(x(104.3),25,x(104.3),88,'guide')+text(x(104.3),17,'Signal 104.3 ppm');
    byID('budget-plot').innerHTML=graph;
    write('calibration-value',eta);
    write('excursion-value',B.toLocaleString('en-US',{maximumFractionDigits:3}));
    write('budget-total',total.toFixed(1)+' ppm');
    write('budget-cost',bound);
    byID('budget-cost').classList.toggle('no-result',gap<=0);
  }

  // Sum the positive series to h=80. At h=82 the remaining mass
  // is explicit and the norm correction decreases with h.
  function correction(c) {
    let sum=0;
    for (let h=4; h<=82; h+=2) {
      const L=h*(h-1), D=L*(L-2)*(L-6);
      const ratio=c/(c+288*(L-1)/D);
      if (h===82) {
        const mass=24/(h*(h-1)*(h-2)*(h-3));
        return sum+mass*(1+ratio)/2;
      }
      sum+=96*(2*h-1)/D*ratio;
    }
  }

  function uniform() {
    const k=Number(byID('charge').value), c=10**(k/100);
    const d=Number(byID('pulse-width').value)/100;
    const sigma=correction(c), unit=Math.PI/(3*d);
    const atFour=v=>v/(v+22/5), leading=v=>14/15*atFour(v);
    const x=t=>48+392*t/300, y=v=>190-171*v;
    let s='';
    for (const v of [0,.25,.5,.75,1])
      s+=axis(x(0),y(v),x(300),y(v))+text(39,y(v)+5,v.toFixed(2),'end');
    for (let i=0; i<=3; ++i)
      s+=text(x(100*i),213,(10**i).toLocaleString('en-US'));
    s+=axis(x(k),y(1),x(k),y(0),'guide');
    for (const [curve,tone] of [[leading,'orange'],[correction,'sea']]) {
      const points=Array.from({length:151},(_,i)=>
        x(2*i).toFixed(2)+' '+y(curve(10**(i/50))).toFixed(2));
      s+='<path class="trace '+tone+'" '+(tone==='orange'?'stroke-dasharray="6 5" ':'')+
         'd="M'+points.join('L')+'"/><circle class="dot '+tone+
         '" cx="'+x(k)+'" cy="'+y(curve(c))+'" r="5"/>';
    }
    byID('stress-plot').innerHTML=s;
    const label=c.toLocaleString('en-US',{maximumSignificantDigits:5});
    byID('charge').setAttribute('aria-valuetext',label);
    byID('pulse-width').setAttribute('aria-valuetext',d.toFixed(2));
    write('charge-value',label);
    write('pulse-width-value',d.toFixed(2));
    write('stress-value',sigma.toFixed(8));
    const a=241-24*Math.PI**2;
    const low=Math.floor(1e6*c/(c+a))/1e6;
    const high=Math.ceil(1e6*(1-a/(c+22/5)))/1e6;
    write('stress-bounds',low.toFixed(6)+' and '+high.toFixed(6));
    write('pulse-extra',(unit*sigma).toFixed(4));
    write('pulse-total',(unit*(c+sigma)).toFixed(4));
    write('point-infinity',(7*Math.PI/5*atFour(c)).toFixed(4));
    write('point-near',(5.072609465886466*atFour(c)).toFixed(4));
    // The smooth example uses the quadrature values in checks/pulses.py.
    write('smooth-cost',(5.07899068*c/(c+4.39996733)).toFixed(4));
  }

  // The infinite slope at unit charge has no finite bar or numerical ratio.
  function orbit() {
    const charge=byID('orbit-c'), width=byID('orbit-d');
    const c=Number(charge.value)/100, d=Number(width.value)/100;
    const second=c+correction(c), base=Math.PI/(3*d);
    const endpoint=(c===1);
    const price=endpoint ? null : c*c/(c-1);
    const fmt=x=>x.toLocaleString('en-US',{maximumFractionDigits:4,minimumFractionDigits:4});
    const label=String(Number(c.toFixed(2)));
    write('orbit-c-value',label);
    write('orbit-d-value',d.toFixed(2));
    charge.setAttribute('aria-valuetext',label);
    width.setAttribute('aria-valuetext',d.toFixed(2));
    for (const [id,v] of [['linear',c],['second',second],['full',price]]) {
      const field=byID('orbit-'+id), track=field.nextElementSibling;
      field.textContent=v===null?'Diverges':fmt(base*v);
      track.classList.toggle('unbounded',v===null);
      track.firstElementChild.style.width=v===null?'0%':(100*v/(price??second))+'%';
    }
    write('orbit-ratio',endpoint?'∞':fmt(c/(c-1))+'×');
    write('orbit-gap',endpoint?'∞':fmt((price-second)*base));
    write('noise-growth',endpoint?'L² / 27':fmt(price/3)+' L');
    write('noise-second',fmt(second/3)+' L');
    write('orbit-caption',endpoint
      ? 'At c = 1, matching all derivatives forces infinite limiting slope even at fixed width. The vacuum variance is still finite for every smooth profile.'
      : 'At c = '+label+', the full slope is '+percent(1/(c-1))+
        ' above the first-order minimum. Try c = 1 to see what happens at the endpoint.');
    for (const button of byID('orbit').querySelectorAll('button[data-for]'))
      button.setAttribute('aria-pressed',String(byID(button.dataset.for).value===button.dataset.value));
  }

  // Entries are exact lower bounds in millionths, floored before display.
  function current() {
    const slider=byID('current-h'), h=Number(slider.value);
    write('current-h-value',String(h));
    write('share-h',String(h));
    for (const row of document.querySelectorAll('#current [data-shares]')) {
      const units=Number(row.dataset.shares.split(' ')[h/2-1]);
      const label=(units/10000).toFixed(4)+'%';
      row.querySelector('output').textContent=label;
      row.querySelector('.share-track span').style.width=label;
      if(row.querySelector('th').textContent==='2') write('share-two',label);
    }
    for (const button of document.querySelectorAll('button[data-for="current-h"]'))
      button.setAttribute('aria-pressed',String(slider.value===button.dataset.value));
  }

  function profiles() {
    const slider=byID('edge-width'), n=Number(slider.value), edge=n/100;
    const cdf=t=>2/Math.PI*Math.asin(Math.sqrt(t));
    const x=t=>49+402*t, y=v=>207-1640*v;
    const label=n+'%', flat=2*edge, arc=2*cdf(edge);
    let chart=text(49,16,'Weight per strip','start');
    for (const v of [0,.025,.05,.075,.1]) {
      chart+=axis(49,y(v),451,y(v))+text(41,y(v)+5,Number((v*100).toFixed(1))+'%','end');
    }
    for (let i=0;i<40;i++) {
      const t=i/40, u=(i+1)/40, mass=cdf(u)-cdf(t);
      const alpha=u<=edge||t>=1-edge-1e-10? .93:.25;
      chart+='<rect x="'+(x(t)+.7)+'" y="'+y(mass)+'" width="'+(402/40-1.4)+
        '" height="'+(y(0)-y(mass))+'" fill="var(--rust)" fill-opacity="'+alpha+'"/>';
    }
    for (const t of [edge,1-edge])chart+=axis(x(t),42,x(t),207,'guide');
    chart+=axis(49,y(1/40),451,y(1/40),'trace sea')+
      text(49,233,'Outer radius','start')+text(250,233,'Midpoint')+text(451,233,'Inner radius','end');
    byID('profile-plot').innerHTML=chart;
    slider.setAttribute('aria-valuetext',label+' on each side');
    write('edge-label',label);
    write('edge-flat',percent(flat));
    write('edge-arc',percent(arc));
    write('edge-note','The darker bars mark the two edge regions. Together they occupy '+
      2*n+'% of the band and receive '+percent(arc)+' of the arcsine weight. Each bar is the integral over one strip.');
    for (const button of byID('profiles').querySelectorAll('button[data-for]'))
      button.setAttribute('aria-pressed',String(slider.value===button.dataset.value));
  }

  // Quadrature on the interlacing set. For r=y-x in (1,3) use the
  // midpoint s=(x+y)/2. The even weights give reflection symmetry
  // explicitly. The density normalization cancels in the estimate.
  function crossingSamples() {
    const R=1.75, n=64, points=[];
    const bump=x=>Math.abs(x)<R ? Math.exp(-1/(1-(x/R)**2)) : 0;
    const simpson=i=>(i===0 || i===n) ? 1 : (i%2 ? 4 : 2);
    let P=0,J=0;
    for(let i=0;i<=n;i++) {
      const r=1+2*i/n, limit=R-r/2;
      for(let j=1;j<n;j++) {
        const s=(2*j/n-1)*limit, x=s-r/2, y=s+r/2;
        const w=limit*simpson(i)*simpson(j)*bump(x)*bump(y);
        P+=w;
        J+=w*(1-(2-r)**2);
        points.push([x,y,w]);
      }
    }
    return {P,J,points};
  }
  const quadrature=crossingSamples();
  const shifts=[3,4,5,6,7];
  function density(lambda,h) {
    const {P,J,points}=quadrature;
    const U=x=>x*(1+lambda*x*x);
    let B=0;
    for(const [x,y,w] of points) {
      const v=1+h*(1+x), u=1+h*(y-1);
      const a=U(-h/2-v), b=U(-h/2+v), aa=U(h/2-u), bb=U(h/2+u);
      const q=(bb-b)*(aa-a)/((b-a)*(bb-aa));
      B+=w*(1-2*q)/4;
    }
    return (P-4*B)/(2*J*h*h);
  }
  const vacuum=shifts.map(n=>density(0,2**(-n)));
  function reconstruct() {
    const lambda=Number(byID('deformation').value)/100;
    const level=Number(byID('displacement').value), chosen=level-shifts[0];
    const exact=-Math.log((1+3*lambda)/(1+lambda))/6;
    const lengths=shifts.map((n,i)=>-Math.log(16*vacuum[i]*density(lambda,2**(-n)))/12);
    const errors=lengths.map(value=>Math.abs(value-exact));
    const format=value=>value.toFixed(8).replace('-','−');
    const shift='1/'+2**level;
    write('deformation-value',lambda.toFixed(2));
    write('displacement-value',shift);
    byID('deformation').setAttribute('aria-valuetext',lambda.toFixed(2));
    byID('displacement').setAttribute('aria-valuetext',shift);
    write('length-known',format(exact));
    write('length-inferred',format(lengths[chosen]));
    write('length-error',errors[chosen].toFixed(9));
    const powers=['10⁻³','10⁻⁴','10⁻⁵','10⁻⁶','10⁻⁷','10⁻⁸','10⁻⁹'];
    const X=i=>86+i*88, Y=e=>15+160*(-3-Math.log10(e))/(powers.length-1);
    let graph='';
    powers.forEach((value,i)=>{
      const y=15+160*i/(powers.length-1);
      graph+=axis(67,y,456,y)+text(55,y+5,value,'end');
    });
    const trace=errors.map((e,i)=>X(i)+' '+Y(e)).join('L');
    graph+=axis(X(chosen),15,X(chosen),181,'guide');
    graph+='<path class="trace sea" d="M'+trace+'"/>';
    shifts.forEach((n,i)=>{
      const selected=i===chosen;
      graph+='<circle class="dot '+(selected?'orange':'sea')+'" cx="'+X(i)+
        '" cy="'+Y(errors[i])+'" r="'+(selected?7:4.5)+'"/>';
      graph+=text(X(i),204,'1/'+2**n);
    });
    const plot=byID('bracket-plot');
    plot.innerHTML=graph;
    plot.setAttribute('aria-label','Reconstruction errors for null shifts. '+
      shifts.map((n,i)=>'1/'+2**n+' gives '+errors[i].toFixed(9)).join(', ')+'.');
  }

  function geodesic() {
    const d=Number(byID('width').value)/100;
    const e=Number(byID('response').value)/100;
    const slope=Math.PI*(1-e)**2/(3*d);
    const outer=180, inner=outer*(1-d), cx=240, bottom=193;
    const arc=r=>'M'+(cx-r)+' '+bottom+'a'+r+' '+r+' 0 0 1 '+(2*r)+' 0';
    const fill=arc(outer)+'H'+(cx+inner)+'a'+inner+' '+inner+' 0 0 0 '+(-2*inner)+' 0Z';
    let graph='<path fill="var(--rust)" opacity=".15" d="'+fill+'"/>';
    for(let i=1;i<5;i++)
      graph+='<path stroke="var(--rust)" fill="none" opacity=".22" d="'+arc(inner+(outer-inner)*i/5)+'"/>';
    graph+='<path class="trace orange" d="'+arc(inner)+'"/><path class="trace sea" d="'+arc(outer)+'"/>';
    graph+=axis(20,bottom,460,bottom,'axis zero')+text(240,219,'Boundary interval');
    for (const sign of [-1,1]) {
      const edge=cx+sign*outer, inset=cx+sign*inner;
      graph+='<circle class="dot orange" cx="'+inset+'" cy="'+bottom+'" r="4"/>';
      graph+='<circle class="dot sea" cx="'+edge+'" cy="'+bottom+'" r="4"/>';
      graph+=text(edge,219,sign<0?'−1':'1');
    }
    byID('arc-plot').innerHTML=graph;
    byID('arc-plot').setAttribute('aria-label','Geodesics with radii from '+(1-d).toFixed(2)+' to 1 on a constant-time slice.');
    byID('width').setAttribute('aria-valuetext',d.toFixed(2));
    byID('response').setAttribute('aria-valuetext',Math.round(100*e)+'%');
    write('width-value',d.toFixed(2));
    write('response-value',Math.round(100*e)+'%');
    write('slope-cost',slope.toFixed(4));
    write('slope-half',(2*slope).toFixed(4));
  }

  // Corollary 50. Normalize the same smooth radius distribution used
  // by the independent cutoff calculation in checks/orbit.py.
  const heatNodes=Array.from({length:160},(_,i)=>{
    const x=(i+.5)/80-1;
    return [.78+.12*x,Math.exp(-1/(1-x*x))];
  });
  const heatMass=heatNodes.reduce((total,[,w])=>total+w,0);
  function thermalMean(t,ratio) {
    if(t===0) return 0;
    const kernel=y=>y<.01 ? y*y/6-y**4/180+y**6/2835 : Math.log(Math.sinh(y)/y);
    let value=0;
    for(const [v,w] of heatNodes) {
      const y=2*Math.PI*v*t;
      value+=w*(kernel(y)+kernel(y*ratio));
    }
    return value/(6*heatMass);
  }
  function thermal() {
    const temp=byID('temperature'), other=byID('heat-ratio');
    const t=Number(temp.value)/100, ratio=Number(other.value)/100;
    const mean=thermalMean(t,ratio), leading=u=>Math.PI*.78*u*(1+ratio)/3;
    const ymax=Math.ceil(leading(4)), x=u=>41+104*u, y=a=>201-180*a/ymax;
    let chart='';
    for(let i=0;i<=4;i++) {
      const val=ymax*i/4;
      chart+=axis(41,y(val),457,y(val))+text(33,y(val)+4,String(val),'end');
      chart+=axis(x(i),21,x(i),201)+text(x(i),224,i===4?'4 T₊':String(i));
    }
    const points=Array.from({length:101},(_,i)=>
      x(i/25).toFixed(2)+' '+y(thermalMean(i/25,ratio)).toFixed(2));
    chart+=axis(x(t),17,x(t),201,'guide')+axis(x(0),y(0),x(4),y(leading(4)),'trace orange')+
      '<path class="trace sea" d="M'+points.join('L')+'"/>';
    for(const [v,tone] of [[leading(t),'orange'],[mean,'sea']])
      chart+='<circle class="dot '+tone+'" cx="'+x(t)+'" cy="'+y(v)+'" r="5.6"/>';
    byID('thermal-plot').innerHTML=chart;
    temp.setAttribute('aria-valuetext',t.toFixed(2));
    other.setAttribute('aria-valuetext',ratio.toFixed(2)+' times the plus temperature');
    write('temperature-value',t.toFixed(2));
    write('heat-ratio-value',ratio.toFixed(2));
    write('thermal-mean',mean.toFixed(4));
    write('thermal-leading',leading(t).toFixed(4));
    byID('thermal-plot').setAttribute('aria-label','At temperatures '+t.toFixed(2)+' and '+
      (t*ratio).toFixed(4)+', the mean shift per unit of central charge is '+mean.toFixed(4)+
      '. The leading high-temperature term is '+leading(t).toFixed(4)+'.');
    for(const button of byID('thermal').querySelectorAll('button[data-for]'))
      button.setAttribute('aria-pressed',String(byID(button.dataset.for).value===button.dataset.value));
  }

  // Equation (248). Each row stores R, q, 10^7 times the lower
  // intercept and 10^3 times the upper slope. The overlap uses 10^5 units.
  const certificates=[
    [11,3,1476409,3802],
    [12,3,1561141,4231],
    [13,3,1634799,4662],
    [25,2,2154154,9636],
    [100,1,3036503,42459],
    [343,1,3542236,158299]
  ];
  let compareBinary=true;
  byID('sector-scale').addEventListener('click',()=>{
    compareBinary=!compareBinary;
    sectors();
  });
  function sectors() {
    const count=byID('sector-count'), overlap=byID('sector-overlap');
    const m=Number(count.value), c=Number(overlap.value);
    const available=certificates.filter(([r])=>r<m);
    function lower(k) {
      let best=0, size=0, q=1;
      for(const [r,d,a,b] of available) {
        const score=10*a-b*(100000-k);
        if(score>best) { best=score; size=r; q=d; }
      }
      return [best,size,q];
    }
    const [bound,r,q]=lower(c), upper=(m-1)/(2*m), binary=(2-Math.SQRT2)/4;
    // The 12-label improvement is smaller than one pixel on the full
    // scale. Keep both numerical bounds visible in the magnified view.
    const bottom=compareBinary?(m===12?143:140):0;
    const peak=lower(99999)[0]/1e5;
    const cap=!compareBinary?500:m===12?148:bottom+5*(1+Math.ceil((peak-bottom)/5));
    const x=k=>61+(k-99900)*398/99, y=p=>201-180*(1000*p-bottom)/(cap-bottom);
    const ref=compareBinary?binary:upper;
    write('sector-reference',compareBinary?'Binary maximum':'Random strategy');
    write('sector-scale',compareBinary?'Show both bounds':'Compare with binary');
    let chart='';
    for(let i=0;i<=5;i++) {
      const v=bottom+(cap-bottom)*i/5;
      chart+=axis(61,y(v/1000),459,y(v/1000))+text(53,y(v/1000)+4,
        (v/10).toFixed(compareBinary?1:0)+'%','end');
    }
    for(const k of [99900,99950,99999])
      chart+=axis(x(k),21,x(k),201)+text(x(k),224,(k/100000).toFixed(5),k===99900?'start':k===99999?'end':'middle');
    const points=Array.from({length:100},(_,i)=>x(99900+i).toFixed(2)+' '+y(lower(99900+i)[0]/1e8).toFixed(3));
    chart+=axis(x(c),21,x(c),201,'guide')+axis(61,y(ref),459,y(ref),'trace orange')+
      '<path class="trace sea" d="M'+points.join('L')+'"/>';
    for(const [v,tone] of [[ref,'orange'],[bound/1e8,'sea']])
      chart+='<circle class="dot '+tone+'" cx="'+x(c)+'" cy="'+y(v)+'" r="5.6"/>';
    byID('sector-plot').innerHTML=chart;
    const lo=(Math.floor(bound/1000)/1000).toFixed(3)+'%';
    const hi=(Math.ceil(50000*(m-1)/m)/1000).toFixed(3)+'%';
    overlap.setAttribute('aria-valuetext',(c/100000).toFixed(5));
    write('sector-overlap-value',(c/100000).toFixed(5));
    write('sector-count-value',String(m));
    write('sector-lower',lo);
    write('sector-upper',hi);
    const displacement=q===1?'1':'1/√'+q;
    const gap=Math.floor((bound/1e8-binary)*100000)/1000;
    const comparison=gap>0 ? 'The bound exceeds the binary maximum by at least '+gap.toFixed(3)+
      ' percentage points.' : 'This bound alone does not establish a gap above the binary maximum.';
    const view=compareBinary?'The orange line marks the binary maximum (14.645% rounded). ':
      'The upper bound comes from measuring one cut at random and guessing the other label. ';
    write('sector-caption',view+'The lower bound uses '+r+
      ' levels and displacement '+displacement+'. '+comparison);
    byID('sector-plot').setAttribute('aria-label','At '+m+' labels and overlap '+(c/100000).toFixed(5)+
      ', the error exceeds '+lo+' and is at most '+hi+'. '+view+comparison);
    for(const button of byID('sectors').querySelectorAll('button[data-for]'))
      button.setAttribute('aria-pressed',String(byID(button.dataset.for).value===button.dataset.value));
  }

  function cuts() {
    const c=Number(byID('overlap').value)/1000;
    // The first occupation with c^(2j) <= 1/(1+c²) maximizes the distance.
    const j=Math.ceil(-Math.log1p(c*c)/(2*Math.log(c)));
    const size=4*Math.max(j,3);
    const x=n=>48+n*417/size, y=d=>200-360*d;
    const dist=n=>{const weight=c**(2*n);return Math.sqrt(weight*(1-weight));};
    let graph='';
    for(const d of [0,.25,.5])
      graph+=axis(48,y(d),465,y(d),d===.5?'guide':'axis')+text(38,y(d)+5,d.toFixed(2),'end');
    for(let i=0;i<=4;i++) {
      const n=i*size/4;
      graph+=axis(x(n),20,x(n),200)+text(x(n),222,String(n),i===4?'end':'middle');
    }
    graph+=axis(x(j),y(dist(j)),x(j),200,'guide');
    const points=Array.from({length:size+1},(_,n)=>[x(n),y(dist(n))]);
    if (size>48) graph+='<path class="trace sea" d="M'+points.map(p=>p.join(' ')).join('L')+'"/>';
    else for(const [a,b] of points)
      graph+='<path stroke="var(--teal)" stroke-width="1.5" opacity=".48" d="M'+a+' 200V'+b+'"/>'+
             '<circle class="dot sea" cx="'+a+'" cy="'+b+'" r="4.3"/>';
    graph+='<circle class="dot orange" cx="'+x(j)+'" cy="'+y(dist(j))+'" r="6"/>';
    byID('cut-plot').innerHTML=graph;
    byID('overlap').setAttribute('aria-valuetext',c.toFixed(3));
    write('overlap-value',c.toFixed(3));
    write('peak-mode',String(j));
    write('peak-gap',dist(j).toFixed(6));
    const error=(Math.sqrt(1+2*dist(j))-1)/(2*Math.SQRT2);
    write('joint-error',(Math.floor(10000*error)/100).toFixed(2)+'%');
  }

  function parents() {
    const ticks = Number(byID('shift').value), ratio = ticks/100;
    const m = Math.ceil(100/ticks), y = 133+32*ratio;
    const factor = 1/(Math.sin(Math.PI/(2*(m+1)))**2);
    byID('child').setAttribute('transform','translate(0 '+(y-133)+')');
    byID('delay').setAttribute('d','M358 133H366V'+y+'H358');
    byID('delay-label').setAttribute('y',Math.max(151,(133+y)/2+6));
    byID('shift').setAttribute('aria-valuetext',ratio.toFixed(2)+' child radii');
    write('delay-label','T = '+ratio.toFixed(2)+'r');
    write('shift-value', ratio.toFixed(2)+'r');
    write('lags',String(m));
    write('factor',factor.toFixed(3));
  }

  // Solve the first triangular system backwards on the uniform grid.
  function allocation(n) {
    const w=Array(n);
    for (let j=n-1; j>=0; j--) {
      let remaining=1;
      const row = k => (1+(k===0?0:j*j/(k*(k+1))))/(n*(1-(j/n)**2));
      for(let k=j+1; k<n; k++) remaining-=row(k)**2/w[k];
      w[j]=row(j)**2/remaining;
    }
    const K=w.reduce((x,y)=>x+y,0);
    return {K,shares:w.map(x=>x/K)};
  }
  function radii() {
    const n=Number(byID('layers').value), {K,shares}=allocation(n);
    let s='';
    for (const p of [0,.25,.5,.75]) {
      const y=202-240*p;
      s+=axis(52,y,468,y)+text(44,y+5,Math.round(100*p)+'%','end');
    }
    const step=416/n, width=step*.8;
    shares.forEach((v,j) => {
      const h=240*v;
      const color=j===n-1?'var(--rust)':'var(--teal)';
      const left = 52+step*(j+.1);
      s+='<rect x="'+left+'" y="'+(202-h)+'" width="'+width+'" height="'+h+
         '" fill="'+color+'"><title>Layer '+(j+1)+' · '+percent(v)+'</title></rect>';
    });
    byID('allocation').innerHTML=s+text(52,227,'Center','start')+text(468,227,'Rim','end');
    write('layer-value',String(n));
    write('cost',K.toFixed(6));
    write('first',percent(shares[0]));
    write('last',percent(shares[n-1]));
  }

  function pair() {
    const a=Number(byID('ratio').value)/100;
    const x=t=>52+416*t, y=v=>202-180*(v-1);
    let s='';
    for (const p of [0,.25,.5,.75,1]) {
      s+=axis(52,y(1+p),468,y(1+p))+text(44,y(1+p)+5,(1+p).toFixed(2),'end');
      s+=text(x(p),227,String(p));
    }
    s+=axis(x(a),22,x(a),202,'guide');
    for(const [color,cost,key] of [
      ['orange',t=>1/(1-t/2),'independent'],
      ['sea',t=>1/(1-t*t/4),'correlated']
    ]) {
      const path=Array.from({length:101},(_,i)=>x(i/100)+' '+y(cost(i/100))).join('L');
      s+='<path class="trace '+color+'" d="M'+path+'"/>'+
         '<circle class="dot '+color+'" cx="'+x(a)+'" cy="'+y(cost(a))+'" r="5"/>';
      write(key,cost(a).toFixed(6));
    }
    byID('comparison').innerHTML=s;
    write('ratio-value',a.toFixed(2));
  }
  for(const [id,update] of Object.entries({accuracy:scan,calibration:packet,excursion:packet,width:geodesic,response:geodesic,charge:uniform,"pulse-width":uniform,"orbit-c":orbit,"orbit-d":orbit,"current-h":current,"edge-width":profiles,deformation:reconstruct,displacement:reconstruct,temperature:thermal,"heat-ratio":thermal,overlap:cuts,"sector-count":sectors,"sector-overlap":sectors,order:band,shift:parents,layers:radii,ratio:pair})) {
    byID(id).addEventListener('input',update);
    update();
  }
  for(const button of document.querySelectorAll('button[data-for]')) {
    button.addEventListener('click',()=>{
      const slider=byID(button.dataset.for);
      slider.value=button.dataset.value;
      slider.dispatchEvent(new Event('input'));
    });
  }
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=224e5f34b9a5'
  js.src = 'guide/evolvion.js?v=224e5f34b9a5'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
