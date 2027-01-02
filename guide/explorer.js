/* The static source and original line anchors work without a network connection. */
(() => {
  'use strict';
  const byID = id => document.getElementById(id);
  const query = byID('find'), linked = byID('linked'), list = byID('matches');
  const menu = byID('paper-result'), tools = byID('proof-tools');
  const wrap = byID('wrap'), copy = byID('copy-link');
  const normalize = s => s.toLowerCase().replace(/^areaalgebra\./,'').replace(/[\s._-]+/g,'');
  const groups = [...list.querySelectorAll('.group')].map(group => {
    const title = group.firstElementChild;
    const entries = [...group.querySelectorAll('[data-module]')].map(link => ({
      link, name:normalize(link.dataset.module+'.'+link.textContent),
      results:link.dataset.results.split('|').filter(Boolean).map(normalize)
    }));
    return {group, entries, topic:normalize(title.textContent+' '+title.hash.slice(1))};
  });
  const sources = [...document.querySelectorAll('.source')];
  let current = sources[0], selected, activeLink;
  const resultLinks = document.createElement('p');
  resultLinks.className = 'links';
  const articleLink = (label, href) => {
    const link = document.createElement('a');
    link.textContent = label;
    link.href = href;
    resultLinks.append(link);
  };

  // Distinct results may reuse a single Lean declaration. Retain the reader's
  // selection when following it back to the paper or its exact PDF page.
  function showResult(key) {
    const matches = option => option.dataset.href === '#'+key;
    const chosen = menu.selectedOptions[0];
    const option = matches(chosen) ? chosen : [...menu.options].find(matches);
    resultLinks.remove();
    const original = current.querySelector('.summary .links');
    original.hidden = Boolean(option);
    if (!option) return;
    menu.value = option.value;
    resultLinks.replaceChildren();
    articleLink(option.textContent.split(' · ')[0]+' ↗','letter.html#'+option.value);
    if (['orb-compression','orb-dual'].includes(option.value))
      articleLink('Physical assumptions ↗','lean/ASSUMPTIONS.md');
    if (option.dataset.demo) articleLink('Interactive example ↗','index.html#'+option.dataset.demo);
    articleLink('PDF p. '+option.dataset.page+' ↗',byID('proof-jump').dataset.pdf+'#page='+option.dataset.page);
    original.after(resultLinks);
  }

  function filter() {
    const term = normalize(query.value);
    let count = 0;
    for (const {group,entries,topic} of groups) {
      const match = topic.includes(term);
      let visible = false;
      for (const {link,name,results} of entries) {
        link.hidden = (linked.checked && !results.length) ||
          !(match || name.includes(term) || results.includes(term));
        if (!link.hidden) {
          visible = true;
          count++;
        }
      }
      group.hidden = !visible && (entries.length > 0 || !match || linked.checked);
    }
    byID('total').textContent = count + (count === 1 ? ' result' : ' results');
    list.scrollTop = 0;
  }
  function reset() {
    query.value = '';
    linked.checked = false;
    filter();
  }
  function revealLine() {
    const code = current.querySelector('pre');
    code.scrollTop = selected ? selected.offsetTop - code.clientHeight * .24 : 0;
    code.scrollLeft = 0;
  }
  function alignSource() {
    // Keep the module description and its article links above the target line.
    // Native fragment navigation can scroll both the code and the whole page.
    if (!byID(location.hash.slice(1))?.closest('.source')) return;
    revealLine();
    const panel = current.getBoundingClientRect();
    const pre = current.querySelector('pre').getBoundingClientRect();
    if (panel.top < 0 || Math.min(pre.top + 180,panel.bottom) > innerHeight)
      current.scrollIntoView({block:'start'});
    if (selected) {
      const bottom = selected.getBoundingClientRect().bottom;
      if (bottom > innerHeight - 42) window.scrollBy(0,bottom - innerHeight + 42);
    }
  }
  function show() {
    const target = byID(location.hash.slice(1) || menu.options[0].dataset.href.slice(1));
    if (target && !target.closest('.source') && activeLink) return;
    const next = target?.closest('.source') || sources[0];
    selected?.classList.remove('selected');
    current.hidden = true;
    current = next;
    current.hidden = false;
    selected = target?.classList.contains('line') ? target : null;
    selected?.classList.add('selected');
    const key = selected?.id || current.id;
    current.querySelector('.filebar').append(tools);
    tools.hidden = false;
    copy.textContent = 'Copy link';
    if (activeLink) activeLink.removeAttribute('aria-current');
    activeLink = list.querySelector('a[href="#'+key+'"]') ||
                 list.querySelector('a[href="#'+current.id+'"]');
    activeLink.setAttribute('aria-current','location');
    if (!activeLink.closest('[hidden]')) {
      const item = activeLink.getBoundingClientRect(), box = list.getBoundingClientRect();
      if (item.top < box.top || item.bottom > box.bottom)
        list.scrollTop += item.top - box.top - box.height / 3;
    }
    showResult(key);
    if (location.hash) alignSource();
    else revealLine();
  }

  query.addEventListener('input',filter);
  linked.addEventListener('change',filter);
  byID('reset').addEventListener('click',()=>{reset(); query.focus();});
  query.addEventListener('keydown',event=>{
    if (event.key === 'Enter') list.querySelector('.group:not([hidden]) a[data-module]:not([hidden])')?.click();
  });
  document.addEventListener('keydown',event=>{
    if (event.key==='/' && !event.ctrlKey && !event.altKey && !event.metaKey &&
        !event.target.matches('input,select,textarea')) {
      event.preventDefault();
      query.focus();
      query.select();
    }
  });
  byID('proof-jump').addEventListener('submit',event=>{
    event.preventDefault();
    reset();
    const href = menu.selectedOptions[0].dataset.href;
    if (location.hash === href) show();
    else location.href = href;
  });
  wrap.addEventListener('click',()=>{
    const enabled = document.body.classList.toggle('wrap-code');
    wrap.setAttribute('aria-pressed',String(enabled));
    revealLine();
  });
  copy.addEventListener('click',async ()=>{
    const address = new URL(location.href);
    address.hash = selected?.id || current.id;
    try {
      await navigator.clipboard.writeText(address.href);
      copy.textContent = 'Copied';
    } catch {
      window.prompt('Copy the link to this source line', address.href);
    }
  });
  for (const file of sources) file.hidden = true;
  if (matchMedia('(max-width: 600px)').matches) {
    document.body.classList.add('wrap-code');
    wrap.setAttribute('aria-pressed','true');
  }
  document.body.classList.add('browsing');
  window.addEventListener('hashchange',show);
  window.addEventListener('load',()=>requestAnimationFrame(alignSource));
  filter();
  show();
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
