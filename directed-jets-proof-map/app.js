/* The displayed arrows are curated mathematical support. */
(() => {
  "use strict";
  const graph=window.DIRECTED_JETS_GRAPH, nodes=graph.nodes, byId=new Map(nodes.map(n=>[n.id,n]));
  const $=id=>document.getElementById(id);
  const esc=s=>String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
  const positions={W01:[30,30],W02:[350,30],W03:[670,30],G01:[30,170],G02:[350,170],J01:[30,310],J02:[350,310],J03:[670,310],C01:[30,450],C02:[350,450],C03:[670,450],N01:[30,590],R01:[350,590],R02:[670,590],R03:[30,730],R04:[350,730],MAIN:[670,730],EP01:[30,870],EP02:[350,870],EP03:[670,870],EP04:[30,1010],EP05:[350,1010],EP06:[670,1010],EP07:[30,1150],EP08:[350,1150],EP09:[670,1150],EP10:[350,1290]};
  const baseY=Math.max(...Object.values(positions).map(p=>p[1]))+160;
  let extra=0;
  for(const n of nodes)if(!positions[n.id]){positions[n.id]=[30+(extra%3)*320,baseY+Math.floor(extra/3)*140];extra++;}
  let selected=byId.has(location.hash.slice(1))?location.hash.slice(1):"EP10";
  function visible(){const q=$("search").value.trim().toLowerCase(),phase=$("phase").value;return nodes.filter(n=>(phase==="all"||n.phase===phase)&&(!q||[n.id,n.title,n.summary,n.detail,...n.leanDeclarations].join(" ").toLowerCase().includes(q)));}
  function source(name){const d=window.FORMALISATION_DECLARATIONS?.[name];return d?.project==="directed-jets"&&/^https:\/\/github\.com\/mrwpl\/paolo\/blob\/[a-f0-9]{40}\//.test(d.url)?d:null;}
  function wrap(s,width=31){const lines=[""];for(const word of s.split(" ")){if(lines.at(-1).length+word.length+1>width)lines.push(word);else lines[lines.length-1]+=(lines.at(-1)?" ":"")+word;}return lines;}
  function renderGraph(shown){
    $("proof-graph").setAttribute("viewBox",`0 0 980 ${Math.max(...Object.values(positions).map(p=>p[1]))+145}`);
    $("proof-graph").setAttribute("aria-label",`${nodes.length} proof milestones; arrows run from mathematical prerequisites to consumers`);
    const ids=new Set(shown.map(n=>n.id));
    let svg='<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M 0 0 L 10 5 L 0 10 z" fill="#8babb5"/></marker></defs><g id="graph-world">';
    for(const n of nodes)for(const dep of n.dependencies){
      const [x,y]=positions[dep],[a,b]=positions[n.id];let path;
      if(y===b&&a>x)path=`M ${x+280} ${y+52} L ${a} ${b+52}`;
      else if(b>y&&a===x)path=`M ${x+140} ${y+104} L ${a+140} ${b}`;
      else if(b>y)path=`M ${x+260} ${y+104} C ${x+280} ${y+125}, ${a+20} ${b-25}, ${a+20} ${b}`;
      else path=`M ${x+140} ${y+104} C ${x+140} ${y+125}, ${a+140} ${b-25}, ${a+140} ${b}`;
      svg+=`<path class="support-edge ${ids.has(n.id)&&ids.has(dep)?"":"dim"}" d="${path}" marker-end="url(#arrow)"/>`;
    }
    for(const n of nodes){const [x,y]=positions[n.id],lines=wrap(n.title);
      svg+=`<g class="graph-node ${selected===n.id?"selected":""} ${ids.has(n.id)?"":"dim"}" data-node="${n.id}" tabindex="0" role="button" aria-pressed="${selected===n.id}" aria-label="${esc(n.id+': '+n.title+'. Verified.')}" transform="translate(${x},${y})"><rect width="280" height="104" rx="7"/><text class="node-id" x="16" y="23">${n.id} · ${esc(n.phase.toUpperCase())}</text><text x="16" y="48">${lines.slice(0,3).map((s,i)=>`<tspan x="16" dy="${i?20:0}">${esc(s)}</tspan>`).join("")}</text><title>${esc(n.summary)}</title></g>`;
    }
    $("proof-graph").innerHTML=svg+'</g>';
  }
  function renderDetail(){
    const n=byId.get(selected);
    $("detail-content").innerHTML=`<div class="card-meta"><span class="detail-id">${n.id}</span><span class="verified">Verified</span></div><h3>${esc(n.title)}</h3><p>${esc(n.summary)}</p><p>${esc(n.detail)}</p><div class="detail-section"><h3>Earlier steps</h3>${n.dependencies.length?n.dependencies.map(d=>`<button class="step-link" data-step="${d}" type="button">${d} · ${esc(byId.get(d).title)}</button>`).join(""):'<p>This part starts from the input geometry or elementary definitions.</p>'}</div><div class="detail-section"><h3>Lean declarations</h3>${n.leanDeclarations.map(name=>{const d=source(name);return `<p class="declaration">${d?`<a href="${esc(d.url)}"><code>${esc(name)}</code></a>`:`<code>${esc(name)}</code>`}</p>`;}).join("")}</div><div class="detail-section"><h3>Manuscript correspondence</h3><p>Manuscript · ${esc(n.manuscriptVersion||'author-supplied snapshot')}, lines ${n.manuscriptSpans.map(([a,b])=>a===b?a:a+'–'+b).join(', ')}.</p><p class="small">Snapshot SHA-256: <code>${esc(n.manuscriptSha256||graph.meta.manuscriptSha256)}</code>. The earlier and revised snapshots retain their own line coordinates.</p></div><p class="small">Read the <a href="../formalisation/evidence/${n.id.startsWith('JA')?'jet-algebra-verification.json':'directed-jets-verification.json'}">verification summary</a> for the checks and their limits.</p>`;
  }
  function render(){const shown=visible();$("result-count").textContent=shown.length+" of "+nodes.length+" steps";renderGraph(shown);$("results-list").innerHTML=shown.length?shown.map(n=>`<button type="button" class="result-card ${selected===n.id?"selected":""}" data-step="${n.id}" aria-pressed="${selected===n.id}"><span class="card-meta"><span>${n.id} · ${esc(n.phase)}</span><span class="verified">Verified</span></span><h2>${esc(n.title)}</h2><p>${esc(n.summary)}</p></button>`).join(""):'<p class="empty">No steps match this search. Clear the search or choose the whole proof.</p>';renderDetail();}
  function select(id){if(!byId.has(id))return;selected=id;history.replaceState(null,"",'#'+id);render();}
  function init(){
    $("search").addEventListener("input",render);$("phase").addEventListener("change",render);$("reset").addEventListener("click",()=>{$("search").value="";$("phase").value="all";render();});
    for(const id of ["proof-graph","results-list","detail-content"])$(id).addEventListener("click",event=>{const target=event.target.closest("[data-node],[data-step]");if(target)select(target.dataset.node||target.dataset.step);});
    $("proof-graph").addEventListener("keydown",event=>{const target=event.target.closest("[data-node]");if(target&&["Enter"," "].includes(event.key)){event.preventDefault();select(target.dataset.node);}});
    window.addEventListener("hashchange",()=>{if(byId.has(location.hash.slice(1))){selected=location.hash.slice(1);render();}});
    const endpoint=source("RationalCurves.directed_bend_and_break_every_regular_point");if(endpoint)$("main-source").innerHTML=` <a href="${esc(endpoint.url)}">Read the Lean proof ↗</a>`;
    const alternative=source("RationalCurves.JetAlgebra.bendAndBreak_jetAlgebra");if(alternative)$("alternative-source").innerHTML=` <a href="${esc(alternative.url)}">Read the alternative Lean proof ↗</a>`;
    render();
  }
  document.addEventListener("DOMContentLoaded",init,{once:true});
})();
