/* Common atlas navigation and source evidence, generated snapshot metadata only. */
(() => {
  "use strict";
  const script = document.currentScript;
  const projectId = script?.dataset.project;
  if (!projectId) return;
  const root = new URL("./", script.src);
  const $ = (id) => document.getElementById(id);
  const make = (tag, cls, text) => { const el=document.createElement(tag);if(cls)el.className=cls;if(text!==undefined)el.textContent=String(text);return el; };
  const anchor = (href,text,cls="") => {const a=make("a",cls,text);a.href=href;return a;};
  const url = (path) => new URL(path,root).href;
  const date = (s) => new Intl.DateTimeFormat("en-GB",{day:"numeric",month:"long",year:"numeric",timeZone:"UTC"}).format(new Date(s.slice(0,10)+"T12:00:00Z"));
  let project, metadata, observer, scheduled = false;
  const graph = window.DEL_PEZZO_GRAPH || window.FANO_GRAPH || window.NEGATIVITY_GRAPH || window.DIRECTED_JETS_GRAPH;
  const nodes = new Map((graph?.nodes || []).map((node) => [node.id,node]));
  const kindLabels = {definitions:"Checked definition",conditional:"Conditional result",optional:"Optional extension"};

  function nodeKinds(id) {
    return Object.entries(kindLabels).filter(([key]) => project.milestoneKinds?.[key]?.includes(id)).map(([key,label]) => ({key,label}));
  }
  function badge(kind,label) {return make("span","formalisation-kind "+kind,label);}
  function lookup(name) {
    const normalized = name.trim().replace(/^`|`$/g,"").replace(/\.\{[^}]*\}/g,"");
    const entry = window.FORMALISATION_DECLARATIONS?.[normalized];
    if(!entry?.url)return null;
    /* Pending publication tokens and moving branch links are never presented as immutable evidence. */
    try {const u=new URL(entry.url);if(u.protocol!=="https:" || !/\/blob\/[a-f0-9]{40}\//.test(u.pathname))return null;}catch{return null;}
    return entry;
  }
  function snapshot() {
    const brand=document.querySelector(".site-header .brand");
    if(brand){brand.href=root.href;brand.setAttribute("aria-label","Birational Geometry in Lean portal");}
    const sidebar=document.querySelector(".sidebar-content");
    if(sidebar && !$("formalisation-nav")) {
      const nav=make("nav","formalisation-nav");nav.id="formalisation-nav";nav.setAttribute("aria-label","Birational geometry projects");
      nav.append(anchor(root.href,"Birational Geometry in Lean","formalisation-portal-link"));
      metadata.projects.forEach((p)=>{const a=anchor(url(p.map),p.title);if(p.id===projectId)a.setAttribute("aria-current","page");nav.append(a);});
      sidebar.prepend(nav);
    }
    const box=$("snapshot");
    if(box) {
      box.replaceChildren(make("strong","","Latest verified snapshot"),make("p","formalisation-verified-date",date(project.verifiedAt)),make("code","formalisation-checkpoint",project.checkpoint));
      const counts=project.counts || {}, row=make("p","formalisation-counts");
      const parts=[["verified","verified"],["partial","partial"],["in_progress","in progress"],["compiled","compiled; audit pending"],["planned","open"]].filter(([k])=>Number(counts[k])>0).map(([k,label])=>counts[k]+" "+label);
      row.textContent=(counts.total!==undefined?counts.total+" curated milestones: ":"")+parts.join(" · ")+".";
      box.append(row);
      const kinds=make("div","formalisation-kind-summary");
      const countKinds={definitions:["box containing a checked definition","boxes containing checked definitions"],conditional:["box with conditional results","boxes with conditional results"],optional:["optional extension","optional extensions"]};
      Object.entries(countKinds).forEach(([key,labels])=>{const count=Number(counts[key]);if(count>0)kinds.append(badge(key,count+" "+labels[count===1?0:1]));});
      if(kinds.childNodes.length)box.append(kinds);
      box.append(make("p","","Kind tags are subsets of the status counts and may overlap. Verified milestones can include checked definitions. Counts do not measure mathematical effort."));
      const links=make("nav","formalisation-source-nav");links.setAttribute("aria-label","Published project sources");
      const r=project.release || {};
      if(r.base)links.append(anchor(url(r.base+"index.html"),"Browse actual Lean proofs"));
      if(r.build)links.append(anchor(url(r.build),"Build & verification"));
      if(r.archive)links.append(anchor(url(r.archive),"Download source release"));
      if(r.manifest)links.append(anchor(url(r.manifest),"Release manifest"));
      box.append(links);
    }
    if($("snapshot-date"))$("snapshot-date").textContent="Verified "+date(project.verifiedAt)+" · "+project.checkpoint.slice(0,12);
    const oldExports=document.querySelector(".sidebar-exports");
    oldExports?.querySelectorAll('a[href*="proof-map"]').forEach((a)=>a.remove());
  }

  function enhanceDetail() {
    const content=$("detail-content");if(!content)return;
    const id=content.querySelector(".detail-id")?.textContent?.trim();
    if(!id)return;
    const n=nodes.get(id),meta=content.querySelector(".card-meta");
    nodeKinds(id).forEach(({key,label})=>{if(!meta?.querySelector('[data-formalisation-kind="'+key+'"]')){const b=badge(key,label);b.dataset.formalisationKind=key;meta?.append(b);}});
    content.querySelectorAll(".detail-section").forEach((section)=>{
      if(section.querySelector("h3")?.textContent!=="Lean declarations")return;
      section.querySelectorAll("code").forEach((code)=>{
        if(code.dataset.sourceChecked)return;
        code.dataset.sourceChecked="true";
        // Some atlases already render an immutable source anchor. Do not nest
        // another link inside it when shared metadata enhances the detail.
        if(code.closest("a[href]"))return;
        const name=code.textContent.trim(),entry=lookup(name);
        if(entry) {
          const a=anchor(entry.url,"","formalisation-declaration-link");
          a.title="Read the actual "+entry.kind+" at its immutable published source revision";
          code.replaceWith(a);a.append(code);
          const kind=make("small","formalisation-declaration-kind",entry.kind);a.after(kind);
        }
      });
      if(!section.querySelector(".formalisation-source-search") && project.release?.base){
        const search=(n?.leanDeclarations || []).find((name)=>!lookup(name)) || n?.title || "";
        const a=anchor(url(project.release.base+"index.html")+"?q="+encodeURIComponent(search),"Search the published declaration index","formalisation-source-search");section.append(a);
      }
    });
    if(!content.querySelector(".formalisation-node-snapshot")) {
      const note=make("p","formalisation-node-snapshot","Accepted source: "+project.checkpoint.slice(0,12)+" · verified "+date(project.verifiedAt)+". A source link identifies a declaration; it does not assert that every diagram arrow is a kernel dependency.");content.append(note);
    }
  }
  function enhanceList() {
    document.querySelectorAll("#results-list .result-card").forEach((card)=>{
      const title=card.querySelector("h2")?.textContent;
      const n=(graph?.nodes || []).find((node)=>node.title===title);
      if(!n)return;
      const meta=card.querySelector(".card-meta");
      nodeKinds(n.id).forEach(({key,label})=>{if(!meta?.querySelector('[data-formalisation-kind="'+key+'"]')){const b=badge(key,label);b.dataset.formalisationKind=key;meta?.append(b);}});
    });
    document.querySelectorAll(".graph-node[data-node]").forEach((g)=>{
      const kinds=nodeKinds(g.dataset.node);if(!kinds.length || g.dataset.kindEnhanced)return;
      g.dataset.kindEnhanced="true";
      g.setAttribute("aria-label",g.getAttribute("aria-label")+" "+kinds.map((k)=>k.label).join(". ")+".");
      const title=document.createElementNS("http://www.w3.org/2000/svg","title");title.textContent=kinds.map((k)=>k.label).join(" · ");g.append(title);
    });
  }
  function enhance(){scheduled=false;enhanceDetail();enhanceList();}
  function schedule(){if(scheduled)return;scheduled=true;requestAnimationFrame(enhance);}
  fetch(url("metadata.json"),{cache:"no-cache"}).then((r)=>{if(!r.ok)throw new Error("Metadata "+r.status);return r.json();}).then((data)=>{
    metadata=data;project=data.projects.find((p)=>p.id===projectId);if(!project)return;
    snapshot();enhance();
    observer=new MutationObserver(schedule);
    [$("detail-content"),$("results-list"),$("graph-world")].filter(Boolean).forEach((target)=>observer.observe(target,{childList:true,subtree:true}));
  }).catch((error)=>console.error("Shared formalisation metadata:",error));
})();
