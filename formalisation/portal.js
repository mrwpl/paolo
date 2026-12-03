/* Shared accepted-snapshot metadata is the sole source of project claims. */
"use strict";
(() => {
  const $ = (id) => document.getElementById(id);
  const types = {package:"Package requirement", import:"Lean module import", declaration:"Specific declaration use", mathematical:"Mathematical relationship", future:"Proposed future connection"};
  const colors = {package:"#64748b", import:"#287aaf", declaration:"#147b78", mathematical:"#a66b23", future:"#8062aa"};
  const escape = (value) => String(value ?? "").replace(/[&<>"']/g, (c) => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
  const paragraphs = (value) => (Array.isArray(value) ? value : [value]).filter(Boolean).map((s) => `<p>${escape(s)}</p>`).join("");
  const link = (url, label, cls="") => url ? `<a${cls ? ` class="${cls}"` : ""} href="${escape(url)}">${escape(label)}</a>` : "";
  const date = (value) => value ? new Intl.DateTimeFormat("en-GB", {day:"numeric",month:"long",year:"numeric",timeZone:"UTC"}).format(new Date(value.slice(0,10)+"T12:00:00Z")) : "Date not recorded";
  const pinList = (pins) => `<ul class="pin-list">${(pins || []).map((p) => `<li>${link(p.sourceUrl || (p.url && p.rev ? p.url.replace(/\/$/,"").replace(/\.git$/,"")+"/tree/"+p.rev : p.url),p.name)}<code>${escape(p.rev)}</code></li>`).join("")}</ul>`;
  let metadata, selectedNode = null, selectedRelationship = null, selectedGroup = null;
  const groupKey = (r) => JSON.stringify([r.from,r.to,r.type]);
  function groupRelationships(records) {
    const groups = new Map();
    records.forEach((r) => {
      const key=groupKey(r);
      if(!groups.has(key))groups.set(key,{key,from:r.from,to:r.to,type:r.type,records:[]});
      groups.get(key).records.push(r);
    });
    return [...groups.values()];
  }

  function renderProjects() {
    $("project-grid").innerHTML = metadata.projects.map((p) => {
      const c = p.counts || {}, r = p.release || {};
      const countItems = [["verified","verified milestones"],["partial","partial milestones"],["compiled","compiled; audit pending"],["planned","open milestones"],["definitions","boxes containing checked definitions"],["conditional","boxes with conditional results"],["optional","optional extensions"]];
      const counts = countItems.filter(([key]) => Number(c[key]) > 0).map(([key,label]) => `<span class="milestone ${key}"><strong>${escape(c[key])}</strong> ${label}</span>`).join("");
      return `<article class="project-card" id="project-${escape(p.id)}"><h3>${escape(p.title)}</h3><div class="project-objective">${paragraphs(p.objective)}</div><div class="card-section"><h4>Precise proved scope</h4>${paragraphs(p.scope)}</div><div class="milestones">${counts}</div><p class="count-note">${c.total !== undefined ? escape(c.total)+" curated milestones. " : ""}Counts are not a measure of mathematical effort. Verified milestones can include checked definitions. Kind tags are subsets of the status counts and may overlap.</p><div class="card-section card-remaining"><h4>Remaining work and boundaries</h4>${paragraphs(p.remaining)}</div><div class="card-section"><p class="source-snapshot"><strong>Latest accepted mathematical verification</strong><br>${escape(date(p.verifiedAt))}<code>${escape(p.checkpoint)}</code></p><div class="verification-summary">${paragraphs(p.verification?.summary)}</div>${p.verification?.limitations ? `<details><summary>What was checked, and what was not rerun</summary>${paragraphs(p.verification.limitations)}<p><a href="#verification">How the verification checks differ</a></p></details>` : ""}</div><div class="project-links">${link(p.map,"Interactive proof map","map-link")}${link(r.base && r.base+"index.html","Browse Lean sources")}${link(r.archive,"Download source release")}${link(r.build,"Documentation & build")}${link(r.manifest,"Release manifest")}${r.repository && r.sourceRevision ? link(r.repository.replace(/\/$/,"")+"/tree/"+r.sourceRevision,"Immutable Git revision") : ""}</div><details><summary>Inspect this project's pinned environment</summary>${pinList(p.pins)}<p class="count-note">The release manifest records the full resolved dependency graph.</p></details></article>`;
    }).join("");
    $("refresh-note").textContent = "Public metadata refreshed "+date(metadata.refreshedAt)+". Mathematical verification dates are recorded separately for each project.";

  }

  function renderVerificationGuide() {
    $("verification-guide").innerHTML=(metadata.verificationGuide || []).map((entry)=>`<div><h3>${escape(entry.title)}</h3>${paragraphs(entry.text)}${(entry.links || []).map((item)=>`<p>${link(item.url,item.label)}</p>`).join("")}</div>`).join("");
  }

  function entities() {
    const entries = [...(metadata.foundations || []), ...metadata.projects];
    return new Map(entries.map((p) => [p.id,p]));
  }
  function relationships() {
    const type = $("relationship-type").value;
    return metadata.relationships.filter((r) => (type === "all" || r.type === type) && (!selectedNode || r.from === selectedNode || r.to === selectedNode));
  }
  function selectRelationship(id, focus=false) {
    selectedRelationship = id;
    const r = metadata.relationships.find((x) => x.id === id);
    if (!r) return;
    selectedGroup = groupKey(r);
    const names = entities();
    $("relationship-detail").innerHTML = `<span class="eyebrow">RELATIONSHIP EVIDENCE</span><h3>${escape(r.title)}</h3><span class="relation-kind ${escape(r.type)}">${escape(types[r.type])}</span><p><strong>${escape(names.get(r.from)?.title || r.from)}</strong><br><span aria-hidden="true">↓</span> supplies <br><strong>${escape(names.get(r.to)?.title || r.to)}</strong></p>${paragraphs(r.summary)}<h4>Method and granularity</h4>${paragraphs(r.method)}<h4>Supplying version</h4><code>${escape(r.supplierVersion || "See evidence")}</code><h4>Consuming version</h4><code>${escape(r.consumerVersion || "See evidence")}</code><h4>Inspectable evidence</h4>${r.evidence?.length ? `<ul>${r.evidence.map((e) => `<li>${link(e.url,e.label)}</li>`).join("")}</ul>` : "<p>No formal declaration dependency is asserted by this relationship.</p>"}`;
    const count=metadata.relationships.filter((x)=>groupKey(x)===selectedGroup).length;
    if(count>1)$("relationship-detail").insertAdjacentHTML("afterbegin",`<button class="relationship-button ${escape(r.type)}" type="button" data-group="${escape(selectedGroup)}">Inspect all ${count} records for this arrow</button>`);
    renderGraph();
    if (focus) $("relationship-detail").scrollIntoView({block:"nearest",behavior:"smooth"});
  }

  function selectGroup(key) {
    const group=groupRelationships(relationships()).find((g)=>g.key===key);
    if(!group)return;
    if(group.records.length===1){selectRelationship(group.records[0].id);return;}
    selectedGroup=key;selectedRelationship=null;
    const names=entities();
    $("relationship-detail").innerHTML=`<span class="eyebrow">GROUPED RELATIONSHIP EVIDENCE</span><h3>${escape(types[group.type])}</h3><span class="relation-kind ${escape(group.type)}">${group.records.length} evidence records</span><p><strong>${escape(names.get(group.from)?.title || group.from)}</strong> supplies <strong>${escape(names.get(group.to)?.title || group.to)}</strong>.</p><p>This arrow combines relationships of the same type and direction. Select a record to inspect its statement, versions and verification method.</p>${group.records.map((r)=>`<button class="relationship-button ${escape(r.type)}" type="button" data-relationship="${escape(r.id)}">${escape(r.title)}</button>`).join("")}`;
    renderGraph();
  }

  function renderGraph() {
    const rs = relationships(), names = entities(), foundations = metadata.foundations || [], projects = metadata.projects;
    const groups=groupRelationships(rs);
    const positions = new Map();
    const distribute = (items,y) => items.forEach((p,i) => positions.set(p.id,{x:500+(i-(items.length-1)/2)*Math.min(300,760/Math.max(1,items.length-1)),y}));
    distribute(foundations,75); distribute(projects,360);
    const referenced = new Set(rs.flatMap((r) => [r.from,r.to]));
    const byPair = new Map();
    groups.forEach((r) => { const k=JSON.stringify([r.from,r.to]); if(!byPair.has(k))byPair.set(k,[]);byPair.get(k).push(r); });
    let svg = `<defs>${Object.entries(colors).map(([type,color]) => `<marker id="arrow-${type}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto"><path d="M 0 0 L 10 5 L 0 10 z" fill="${color}"/></marker>`).join("")}</defs>`;
    groups.forEach((r) => {
      const from=positions.get(r.from),to=positions.get(r.to); if(!from||!to)return;
      const sameRow=from.y===to.y, pair=byPair.get(JSON.stringify([r.from,r.to])), index=pair.indexOf(r)-(pair.length-1)/2;
      const bend=index*Math.min(16,48/Math.max(1,pair.length-1));
      let d;
      if(sameRow && Math.abs(from.x-to.x)>340){const y=from.y+37;d=`M ${from.x+bend} ${y} C ${from.x+bend} ${y+78}, ${to.x+bend} ${y+78}, ${to.x+bend} ${y}`;}
      else if(sameRow){const right=from.x<to.x;const x1=from.x+(right?119:-119),x2=to.x+(right?-119:119);d=`M ${x1} ${from.y+bend} L ${x2} ${to.y+bend}`;}
      else {d=`M ${from.x+bend} ${from.y+37} C ${from.x+bend} ${from.y+155}, ${to.x+bend} ${to.y-155}, ${to.x+bend} ${to.y-37}`;}
      const label=types[r.type]+": "+(names.get(r.from)?.title||r.from)+" supplies "+(names.get(r.to)?.title||r.to)+". "+r.records.length+" evidence record"+(r.records.length===1?"":"s");
      svg+=`<g class="dependency-edge ${escape(r.type)}${selectedGroup===r.key?" selected":""}" tabindex="0" role="button" data-group="${escape(r.key)}" aria-label="${escape(label)}"><title>${escape(label)}</title><path class="edge-target" d="${d}"/><path class="edge-visible" d="${d}" stroke="${colors[r.type]}" marker-end="url(#arrow-${r.type})"/></g>`;
    });
    positions.forEach((pos,id) => {
      const e=names.get(id),isProject=projects.some((p)=>p.id===id), muted=rs.length && !referenced.has(id);
      const title=e.shortTitle || e.title;
      const words=title.length>27?title.split(" "):[];
      let lines=[title];if(words.length){let half=Math.ceil(words.length/2);lines=[words.slice(0,half).join(" "),words.slice(half).join(" ")];}
      svg+=`<g class="graph-node${selectedNode===id?" selected":""}" tabindex="0" role="button" data-node="${escape(id)}" aria-label="Filter relationships involving ${escape(e.title)}"${muted?' opacity=".45"':""}><rect x="${pos.x-119}" y="${pos.y-37}" width="238" height="74" rx="7"/>${lines.map((line,i)=>`<text x="${pos.x}" y="${pos.y+(lines.length===1?-2:-12+i*20)}" text-anchor="middle">${escape(line)}</text>`).join("")}${lines.length===1?`<text class="node-subtitle" x="${pos.x}" y="${pos.y+20}" text-anchor="middle">${isProject?"Accepted project snapshot":"Pinned upstream library"}</text>`:""}</g>`;
    });
    $("dependency-graph").innerHTML=svg;
    $("graph-caption").textContent=groups.length+" arrow"+(groups.length===1?"":"s")+" representing "+rs.length+" evidence record"+(rs.length===1?"":"s")+(selectedNode?" involving "+names.get(selectedNode)?.title:"")+". One arrow per colour between each supplier and consumer. Select an arrow or an entry below to inspect the evidence.";
    $("relationship-list").innerHTML=rs.length?rs.map((r)=>`<button class="relationship-button ${escape(r.type)}" data-relationship="${escape(r.id)}" aria-pressed="${selectedRelationship===r.id}">${escape(r.title)}<small>${escape(types[r.type])} · ${escape(names.get(r.from)?.title||r.from)} → ${escape(names.get(r.to)?.title||r.to)}</small></button>`).join(""):"<p class=\"empty-relationships\">No relationships match this selection. Change the type or show all projects.</p>";
  }

  function activate(event) {
    const target=event.target.closest("[data-group], [data-relationship], [data-node]"); if(!target)return;
    if(event.type==="keydown" && !["Enter"," "].includes(event.key))return;
    if(event.type==="keydown")event.preventDefault();
    if(target.dataset.group)selectGroup(target.dataset.group);
    else if(target.dataset.relationship)selectRelationship(target.dataset.relationship);
    else {selectedNode=selectedNode===target.dataset.node?null:target.dataset.node;renderGraph();}
  }
  [$("dependency-graph"),$("relationship-list"),$("relationship-detail")].forEach((e)=>{e.addEventListener("click",activate);e.addEventListener("keydown",activate);});
  $("relationship-type").addEventListener("change",renderGraph);
  $("reset-graph").addEventListener("click",()=>{selectedNode=null;$("relationship-type").value="all";renderGraph();});
  fetch("metadata.json",{cache:"no-cache"}).then((response)=>{if(!response.ok)throw new Error("Metadata response "+response.status);return response.json();}).then((data)=>{metadata=data;renderProjects();renderVerificationGuide();renderGraph();const section=location.hash.slice(1);if(["projects","connections","verification"].includes(section))$(section).scrollIntoView({block:"start"});}).catch((error)=>{$("load-error").hidden=false;$("load-error").textContent="The snapshot metadata could not be loaded. Please reload this page. The three proof maps remain available at their existing URLs.";console.error(error);});
})();
