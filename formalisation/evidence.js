/* This inventory is source-position evidence; it does not infer proof-term edges. */
(() => {
  "use strict";
  const $=(id)=>document.getElementById(id);
  const make=(tag,text)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=String(text);return el;};
  const sourceLink=(url,text)=>{
    let valid=false;
    try{const u=new URL(url);valid=u.protocol==="https:" && /\/blob\/[a-f0-9]{40}\//.test(u.pathname);}catch{}
    const el=make(valid?"a":"span",text);if(valid)el.href=url;return el;
  };
  const search=$("search");let entries=[],totalReferences=0;
  function filter(updateAddress=true){
    const terms=search.value.toLocaleLowerCase().trim().split(/\s+/).filter(Boolean);let suppliers=0,references=0;
    entries.forEach((entry)=>{
      let matches=0;
      entry.refs.forEach((ref)=>{const match=terms.every((term)=>(entry.text+" "+ref.text).includes(term));ref.row.hidden=!match;if(match)matches++;});
      entry.row.hidden=matches===0;
      if(matches){suppliers++;references+=matches;}
      entry.count.textContent=matches+" recorded occurrence"+(matches===1?"":"s");
    });
    $("result-count").textContent=suppliers+" of "+entries.length+" supplying declarations · "+references+" of "+totalReferences+" recorded source occurrences"+(terms.length?" match this search.":".");
    $("declarations").hidden=suppliers===0;$("evidence-empty").hidden=suppliers>0;
    if(updateAddress){const u=new URL(location.href);if(search.value.trim())u.searchParams.set("q",search.value.trim());else u.searchParams.delete("q");history.replaceState(null,"",u);}
  }
  function render(data){
    $("evidence-title").textContent=data.title;
    $("evidence-method").replaceChildren(make("p",data.granularity),make("p",data.method));
    $("evidence-limitations").replaceChildren(...(data.limitations||[]).map((text)=>make("li",text)));
    const versions=$("evidence-versions");
    [["Supplying del Pezzo checkpoint",data.supplierCheckpoint],["Consuming Fano checkpoint",data.consumerCheckpoint],["Immutable public source revision",data.sourcePublication]].forEach(([label,value])=>{const p=make("p");p.append(make("strong",label),make("br"),make("code",value));versions.append(p);});
    const fragment=document.createDocumentFragment();
    entries=(data.supplyingDeclarations||[]).map((entry)=>{
      const s=entry.supplier,row=make("li"),details=make("details"),summary=make("summary"),count=make("span");
      summary.append(make("code",s.declaration),make("br"),count);details.append(summary);
      const supplier=make("p");supplier.append(make("strong","Supplier: "),sourceLink(s.sourceUrl,s.module+" · line "+s.line));details.append(supplier);
      const list=make("ol");list.setAttribute("aria-label","Consuming Fano source occurrences");
      const refs=(entry.references||[]).map((r)=>{
        const refrow=make("li"),p=make("p"),a=sourceLink(r.sourceUrl,r.declaration||"Recorded source position");
        p.append(a,make("br"),make("code",r.module+" · line "+r.line+", column "+r.column));refrow.append(p);list.append(refrow);
        return{row:refrow,text:[r.declaration,r.module,r.line].join(" ").toLocaleLowerCase()};
      });
      details.append(list);row.append(details);fragment.append(row);
      return{row,count,refs,text:[s.declaration,s.module].join(" ").toLocaleLowerCase()};
    });
    $("declarations").replaceChildren(fragment);
    totalReferences=entries.reduce((n,e)=>n+e.refs.length,0);
    const distinct=new Set((data.supplyingDeclarations||[]).map((e)=>e.supplier.declaration)).size;
    $("inventory-totals").textContent=distinct+" supplying declarations · "+totalReferences+" Lean-resolved source occurrences. Counts are derived from this published inventory.";
    search.value=new URLSearchParams(location.search).get("q")||"";filter(false);
  }
  function renderCompiled(data){
    const edges=data.directCrossProjectEdges||[],suppliers=new Set(edges.map((edge)=>edge.supplier.declaration));
    const type=edges.filter((edge)=>edge.position==="type").length,proof=edges.filter((edge)=>edge.position==="proof/value").length;
    const methods=Array.isArray(data.method)?data.method:[data.method];
    $("compiled-method").replaceChildren(...methods.filter(Boolean).map((text)=>make("p",text)));
    $("compiled-totals").textContent=edges.length+" direct cross-project constant edges · "+type+" in types · "+proof+" in proof or definition values · "+suppliers.size+" distinct supplying constants. These counts describe the compiled dependency boundary, separate from the source-occurrence inventory below.";
    $("compiled-limitations").replaceChildren(...(data.limitations||[]).map((text)=>make("li",text)));
    const roots=$("compiled-roots");
    (data.selectedRoots||[]).forEach((root)=>{
      const details=make("details"),summary=make("summary");summary.append(make("code",root.declaration));details.append(summary);
      const p=make("p");p.append(sourceLink(root.sourceUrl,"Inspect the selected root declaration"));details.append(p);
      const summaryText=root.present?"Present in the loaded compiled environment. Fano proof/value closure: "+root.fanoValueClosureSize+" constants; "+root.proofValueEdgeCount+" cross-project proof/value edges; "+root.distinctSupplyingConstants+" distinct supplying constants.":"The named root was not found in this inspected environment.";
      details.append(make("p",summaryText));
      if(root.edgeIndices?.length){const p=make("p");p.append(make("strong","Inspectable boundary edge indexes: "),make("code",root.edgeIndices.join(", ")));details.append(p);}
      roots.append(details);
    });
    $("compiled-evidence").hidden=false;
  }
  search.addEventListener("input",()=>filter());
  document.addEventListener("keydown",(e)=>{if(e.key==="/" && !["INPUT","TEXTAREA","SELECT"].includes(document.activeElement?.tagName)){e.preventDefault();search.focus();}});
  fetch("evidence/fano-source-references.json",{cache:"no-cache"}).then((r)=>{if(!r.ok)throw new Error("Evidence "+r.status);return r.json();}).then(render).catch((error)=>{$("evidence-error").hidden=false;$("inventory-totals").textContent="Evidence inventory unavailable.";console.error(error);});
  fetch("evidence/fano-compiled-dependencies.json",{cache:"no-cache"}).then((r)=>{if(!r.ok)return null;return r.json();}).then((data)=>{if(data)renderCompiled(data);}).catch(()=>{});
})();
