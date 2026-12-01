/* Search the published lexical source index without changing declaration URLs. */
(() => {
  "use strict";
  const search=document.getElementById("search"),list=document.getElementById("declarations"),count=document.getElementById("result-count");
  if(!search||!list||!count)return;
  const entries=[...list.children].map((row)=>({row,text:row.textContent.toLocaleLowerCase()}));
  const empty=document.createElement("p");empty.className="source-search-empty";empty.hidden=true;empty.textContent="No declarations match this search. Try a shorter declaration or module name.";list.after(empty);
  count.setAttribute("role","status");count.setAttribute("aria-live","polite");search.setAttribute("aria-controls","declarations");
  const params=new URLSearchParams(location.search);search.value=params.get("q")||"";
  function filter(updateAddress=true){
    const terms=search.value.trim().toLocaleLowerCase().split(/\s+/).filter(Boolean);let visible=0;
    entries.forEach(({row,text})=>{const match=terms.every((term)=>text.includes(term));row.hidden=!match;if(match)visible++;});
    count.textContent=visible+" of "+entries.length+" lexical declaration entries"+(terms.length?" match this search":"")+".";
    list.hidden=visible===0;empty.hidden=visible>0;
    if(updateAddress){const url=new URL(location.href);if(search.value.trim())url.searchParams.set("q",search.value.trim());else url.searchParams.delete("q");history.replaceState(null,"",url);}
  }
  search.addEventListener("input",()=>filter());
  document.addEventListener("keydown",(e)=>{if(e.key==="/" && !["INPUT","TEXTAREA","SELECT"].includes(document.activeElement?.tagName)){e.preventDefault();search.focus();}});
  filter(false);
})();
