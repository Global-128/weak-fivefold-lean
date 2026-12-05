() => {
 const pages=[], report=[], W=171*96/25.4, H=259.7*96/25.4;
 const $=s=>[...document.querySelectorAll(s)];
 const note=document.createElement('div');
 document.body.appendChild(note);
 for (let a of $('.eq')) {
   let v=a.querySelector('.katex-html'), tag=v.querySelector('.tag');
   let width=[...v.children].filter(c=>!c.classList.contains('tag')).reduce((s,c)=>s+c.getBoundingClientRect().width,0);
   if(tag) width+=2*(tag.getBoundingClientRect().width+10);
   if (width>W-5) {a.style.fontSize=(W-8)/width+'em';report.push(['scale', Math.round(width),a.textContent.slice(0,22)])}
 }
 for(const sec of $('section')){
  let code=sec.dataset.code,title=sec.querySelector('h1').textContent;
  let blocks=[...sec.children], n=blocks.length, plan;
  for(let size=15.05;size>=13.8;size-=.15) {
   sec.style.fontSize=size+'px';
   let ht=blocks.map(x=>x.getBoundingClientRect().height),tot=ht.reduce((s,t)=>s+t,0);
   const np=Math.ceil(tot/H);
   let dp=Array(n+1).fill(null);dp[0]={val:0,path:[]};
   for(let i=0;i<n;i++){
     if(!dp[i])continue;
     for(let j=i+1,cum=0;j<=n;j++){
       cum+=ht[j-1];if(cum>H)break;
       let prev=blocks[j-1], next=blocks[j];
       if(/^H/.test(prev.tagName))continue;
       let cost=1100000+(H-cum)**2;
       if(next?.className=='eq')cost+=13500;
       if(next && /^H/.test(next.tagName))cost-=10000;
       if(next&&/hence$|gives$|obtain$|we have$|satisfies$|yields$|follows that$/.test(prev.textContent))cost+=20500;
       if(!dp[j]||dp[j].val>dp[i].val+cost)dp[j]={val:dp[i].val+cost,path:dp[i].path.concat([[i,j,Math.round(cum)]])};
     }
   }
   let now=dp[n].path;
   if(!plan||plan.path.length>now.length)plan={size,path:now};
   if(now.length===1 || (now.length===np && tot/H/np>.82))break;
  }
  report.push([code,plan.size,plan.path.map(v=>v[2])])
  for(let [i,j,height] of plan.path){
    let sheet=document.createElement('div');sheet.className='sheet';sheet.style.fontSize=plan.size+'px';
    let heading=title.replace(/^[A-G](?=[A-Z])/,'');
    sheet.innerHTML='<div class="running"><b>DISCRETE GEOMETRY   /   LEAN 4</b><span>'+(code=='0'?'Local symmetry':(code=='8'?'Conclusion and scope':code+'   '+heading.slice(0,74)))+'</span></div>';
    for(let k=i;k<j;k++)sheet.appendChild(blocks[k]);
    pages.push(sheet);
  }
 }
 document.body.replaceChildren(...pages);
 pages.forEach((p,i)=>{p.insertAdjacentHTML('beforeend','<div class="folio"><span>Weak fivefold symmetry    /    6 December 2026</span><b>'+String(i+1).padStart(2,'0')+'　/　'+pages.length+'</b></div>')});
 const errors=[];
 for(let [i,p] of pages.entries()){
  const box=p.getBoundingClientRect();
  for(let a of p.querySelectorAll('.base,.tag,table,h1,h2,p,li')){
    let b=a.getBoundingClientRect(); if(b.left<box.left+65||b.right>box.right-65||b.bottom>box.bottom-65)errors.push([i+1,a.textContent.slice(0,25)]);
  }
 }
 return {report,errors};
}
