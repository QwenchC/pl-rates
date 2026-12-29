const $=s=>document.querySelector(s), E=new URLSearchParams(location.search).get("lang")==="en", L=(zh,en)=>E?en:zh, lang=E?"?lang=en":"?lang=zh",home="index.html"+lang,story="story.html"+lang,git="https://github.com/QwenchC/pl-rates",blob=git+"/blob/v1.0.1/",doi='10.5281/zenodo.25726066',roman=['I','II','III','IV','V','VI'],source='https://arxiv.org/pdf/2612.26582v1#page=7';
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
document.documentElement.lang=E?'en':'zh-CN';
function header(article=false){
 const h=article?home:'';
 return `<header><div class="wrap nav"><a class="brand" href="${home}"><img src="assets/mark.svg" width="35" height="35" alt="">PL <i>Rates</i></a>
 <nav><a href="${h}#lab">${L('速率实验','Rate explorer')}</a><a href="${h}#papers">${L('六篇论文','Papers')}</a><a href="${h}#proofs">${L('形式化验证','Lean proofs')}</a><a class="${article?'on':''}" href="${story}">${L('研究纪实','Field notes')}</a></nav>
 <div class="actions"><a class="language" id="language" href="?lang=${E?'zh':'en'}">${E?'中文':'English'}</a><a href="${git}">GitHub ↗</a></div></div></header>`
}
function common(){
 const sw=$('#language');function loc(){sw.href='?lang='+(E?'zh':'en')+location.hash}
 loc();window.addEventListener('hashchange',loc)
 if(location.hash)requestAnimationFrame(()=>document.getElementById(location.hash.slice(1))?.scrollIntoView())
}
function footer(){return `<footer><div class="wrap"><div>Qinqi Sun · 2026　<a href="${git}/blob/main/DISCLOSURE.md">${L('研究与 AI 披露','AI disclosure')} ↗</a></div><div><a href="LICENSE-PAPERS">CC BY 4.0</a>　<a href="LICENSE">Apache 2.0</a>　<a href="NOTICE">NOTICE</a>　<a href="#top">↑ ${L('顶部','Top')}</a></div></div></footer>`}
function trace(){
const xy=([x,y])=>[+(50+(x+3.71)*49).toFixed(3),+(410-y*49).toFixed(3)]
const pts=fig.X.map(xy), z=fig.Z.map(xy)
const labels=['₀','₁','₂','₃','₄','₅','₆']
return `<svg viewBox="0 0 635 468" role="img" aria-label="${L('取等函数上的梯度下降轨迹','Gradient steps on a planar extremizer')}"><g font-size="21" fill="currentColor">
<polyline fill="none" stroke="#197d70" stroke-width="4" points="${fig.Trace.map(xy).join(' ')}"/>
<polyline fill="none" stroke="currentColor" stroke-width="2" points="${pts.join(' ')}"/>
${pts.slice(0,7).map(([x,y],i)=>`<circle cx="${x}" cy="${y}" r="5"/><text x="${x-13-(i&&i%2===0?18:0)}" y="${y+(i&&i%2===0?-14:28)}">x${labels[i]}</text><circle cx="${z[i][0]}" cy="${z[i][1]}" r="5.5" fill="white" stroke="#197d70" stroke-width="2"/>`).join('')}
<circle cx="${z[12][0]}" cy="${z[12][1]}" r="7" fill="#d65829"/><text x="592" y="39">o</text>
<text x="53" y="65" font-size="25">p = ¼</text><text x="53" y="97" font-size="18">ℓ = −1</text>
<polyline id="live" fill="none" stroke="#d65829" stroke-width="4"/><circle id="tracepoint" r="8" fill="#d65829" stroke="white" stroke-width="2"/></g></svg>
<div class="slider"><label for="iter">${L('迭代步','Step')} <output id="it"></output></label><input type="range" id="iter" min="0" max="6" step="1" value="3"></div>`
}
function setupTrace(){const draw=()=>{const n=+$('#iter').value;const pts=fig.X.map(([x,y])=>[50+(x+3.71)*49,410-y*49]);$('#it').value=n;$('#live').setAttribute('points',pts.slice(0,n+1).join(' '));$('#tracepoint').setAttribute('cx',pts[n][0]);$('#tracepoint').setAttribute('cy',pts[n][1])};$('#iter').oninput=draw;draw()}