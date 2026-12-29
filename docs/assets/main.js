const names=L(['常步长梯度下降','插值与性能估计','两次一阶查询','近端梯度法','相对梯度误差','固定查询预算'],['Constant steps','Interpolation','Two queries','Proximal gradients','Relative errors','Fixed budgets'])
const descr=L(['一个平面函数和同一起点，同时达到每个迭代步数的最坏界。','哪些观测值和梯度能来自同一个全局满足 PL 条件的光滑函数？','确定两次查询的确定性极小极大值，并证明一枚公平硬币可以严格改进它。','将问题推进到光滑项与凸正则项之和，给出正的常步长下的精确速率。','把对抗性相对误差化归为精确梯度问题，求出最优常步长。','在固定查询预算下研究小参数极限，比较随机化与梯度误差的影响。'],['One planar objective with one starting point attains the sharp bound at every horizon.','Which values and gradients can come from a single smooth objective satisfying PL everywhere?','The deterministic minimax value and a strict improvement from a single fair bit.','Sharp rates for a smooth term plus a convex regularizer under a global subgradient PL inequality.','A reduction of adversarial relative errors to exact gradients, with optimal step selection.','Small-parameter asymptotics for fixed query budgets, randomization and gradient error.'])
if(E)document.title='PL Rates · Sharp rates under the global PL inequality'
const tag=(num,t)=>`<div class="tag">${num} <b>/</b> ${t}</div>`
document.body.id='top'
document.body.innerHTML=header()+`<main>
<section class="wrap hero"><div class="lead"><div class="eyebrow"><i></i>${L('最优化研究系列','Optimization research')}　/　Qinqi Sun</div>
<h1>${L('梯度下降，<br><em>究竟能有多慢？</em>','How slow can<br><em>gradient descent</em><br>be?')}</h1>
<p>${L('第一篇给出全局 PL 不等式下中间步长的精确最坏速率。后五篇研究插值、近端方法、随机化与梯度误差。六篇均附 Lean 4 证明。','A sharp answer to an open question about gradient descent under the global PL inequality, followed by five extensions and a Lean 4 formalization.')}</p>
<div class="buttons"><a class="btn" href="papers/01-gradient-descent.pdf">${L('阅读第一篇','Read Paper I')} <span>↗</span></a><a class="plain" href="${story}">${L('研究纪实','Read the story')}　→</a></div></div>
<figure class="plate"><div class="plateTop">PL　/　01 <span>f (x) − f<sub>∗</sub></span></div><canvas id="art" width="1550" height="1125" aria-hidden="true"></canvas>
<figcaption><span>●</span> ${L('梯度下降示意图','Illustration of gradient descent')} <small>μ / L = p</small></figcaption></figure></section>
<section class="band"><div class="wrap stats">${[['06','系列论文','Working papers'],['74','编号结论','Numbered claims'],['4,210','Lean 本地模块','Local Lean modules'],['22,584','具名定理与引理','Named theorems & lemmas']].map(([n,z,e])=>`<div><strong>${n}</strong><span>${L(z,e)}</span></div>`).join('')}</div></section>
<section class="wrap block" id="lab">${tag('01',L('速率实验','Rate explorer'))}
<h2>${L('超出二次函数的预测','Beyond the quadratic prediction')}</h2>
<div class="intro">${L('Cortild 与 Ketels 在预印本第 5 节问，步长落在 1 < h < 2 − p 时，梯度下降一步后最多还会留下多少差距？固定 p = μ/L = 1/2，改变归一化步长 h = γL，比较三类函数能留下的最大目标差距比例。数值越小，最坏情形下的保证越好。','Cortild and Ketels asked how much of the gap can remain after one step in the range 1 < h < 2 − p. Fix p = μ/L = 1/2 and vary the normalized step h = γL. Lower ratios give stronger worst-case guarantees.')}</div>
<div class="experiment"><div class="plot"><div class="plotHead"><span>${L('一步后剩余比例','One-step gap ratio')}</span><button id="reset">${L('重置','Reset')}　h = 4/3 ↺</button></div>
<svg id="chart" viewBox="0 0 660 323" role="img" aria-label="${L('步长与单步最坏比率','Step versus worst-case ratio')}"></svg>
<div class="slider"><label for="step">h = <output id="h"></output></label><input type="range" min="600" max="900" step="1" value="800" id="step"></div>
</div><div class="readout"><small>${L('全局 PL · 精确最坏比率','Global PL · sharp ratio')}</small><div id="mainVal"></div>
${[L('凸 PL','Convex PL'),L('强凸基准','Strongly convex'),L('原显式上界','Earlier upper bound')].map((s,i)=>`<div class="val"><span><i class="line c${i}"></i>${s}</span><b id="v${i}"></b></div>`).join('')}
<p id="note" aria-live="polite"></p></div></div>
<p class="footnote">${L('交互图按第一篇图 1 的坐标插值，h = 4/3 处采用文中数值。精确公式见','The plot interpolates the coordinates in Figure 1. The values at h = 4/3 come from the text. See')} <a href="papers/01-gradient-descent.pdf#page=3">${L('第一篇定理 1','Paper I, Theorem 1')} ↗</a>　<a href="${source}">${L('原问题 · §5','Original question · §5')} ↗</a></p></section>
<section class="library" id="papers"><div class="wrap block">${tag('02',L('论文集','Manuscripts'))}
<h2>${L('一个问题，五个拓展','One problem, five extensions')}</h2>
<div class="list">${names.map((n,i)=>`<div class="paper"><span class="serial">${roman[i]}</span><h3><a href="papers/${fig.pdf[i]}.pdf">${n}</a></h3><p>${descr[i]}</p><div class="links"><a href="papers/${fig.pdf[i]}.pdf">PDF ↗</a><a href="${blob}papers/source/${fig.pdf[i]}/main.tex">TeX ↗</a><a href="${blob}verification/formal/Papers/Paper0${i+1}.lean">Lean ↗</a></div></div>`).join('')}</div>
</div></section>
<section class="wrap block" id="proofs">${tag('03',L('形式化验证','Formal verification'))}
<h2>${L('从论文查到证明','Trace a claim to its proof')}</h2><p class="intro">${L('73 条结论按原命题证明。第三篇引理 6 的一般形式有反例，修订后已证。展开条目可查校订后的 LaTeX 原文和关联的 Lean 声明。','73 claims were proved as stated. A counterexample led to the repair of Lemma 6 in Paper III. Open an item to see the revised LaTeX and linked Lean declarations.')}</p>
<div class="search"><label><span>⌕</span><input id="query" type="search" aria-label="${L('搜索证明','Find a proof')}" placeholder="${L('搜索标题、标签或 Lean 声明','Search titles, labels or Lean names')}"></label><select id="filter" aria-label="${L('按论文筛选','Filter by paper')}"><option value="0">${L('全部论文','All papers')}</option>${names.map((n,i)=>`<option value="${i+1}">${roman[i]}　${n}</option>`).join('')}</select></div>
<div id="items"></div><div class="pages"><span id="count"></span><button id="prev">← ${L('上一页','Previous')}</button><button id="next">${L('下一页','Next')} →</button></div>
<div class="links extra"><a href="verification.pdf">${L('中文验收报告','Audit report (ZH)')} ↗</a><a href="${blob}verification/REPRODUCE.md">${L('独立复跑指南','Reproduction guide')} ↗</a><a href="${blob}verification/ERRATA.md">${L('勘误记录','Corrections')} ↗</a></div></section>
<section class="feature"><div class="wrap">${tag('04',L('研究纪实','Field notes'))}<h2>${L('从 4/685 开始','It started with 4/685')}</h2><p>${L('一个很小的有理数差距，如何引出六篇论文和一次证明修订。','How a small rational gap led to six papers and a correction to a proof.')}</p><a href="${story}" class="btn">${L('阅读全文','Read the full story')}　→</a></div></section>
<section class="wrap block citation"><div><h2>${L('引用与披露','Citation & disclosure')}</h2><p>${L('Qinqi Sun 发起项目并选定最优化领域。OpenAI Codex 选择具体问题、提出数学结果和证明、起草论文并实现核验。数学、代码和参考文献仍待独立人工审阅。','Qinqi Sun initiated this project and chose optimization. OpenAI Codex selected the problem, developed the proposed results and proofs, drafted the manuscripts and implemented verification. Independent human review is pending.')}</p>
<a href="${blob}DISCLOSURE.md">${L('完整研究披露','Full disclosure')} ↗</a></div>
<div class="cite"><small>Zenodo　/　v1.0.1</small><p id="citation">Sun, Q. (2026). Sharp rates under the global Polyak–Łojasiewicz inequality (v1.0.1). Zenodo. <a href="https://doi.org/${doi}">https://doi.org/${doi}</a></p><button id="copy">${L('复制引用','Copy citation')}</button>　<a href="https://zenodo.org/records/25726065">${L('所有版本','All versions')} ↗</a></div></section></main>`+footer()
common()

function art(){
 const c=$('#art').getContext('2d');c.scale(2.5,2.5)
 const f=(u,v)=>.87*(u+.32*Math.sin(v*2.8))**2+.48*v*v
 const pt=(u,v)=>[310+218*u+65*v,333-89*v-99*f(u,v)]
 function stroke(path,color,width=1,fill=null){c.beginPath();for(let [x,y] of path)c.lineTo(x,y);if(fill){c.fillStyle=fill;c.fill()}c.strokeStyle=color;c.lineWidth=width;c.stroke()}
 for(let i=0;i<640;i+=25)for(let j=0;j<450;j+=25){c.fillStyle='#b3ece131';c.fillRect(i,j,1.3,1.3)}
 const row=v=>Array.from({length:81},(_,i)=>pt(i/40-1,v))
 for(let i=0;i<68;i++){
 let v=1-i/34, a=row(v),b=row(v-1/34)
 stroke([...a,...b.slice().reverse()],'#0f4a47',.3,'hsl('+ (172+i*.14)+' 52% '+(27-i*.20)+'%)')
 for(let j=0;j<=80;j+=2)stroke([a[j],b[j]],'#93dac495',.85)
 stroke(a,'rgba(165,235,205,'+(.98-i*.007)+')',i%4?.83:1.55)
 }
 stroke(row(-1),'#afe8ce',1.2)
 const points=[[.86,.89],[-.65,.65],[.48,.39],[-.31,.24],[.15,.10],[0,0]].map(([u,v])=>pt(u,v))
 stroke(points,'#073f3eb5',5);stroke(points,'#ffac63',2.7)
 points.forEach(([x,y],i)=>{c.beginPath();c.arc(x,y,i===0?7:5.7,0,Math.PI*2);c.fillStyle='#ffab58';c.fill();c.strokeStyle='#123d3c';c.lineWidth=2;c.stroke()
 if(i<4){c.font='italic 22px Georgia';c.fillStyle='#fff8da';c.shadowBlur=6;c.shadowColor='#002927';c.fillText('x'+'₀₁₂₃'[i],x+(i%2?-29:10),y-8);c.shadowBlur=0}})
}
art()
function interp(data,h){
 const i=data.findIndex(p=>p[0]>=h);if(i<1)return data[i<0?data.length-1:0][1]
 let [x,y]=data[i-1],[a,b]=data[i];return y+(b-y)*(h-x)/(a-x)
}
const chart=$('#chart'),input=$('#step')
function plot(){
 const h=+input.value/600, focus=+input.value===800;
 const X=x=>60+1152*(x-1),Y=y=>280-(y-.1)*1600
 const series=[['PL','#007667',''],['Convex','#bc5429',''],['Strong','#253f58','9 4 2 4'],['CK','#848781','6 5']]
 const vals=focus?[.1825615397990211,.16299101129755,1/9,2/9]:[interp(fig.PL,h),interp(fig.Convex,h),Math.max(1-h/2,h-1)**2,1-.5*h*(2.5-h)]
 let g=''
 for(let i=0;i<4;i++){let y=Y(.1+i*.05);g+='<path class="grid" d="M60 '+y+'H636"/><text x="46" y="'+(y+6)+'" text-anchor="end">'+(10+5*i)+'%</text>'}
 for(let i=0;i<=5;i++){let x=X(1+i/10);g+='<path class="grid" d="M'+x+' 22V280"/><text x="'+x+'" y="312" text-anchor="middle">'+(1+i/10).toFixed(1)+'</text>'}
 for(let i of [3,2,1,0]){const [key,color,dash]=series[i]
 g+='<polyline fill="none" stroke="'+color+'" stroke-dasharray="'+dash+'" stroke-width="'+(i==0?4:2.4)+'" points="'+fig[key].map(([x,y])=>X(x)+','+Y(y)).join(' ')+'"/>'}
 g+='<path stroke="#526760" stroke-width="1.5" d="M'+X(h)+' 20V282"/>'
 for(let i of [3,2,1,0])g+='<circle cx="'+X(h)+'" cy="'+Y(vals[i])+'" r="'+(i?5.2:7)+'" fill="'+series[i][1]+'" stroke="#fff" stroke-width="2"/>'
 chart.innerHTML=g
 $('#h').value=focus?'4/3':h.toFixed(4);$('#mainVal').textContent=(100*vals[0]).toFixed(3)+'%'
 vals.slice(1).forEach((t,i)=>$('#v'+i).textContent=(100*t).toFixed(3)+'%')
 let gap=100*(vals[0]-vals[2]);$('#note').textContent=gap<.0005?L('在当前显示精度下，全局 PL 与强凸基准重合。','The two ratios coincide at this precision.'):L('全局 PL 比强凸基准多保留约 '+gap.toFixed(3)+' 个百分点的初始差距。','Global PL leaves about '+gap.toFixed(3)+' percentage points more of the initial gap than strong convexity.')
}
input.oninput=plot;$('#reset').onclick=()=>{input.value=800;plot()}
function pick(e){const rect=chart.getBoundingClientRect();input.value=Math.round(600+(660*(e.clientX-rect.left)/rect.width-60)*300/576);plot()}
chart.onpointerdown=e=>{chart.setPointerCapture(e.pointerId);pick(e)}
chart.onpointermove=e=>{if(chart.hasPointerCapture(e.pointerId))pick(e)}
plot()
let page=0
function results(){
const term=$('#query').value.toLowerCase().trim(),paper=+$('#filter').value;
const rows=claims.filter(c=>(!paper||paper===c.p)&&[...c.title,c.label,...c.refs].join(' ').toLowerCase().includes(term))
const start=page*6
$('#items').innerHTML=rows.slice(start,start+6).map(c=>`<details class="result"><summary><small>${roman[c.p-1]} · ${c.id.split('-')[1]}</small><b>${esc(c.title[+E])}</b><em class="${c.fixed?'fix':''}">${c.fixed?L('校订后已证','Corrected'):L('已证','Proved')}</em></summary>
<div class="inside"><div class="links"><a href="papers/${fig.pdf[c.p-1]}.pdf">PDF ↗</a><a href="${blob}papers/source/${c.src}">${esc(c.label)} ↗</a>${c.fixed?'<a href="'+blob+'verification/ERRATA.md">'+L('勘误','Errata')+' ↗</a>':''}</div>
<pre>${esc(c.tex)}</pre>
<label>${L('关联声明','Lean declaration')} (${c.refs.length})<select>${c.refs.map(n=>'<option>'+esc(n)+'</option>').join('')}</select></label><div class="lean"></div></div></details>`).join('')||'<p>'+L('没有匹配项。请更换关键词或论文范围。','No matches. Try another keyword or paper.')+'</p>'
document.querySelectorAll('.inside select').forEach(sel=>{sel.onchange=()=>{let t=types[sel.value];sel.parentElement.nextElementSibling.innerHTML=`<pre>${esc(t.statement)}</pre><a href="${blob}verification/formal/${t.module.replaceAll('.','/')}.lean#L${t.line}">${t.module} · L${t.line} ↗</a>`};sel.onchange()})
$('#count').textContent=(rows.length?start+1:0)+'–'+Math.min(start+6,rows.length)+' / '+rows.length
$('#prev').disabled=!page;$('#next').disabled=start+6>=rows.length
}
$('#prev').onclick=()=>{page--;results()};$('#next').onclick=()=>{page++;results()}
$('#query').oninput=$('#filter').onchange=()=>{page=0;results()};results()
$('#copy').onclick=async()=>{try{await navigator.clipboard.writeText($('#citation').textContent);$('#copy').textContent=L('已复制 ✓','Copied ✓')}catch{let r=document.createRange();r.selectNodeContents($('#citation'));let s=getSelection();s.removeAllRanges();s.addRange(r);$('#copy').textContent=L('已选中，请复制','Selected, please copy')}}
