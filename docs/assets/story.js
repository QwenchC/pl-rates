const [headline,credit,chapters]=notes[+E]
document.title=headline+' · PL Rates'
document.body.id='top'
document.body.innerHTML=header(true)+`<main class="reading">
<div class="wrap storyhead"><div class="tag">PL RATES　/　${L('研究纪实','Field notes')}</div>
<h1>${L('从 <em>4/685</em> 开始','It started with <em>4/685</em>')}</h1>
<p>${L('一道公开问题与六篇最优化论文','An open question and six papers on optimization')}</p>
<div class="credit">${credit}　<a href="article.pdf">${L('双语 PDF','Bilingual PDF')} ↗</a></div></div>
<div class="wrap sheet"><aside><div class="tag">${L('本文目录','Contents')}</div>${chapters.map(([t],i)=>`<a href="#s${i+1}"><small>0${i+1}</small>${t}</a>`).join('')}<a href="${home}#lab">↗　${L('交互速率图','Rate explorer')}</a></aside>
<article>${chapters.map(([t,h],i)=>`<section id="s${i+1}"><div class="running">PL RATES　 /　 ${L('研究纪实','FIELD NOTES')}　　0${i+1} / 04</div><h2><small>0${i+1}</small>${t}</h2>${h}</section>`).join('')}
<div class="buttons"><a class="btn" href="${home}#lab">${L('体验速率实验','Explore the rates')} →</a><a href="${home}#proofs">${L('查阅证明','Browse proofs')} ↗</a></div></article></div>
</main>`+footer()
$('.geometry').innerHTML=trace()
setupTrace();common()
let links=document.querySelectorAll('aside a')
function active(){let ix=0;chapters.forEach((_,i)=>{if($('#s'+(i+1)).getBoundingClientRect().top<innerHeight*.35)ix=i});links.forEach((x,i)=>x.classList.toggle('active',i===ix))}
active();window.addEventListener('scroll',active,{passive:true})