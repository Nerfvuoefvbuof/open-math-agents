/**
 * Reconstruct the asymmetric certificates and final diagonal sweep for
 * Refined.lean, using the family of base lines from Improved.lean.
 * Run with Node 22 or later from any directory. No package install required.
 * The optional --search reruns the numerical simplex search as a diagnostic.
 * The Lean kernel independently verifies all the resulting certificates.
 */
import {readFileSync} from 'node:fs'
const input=name=>readFileSync(new URL(name,import.meta.url),'utf8')
const source = input('Improved.lean')
const originalLines = Array.from(source.split('def lines0')[1].split('def candidates')[0].matchAll(/⟨(\d+), (\d+)⟩/gu),
  ([_,a,b])=>[Number(b)*1e-11,Number(a)*1e-11])
if(originalLines.length!==66)throw Error('Expected 66 original lines')
const chosen = [0.205243035,0.267070986,1.522269937,0.630597074,0.385024269,0.480887701,0.009010449,0.007287723]
const blueCosts = [1.065,1.055,1.045,1.035,1.025,1.015,1.005]

// Given two lines in the symmetric hull, solve for the two positive weights
// that saturate both projection bounds. Search over pairs of adjacent lines.
// For any fixed pair, both endpoints of a degree band must pass the test.
const cc=originalLines,all=cc.concat(cc.slice(0,-1).reverse().map(([a,b])=>[b,a])), L=x=>-Math.log(x), T=.9999999, D=(x,z)=>(x+(1-x)*z)*Math.log(1+(1-x)*z/x)+(1-x)*(1-z)*Math.log(1-z),eps=1e-6;
const line=t=>{let l=Math.floor(t),r=t-l;return all[l].map((a,i)=>a*(1-r)+r*all[l+1][i])}
let orig=[.21955234,.272047,1.36926654,.896];
function costs(U,V,p,i,j,[red,blue,r,cap]=orig) {
 if(i<0||j<0||i>=130||j>=130)return [1e3];
 let [a,c]=line(i), [b,d]=line(j);
 let den=a*b-c*d-U*(b-c)-V*(a-d),J=(U*b-V*d)/den,K=(V*a-U*c)/den;
 if(J<=0||K<=0||J>5.629||K>5.629)return [1e3]
 let q=T-p,rm=Math.exp((J+eps)*L(p)+(K+eps)*D(q,blue)+3*eps-J*a),bm=Math.exp((K+eps)*L(q)+(J+eps)*D(p,red)+3*eps-K*b)
 return [rm+r*bm-cap,i,j,J,K,a,b,c,d,rm,bm]
}
function seek(U,V,x,y=x,offer=orig) {
 let best=[1e3,69,29]
 for(let step of [2,.5,.1,.02,.004,.0008,.00016,.000032,.0000064]){
 let [v,a,b]=best;
 for(let i=-6;i<=6;i++)for(let j=-6;j<=6;j++){
 let z=costs(U,V,x,a+i*step,b+j*step,offer);
 z[0]=Math.max(z[0],costs(U,V,y,a+i*step,b+j*step,offer)[0]);
 if(z[0]<best[0])best=z;
 }}
 return best;
}
// Compute supporting tangents for the polynomial minorant in either
// orientation. The difference-coordinate residual is quadratic.
function gp(P,s,t,k,y=0,active=s>=-5){
 let [z,a,b,w,d,a2,r]=P,c=active?r*.99999*Math.exp(t):0;
 return c*(1-t+(1+z)*s/2)+y-(a+a2)*s/2-k*s*s/4-(c*(1-z)-a+a2)**2/(4*k);
}
function gpSlope(P,s) {
 let [z,a,b,w,d,a2,r]=P;
 if(s<-5)return 0;
 let k=b*(1+w*s)**16+d,h=(1+z)*s/2+(1-z)*(a-a2)/(2*k),e=(1-z)**2/(2*k);
 let t=Math.min(h,Math.log((1+Math.max(0,h))/(r*e)));
 for(let i=0;i<9;i++){let m=e*r*Math.exp(t)*.99999; t-=(t+m-h)/(1+m)}
 return t;
}
function gpC(P,s){
 let [z,a,b,w,d]=P, k=b*(1+w*s)**16+d, t=gpSlope(P,s);
 return gp(P,s,t,k,.99999*1e-11*Math.exp(-.19*s));
}
function findWorst(P,lo=-8,hi=11,step=.35){
 let worst=[gpC(P,lo),lo],x=lo+step,m=worst[0],n=gpC(P,x);
 for(;x+step<hi;x+=step){
 let q=gpC(P,x+step);
 if(n<m&&n<=q){
 let a=x-step,b=x+step;
 for(let i=0;i<26;i++){let l=a+(b-a)*.4,r=b-(b-a)*.4;if(gpC(P,l)<gpC(P,r))b=r;else a=l}
 let c=gpC(P,(a+b)/2);if(c<worst[0])worst=[c,(a+b)/2]
 }
 m=n;n=q
 }
 return worst;
}
function pair([u,v,r,a,a2,b,w,d]) {return [[v,a,b,w,d,a2,1],[u,a2,b,w,d,a,r]]}
function capOf(par){
 let [P,Q]=pair(par);
 return Math.min(findWorst(P)[0],findWorst(Q)[0],findWorst(P,-350,-8,2)[0],gpC(P,-5.0001),gpC(Q,-5.0001));
}
function quality(par){
 let [u,v,r,a,a2,b,w,d]=par;
 if(u<.2||v<.2||r<1||a<0||a2<0||b<.3||w<.004||d<.00001)return 1e5;
 let cap=capOf(par); if(!(cap<1&&cap>.5))return 1e5;
 let val=costs(.29332,1.035,.655,61.7269,27,[u,v,r,cap])[0]
 return val;
}
let o=[.21955234,.272047,1.36926654,.582216,.403636,.487749,.009215,.00052];

function nm(f,x,dx,n=200){
 let pts=[x,...x.map((v,j)=>x.map((u,i)=>i===j?u+dx[i]:u))].map(y=>[f(y),y]),m=x.length;
 for(let it=0;it<n;it++){
  pts.sort((x,y)=>x[0]-y[0]);let c=x.map((_,j)=>pts.slice(0,m).reduce((a,b)=>a+b[1][j],0)/m);
  let mv=(k)=>{let v=c.map((t,i)=>t+k*(t-pts[m][1][i]));return [f(v),v]};
  let r=mv(1);
  if(r[0]<pts[0][0]){let e=mv(2);pts[m]=r[0]<e[0]?r:e}
  else if(r[0]<pts[m-1][0])pts[m]=r;
  else {let q=mv(r[0]<pts[m][0]?.5:-.5);
  if(q[0]<Math.min(r[0],pts[m][0]))pts[m]=q;
  else for(let i=1;i<=m;i++){let z=pts[0][1].map((t,j)=>(t+pts[i][1][j])/2);pts[i]=[f(z),z]}}
 }
 return pts.sort((x,y)=>x[0]-y[0])[0]
}

if (process.argv.includes('--search')) {
  let best=[quality(chosen),chosen]
  for(let d of [1,.3,1.5,-.3,.25,.12,.078]) {
    let result=nm(quality,best[1],[.003,.005,.04,.01,.01,.007,.0002,.00005].map(x=>x*d),700)
    if(result[0]<best[0])best=result
  }
  console.log('Exploratory objective and provisional profile',best)
}

// Greedily choose a patch using the four quadratic inequalities.
function gridA(P,cap) {
 let start=-204800000, end=204800000, out=[];
 let [z,a,b,w,d]=P;
 function f(s){return b*(1+w*s)**16+d}
 function check(l,r){
   let x=l/1e5,y=r/1e5,m=(x+y)/2;
   let t=Math.round(gpSlope(P,m)*1e5)/1e5;
   let k0=1+w*x<0?d:f(x), k1=Math.max(f(x),f(y));
   for(let s of [x,y])for(let k of [k0,k1]){
    let e=.99999*1e-11*Math.exp(-.19*y);
    let C=gp(P,s,t,k,e,m>=-5);
    if(!(C>=cap+1e-7))return null
   }
   return [r,Math.round(t*1e5)]
 }
 for(let i=start;i<end;){
   let l=i,h=end+1;
   while(h-l>1){let m=Math.floor((l+h)/2);if(check(i,m))l=m;else h=m}
   if(l===i)throw Error('fail at '+i);
   if(l<end&&l-i>10)l=i+Math.floor((l-i)*.97);
   let res=check(i,l);if(!res)throw Error('miss '+i+' '+l);
   out.push(res);i=l;
 }
 return out;
}
// Cover the degree bands for each additional line.
const asymOffer=[...chosen.slice(0,3),.91421];
function buildSeg(U,V,full=true){
 let start=Math.floor((1-Math.exp(-V)-.00001)*1e11),end=Math.ceil((Math.exp(-U)+.00001)*1e11),out=[];
 if(!full)end=Math.min(end,67500000000);
 for(let l=start;l<end;){
  let h=end+1,r=l;
  while(h-r>1){let m=Math.floor((r+h)/2);if(seek(U,V,l/1e11,m/1e11,asymOffer)[0]<-2e-6)r=m;else h=m}
  if(r-l<5000)return null;
  let [gap,i,j,J,K,a,b,c,d]=seek(U,V,l/1e11,r/1e11,asymOffer);
  out.push([l,r,i,j,[J,K,a,b,c,d],gap]);l=r;
  if(out.length>20)return null;
 }
 return out
}
function closed(V){
 let Umin=.26,Umax=.33;
 for(let k=0;k<15;k++){
 let U=(Umax+Umin)/2;
 let worst=-100;
 for(let p=Math.max(1-Math.exp(-V)-1e-5,.642);p<=.665;p+=.0006)worst=Math.max(worst,seek(U,V,p,p,asymOffer)[0]);
 if(worst<-.00002)Umax=U;else Umin=U
 }
 let u=Math.ceil(Umax*1e6)/1e6;
 for(let i=0;i<20;i++,u+=.000005){
 let s=buildSeg(u,V);
 if(s)return [Number(u.toFixed(6)),s]
 }
 throw Error("cannot solve "+V)
}
const asymmetricGrids=pair(chosen).map(P=>gridA(P,.914235))
const asLines = new Map(blueCosts.map(v=>[v,closed(v)]))
const sortedLines = originalLines.map((a,i)=>[...a,i])
  .filter(([a,b])=>a<1.005||a>1.065)
  .concat(blueCosts.map((v,i)=>[v,asLines.get(v)[0],66+i]))
  .sort(([a,b],[c,d])=>c-a)

// Use the enlarged hull for the diagonal degree sweep.
const finalSweep = (() => {
const cands=sortedLines, z=.30, cap=.83718, T=.9999999, xmid=T/2, eps=1e-6, L=x=>-Math.log(x);
const D=(p)=> (p+(1-p)*z)*Math.log(1+(1-p)*z/p)+(1-p)*(1-z)*Math.log(1-z);
function interpol(i){
 let t=Math.floor(i), k=i-t; return cands[t].map((x,h)=>x*(1-k)+k*cands[t+1][h]);
}
function proj(U,i,j){
 let [a,c]=interpol(i), [b,d]=interpol(j);
 let V=(a*b-c*d)/U - a-b+c+d;
 let J=(b-d)/V, K=(a-c)/V;return [J,K,a,b,c,d]
}
function price(p,[J,K,a,b]){
 let q=T-p;
 if(J<=0||K<=0||J>5.629||K>5.629)return 10000;
 return Math.exp((J+eps)*L(p)+(K+eps)*D(q)+3*eps-J*a)+Math.exp((K+eps)*L(q)+(J+eps)*D(p)+3*eps-K*b)
}
function opt(U,lo,hi=lo,init=54) {
 let best=[10000,init,init]
 for(let d of [1,.2,.04,.008,.0016,.00032,.000064,.0000128,.00000256,.000000512]){
 let [v,u,w]=best;
 for(let y=-10;y<=10;y++)for(let x=-10;x<=10;x++){
 let i=u+x*d,j=w+y*d;
 if(i<10||j<10||i>=cands.length-1||j>=cands.length-1)continue;
 let pr=proj(U,i,j);
 let hv=Math.max(price(lo,pr),price(hi,pr)); if(hv<best[0])best=[hv,i,j,pr];
 }}
 return [best[0]-cap,...best.slice(1)]
}

function segs(U=.567929) {
 let start=Math.round(xmid*1e11), end=start+6700000000, out=[];
 for(let l=start;l<end;){
  let r=l,h=end+1;
  while(h-r>1){let m=Math.floor((r+h)/2); if(opt(U,l/1e11,m/1e11)[0]<-2e-6)r=m;else h=m}
  if(r<=l)throw Error("fail at "+l);
  let [gap,i,j,pr]=opt(U,l/1e11,r/1e11);
  out.push([l,r,i,j,pr,gap]);l=r;
 }
 return [...out.slice().reverse().map(([l,r,i,j,[J,K,a,b,c,d],gap])=>[2*start-r,2*start-l,j,i,[K,J,b,a,d,c],gap]),...out]
}
return segs(.567581)
})()

// Convert to the fixed precision used by the proof. Each logarithmic
// witness, both projections and all greedy tests use integer arithmetic.
function refine(){
 const n=BigInt(1e11), hh=n*16n**11n;
 function chk(c,msg){if(!c)throw Error(msg)}
 function expQ(t){for(let i=0;i<11;i++)t=t**16n/hh**15n;return t}
 function plus(a,b,t) {chk(a*hh<expQ(hh+t)*b,'plus failure '+[a,b,t])}
 function minus(a,b,t){chk(a*hh<expQ(hh-t)*b,'minus failure '+[a,b,t])}
 function rnd(x){return BigInt(Math.round(x*1e11))}
 function up(x){return rnd(x)+100n}
 let ex=100000n,T=99999990000n;
 let P=chosen,[z1,z2,ratio]=P.slice(0,3).map(rnd),L1=rnd(-Math.log(1-P[0]))-20n,L2=rnd(-Math.log(1-P[1]))-20n,
 cap=rnd(.91421);
 minus(n-z1,n,L1);minus(n-z2,n,L2);
 let grids=asymmetricGrids,txt='';
 for(let v=0;v<=1;v++){
  txt+='def asymGrid'+v+' : List (ℤ × ℤ) :=\n  ['+grids[v].map(([a,b],i)=>(i>0&&i%5===0?'\n   ':'')+'('+a+', '+b+')').join(', ')+']\n\n';
 }
 txt+='def asymOffer : Offer := ⟨'+[z1,z2,ratio,cap,L1,L2].join(', ')+'⟩\n\n';
 const cc=originalLines, orig=cc.map(([a,b],i)=>[a,b,2*i+1]).concat(cc.slice(0,-1).map(([a,b],i)=>[b,a,2*i]).reverse());
 const newC=sortedLines.map(([a,b,i])=>[a+(i>=66?8e-8:0),b+(i>=66?8e-8:0),2*i+1]);
 function anchor(i,cand){
  let l=Math.floor(i),h=l+1,t=rnd(h-i);
  let [a,b]=cand[l].slice(0,2).map((x,y)=>(rnd(x)*t+rnd(cand[h][y])*(n-t)+n-1n)/n)
  return [a,b,'⟨'+[cand[l][2],cand[h][2],t,b].join(', ')+'⟩'];
 }
 function logs(p,z){
   let i=up(-Math.log(Number(p)/1e11)),b=up(Math.log(1+Number(z)*1e-11*Number(n-p)/Number(p)));
   plus(n,p,i);plus(p*n+(n-p)*z,p*n,b);return [i,b]
 }
 function price(j,k,a,q,x,y,z,ld){
   let dd=(j*a*n*n+(k+ex)*(n-q)*(n-z)*ld-(j+ex)*x[0]*n*n-(k+ex)*(q*n+(n-q)*z)*y[1])/n**3n-3n*ex-2n;
   let r=up(Math.exp(-Number(dd)/1e11));
   chk(dd>0n,'dd');plus(n,r,dd);return [r,dd];
 }
 const dz=rnd(.3), dLd=rnd(-Math.log(.7))-20n;
 function endpoint(p,j,k,a,b,symm) {
   let q=T-p,R=symm?dz:z1,B=symm?dz:z2,x=logs(p,R),y=logs(q,B),r=price(j,k,a,q,x,y,B,symm?dLd:L2),l=price(k,j,b,p,y,x,R,symm?dLd:L1);
   chk(n*r[0]+(symm?n:ratio)*l[0]<=n*(symm?rnd(.83718):cap),'prices '+r[0]);return '⟨'+[x,y,r,l].map(h=>'⟨'+h.join(', ')+'⟩').join(', ')+'⟩'
 }
 function segment([lev,rev,i,k,[J,K]],U,V,symm){
   let cand=symm?newC:orig;
   let [a,c,A]=anchor(i,cand),[b,d,B]=anchor(k,cand),j=rnd(J),h=rnd(K),l=BigInt(lev),r=BigInt(rev);
   chk(j*a+h*d<=(n+j+h)*U&&h*b+j*c<=(n+j+h)*V,'cost '+[i,k]);
   chk(h+ex<=563000000000n&&j+ex<=563000000000n,'range');
   return '⟨'+[r,symm?'improvedOffer':'asymOffer',j,h,a,b].join(', ')+',\n      '+[A,B,U,V,0,n].join(', ')+',\n      '+endpoint(l,j,h,a,b,symm)+',\n      '+endpoint(r,j,h,a,b,symm)+'⟩'
 }
 function sweep(segs,U,V,symm){
  let first=BigInt(segs[0][0]),last=BigInt(segs.at(-1)[1]);
  plus(n,n-first-1000n,V);plus(n,n-(T-last)-1000n,U);
  return '⟨'+first+', '+last+',\n   ['+segs.map(s=>segment(s,U,V,symm)).join(',\n    ')+']⟩'
 }
 const vs=blueCosts;
 let sweeps=[],lines=[];
 for(let v of vs){
   let [u,ss]=asLines.get(v), U=rnd(u)+8000n,V=rnd(v)+8000n;
   lines.push('⟨'+U+', '+V+'⟩');
   sweeps.push(sweep(ss,U,V,false));
 }
 txt+='def extraLines : List Line :=\n  ['+lines.join(',\n   ')+']\n\ndef extended := candidates ++ extraLines\n\n';
 txt+='def extraProofs : List SweepProof :=\n  ['+sweeps.join(',\n   ')+']\n\n';
 let U=rnd(.56758108);minus(100000n,311168n,2n*U);
 txt+='def finalProof : SweepProof :=\n  '+sweep(finalSweep,U,U,true)+'\n\n';
 return txt;
}
const result=refine()
const file=input('Refined.lean')
const expected=file.slice(file.indexOf('def asymGrid0'),file.indexOf('private theorem asym_valid'))
const clean=s=>s.replace(/\s+/gu,'')
if(clean(result)!==clean(expected)){
 const q=clean(result),e=clean(expected)
 let i=0;while(i<q.length&&q[i]===e[i])i++
 throw Error('Certificate mismatch at '+i+' '+q.slice(i,i+50)+' vs '+e.slice(i,i+50))
}
console.log('Matched', asymmetricGrids.map(g=>g.length), 'enclosure intervals,', asLines.size,
  'extra lines and',finalSweep.length,'diagonal degree segments')
console.log('Numerical base',Math.exp(2*.56758108),'strictly below',311168/100000)
