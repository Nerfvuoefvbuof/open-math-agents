/**
 * Recompute the symmetric enclosure and the final eight degree segments.
 * Run with Node 22 or later, passing Improved.lean as the optional argument.
 * Pass --search for a numerical profile optimization. The Lean proof
 * rechecks the chosen data independently and never calls this script.
 */
import {readFileSync} from 'node:fs'
const path = process.argv.slice(2).find(s => !s.startsWith('--')) ?? new URL('./Improved.lean', import.meta.url);
const src = readFileSync(path, 'utf8')
const cands = Array.from(src.split('def lines0')[1].split('def candidates')[0].matchAll(/⟨(\d+), (\d+)⟩/gu),
  ([_,a,b])=>[Number(b)*1e-11,Number(a)*1e-11])
if (cands.length !== 66) throw Error('Expected the original 66 support lines')

// A = A' by symmetry. The five parameters are z, A, B, w, D.
const chosen = [.30, .486766, .535526, .01068665, 0]

// Maximizing the tangent minorant amounts to a scalar equation for t.
// For fixed s = x + y, minimize the quadratic residual over x - y.

function slope(P,s) {
 let [z,a,b,w,d]=P;
 if(s<-5)return 0;
 let k=b*(1+w*s)**16+d,h=(1+z)/2,e=(1-z)**2/(2*k);
 let t=Math.min(h*s,Math.log((1+Math.max(0,h*s))/e));
 for(let i=0;i<9;i++){let m=e*Math.exp(t)*.99999; t-=(t+m-h*s)/(1+m)}
 return t;
}
function corner(P,s,t,k,y=0,del=1e-11,active=s>=-5){
 let [z,a]=P,c=active?.99999*Math.exp(t):0;
 return c*(1-t+(1+z)*s/2)+y-a*s-k*s*s/4-(c===0?0:c*c*(1-z)**2/(4*k))
}
function C(P,s){
 let [z,a,b,w,d]=P, k=b*(1+w*s)**16+d, t=slope(P,s);
 return corner(P,s,t,k,.99999*1e-11*Math.exp(-.19*s))
}
function locate(P,lo,hi,step=.1) {
 let found=[],x=lo+step,m=C(P,x-step),n=C(P,x);
 for(;x+step<hi;x+=step) {
 let q=C(P,x+step); if(n<m&&n<=q) {
 let a=x-step,b=x+step;
 for(let i=0;i<44;i++){
 let l=a+(b-a)*.4,r=b-(b-a)*.4;if(C(P,l)<C(P,r))b=r;else a=l;
 }
 found.push([(a+b)/2,C(P,(a+b)/2)]);
 }
 m=n;n=q
 }
 return found;
}
function optU(z,cap){
 let p=.49999995,eps=1e-6,L=x=>-Math.log(x),D=p=> (p+(1-p)*z)*Math.log(1+(1-p)*z/p)+(1-p)*(1-z)*Math.log(1-z);
 let F=L(p)+D(p), R=L((cap-.00002)/2)+eps*(3+F);
 let U=1e5,S=0;
 for(let i=45;i<=57;i++){let [a,b]=cands[i];let u=R*(a+b)/(a-F+2*R);if(u<U){U=u;S=i}}
 return {U,S,B:Math.exp(2*U)};
}
// Optional exploratory search using a Nelder–Mead simplex.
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
function F(P){
 if(P[2]<.25||P[3]>.0113||P[3]<.009||P[0]<.2||P[0]>.36)return 1e5;
 let vals=locate(P,-10,14,.3).map(r=>r[1]);vals.push(C(P,-5.0001),C(P,-5),C(P,-215));
 let cap=Math.min(...vals);
 if(!(cap>.5&&cap<1))return 1e5;
 return optU(P[0],cap).U;
}
if (process.argv.includes('--search')) {
  const [proposal,p] = nm(v => F([...v,0]),[.300,.486773,.535536,.0106866],[.002,.002,.003,.00005],400)
  console.log('Heuristic central half-exponent and parameters', proposal,p)
}

// Divide the enclosure interval into patches. Use the four corner
// inequalities to find each successive endpoint.
function grid(P,cap) {
 let start=-204800000, end=204800000, out=[];
 let [z,a,b,w,d]=P;
 function f(s){return b*(1+w*s)**16+d}
 function check(l,r){
   let x=l/1e5,y=r/1e5,m=(x+y)/2;
   let t=Math.round(slope(P,m)*1e5)/1e5;
   let k0=1+w*x<0?d:f(x), k1=Math.max(f(x),f(y));
   for(let s of [x,y])for(let k of [k0,k1]){
    let e=.99999*1e-11*Math.exp(-.19*y);
    let C=corner(P,s,t,k,e,1e-11,m>=-5);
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
// Each interpolated anchor is a convex combination of adjacent lines.
// Solve the two linear projection equations for the weights J and K.
// Search the two-dimensional anchor grid at successively finer scales.
const z=.30, cap=.83718, T=.9999999, xmid=T/2, eps=1e-6, L=x=>-Math.log(x);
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
function opt(U,lo,hi=lo,init=53) {
 let best=[10000,init,init]
 for(let d of [1,.2,.04,.008,.0016,.00032,.000064,.0000128,.00000256,.000000512]){
 let [v,u,w]=best;
 for(let y=-6;y<=6;y++)for(let x=-6;x<=6;x++){
 let i=u+x*d,j=w+y*d;
 if(i<10||j<10||i>=65||j>=65)continue;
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
// Integer fixed-point tests for price witnesses and the final logarithm.
function generate(u=.567928, U=.56792808,base=311384){
 const n=BigInt(1e11), hh=n*16n**11n;
 function chk(c,msg){if(!c)throw Error(msg)}
 function expQ(t){for(let i=0;i<11;i++)t=t**16n/hh**15n;return t}
 function plus(a,b,t) {chk(a*hh<expQ(hh+t)*b,'plus failure '+[a,b,t])}
 function minus(a,b,t){chk(a*hh<expQ(hh-t)*b,'minus failure '+[a,b,t])}
 function rnd(x){return BigInt(Math.round(x*1e11))}
 function up(x){return rnd(x)+100n}
 let z=rnd(.3),ld=rnd(-Math.log(.7))-20n,ex=100000n,cap=rnd(.83718),T=99999990000n;
 minus(n-z,n,ld)
 let grid=gridWitness;
 let cand=cands, segs=degreeWitness, Uv=rnd(U);
 let txt='def grid30 : List (ℤ × ℤ) :=\n  ['+grid.map(([a,b],i)=>(i>0&&i%5===0?'\n   ':'')+'('+a+', '+b+')').join(', ')+']\n\n';
 txt+='def improvedOffer : Offer := ⟨'+[z,z,n,cap,ld,ld].join(', ')+'⟩\n\n';
 function anchor(i){
  let l=Math.floor(i),h=l+1,t=rnd(h-i);
  let [a,b]=cand[l].map((x,y)=>(rnd(x)*t+rnd(cand[h][y])*(n-t)+n-1n)/n)
  return [a,b,'⟨'+[2*l+1,2*h+1,t,b].join(', ')+'⟩'];
 }
 function logs(p){
   let i=up(-Math.log(Number(p)/1e11)),b=up(Math.log(1+.3*Number(n-p)/Number(p)));
   plus(n,p,i);plus(p*n+(n-p)*z,p*n,b);return [i,b]
 }
 function price(j,k,a,q,x,y){
   let dd=(j*a*n*n+(k+ex)*(n-q)*(n-z)*ld-(j+ex)*x[0]*n*n-(k+ex)*(q*n+(n-q)*z)*y[1])/n**3n-3n*ex-2n;
   let r=up(Math.exp(-Number(dd)/1e11));
   chk(dd>0n,'dd');plus(n,r,dd);return [r,dd];
 }
 function endpoint(p,j,k,a,b) {
   let q=T-p,x=logs(p),y=logs(q),r=price(j,k,a,q,x,y),l=price(k,j,b,p,y,x);
   chk(r[0]+l[0]<=cap,'prices '+(r[0]+l[0]-cap));return '⟨'+[x,y,r,l].map(h=>'⟨'+h.join(', ')+'⟩').join(', ')+'⟩'
 }
 function segment([lev,rev,i,k,[J,K]]){
   let [a,c,A]=anchor(i),[b,d,B]=anchor(k),j=rnd(J),h=rnd(K),l=BigInt(lev),r=BigInt(rev);
   chk(j*a+h*d<=(n+j+h)*Uv&&h*b+j*c<=(n+j+h)*Uv,'cost');
   chk(h+ex<=563000000000n&&j+ex<=563000000000n,'range');
   return '⟨'+[r,'improvedOffer',j,h,a,b].join(', ')+',\n      '+[A,B,Uv,Uv,0,n].join(', ')+',\n      '+endpoint(l,j,h,a,b)+',\n      '+endpoint(r,j,h,a,b)+'⟩'
 }
 let first=BigInt(segs[0][0]),last=BigInt(segs.at(-1)[1]);
 plus(n,n-first-1000n,Uv);plus(n,n-(T-last)-1000n,Uv);minus(100000n,BigInt(base),2n*Uv);
 txt+='def lastSweep : SweepProof :=\n  ⟨'+first+', '+last+',\n   ['+segs.map(segment).join(',\n    ')+']⟩\n\n';
 return txt;
}
const gridWitness = grid(chosen,.8372)
const degreeWitness = segs(.567928)
const actual=generate()
const expected=src.slice(src.indexOf('def grid30'),src.indexOf('private theorem improved_valid'))
const clean=s=>s.replace(/\s+/gu,'')
if(clean(actual)!==clean(expected))throw Error('Stored witness differs. Recheck with the Lean kernel.')
console.log('Matched', gridWitness.length,'enclosure intervals and',degreeWitness.length,'degree segments')
console.log('Numerical base',Math.exp(2*.56792808),'strictly below',311384/100000)
