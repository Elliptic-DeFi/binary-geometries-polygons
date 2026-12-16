'use strict'
// Independent sparse-polynomial calculations in Z[L,t]. The stride is
// larger than the checked degrees. The second chart runs in reverse.
const assert=require('node:assert/strict'), B=1024
function put(p,k,c) {const d=(p.get(k)||0n)+c; if(d)p.set(k,d);else p.delete(k)}
function mono(k){return new Map([[k,1n]])}
const one=mono(0),L=mono(B),t=mono(1)
function add(p,q,e=1n){const r=new Map(p);for(const [k,v] of q)put(r,k,e*v);return r}
function mul(...xs){return xs.reduce((p,q)=>{
 const r=new Map()
 for(const [i,x] of p)for(const [j,y] of q){
   assert(i%B+j%B<B && i+j<1e8);put(r,i+j,x*y)
 }
 return r
},one)}
const sub=(p,q)=>add(p,q,-1n)
function verify(n,err=''){
 const a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
    const d=Math.abs(j-i)
    return d<2||d==n-1?0:Math.min(i,j)<2?1:d-1
 }))
 if(err==='power')a[2][n-1]++
 const P=k=>add(mono(B*k),t)
 const u=[[mul(t,sub(one,L)),P(n-3)],[sub(one,L),P(0)],[mul(L,P(0)),P(1)]]
 for(let k=1;k<=n-4;k++)u.push([mul(P(k),P(k)),mul(P(k-1),P(k+1))])
 u.push([P(n-3),P(n-4)])
 if(err==='formula')u[3][0]=add(u[3][0],one)
 for(let i=0;i<n;i++){
   let [x,y]=u[i],h=one,k=one
   assert(x.size && y.size)
   for(let j=0;j<n;j++)for(let p=0;p<a[i][j];p++){
      h=mul(h,u[j][0]); k=mul(k,u[j][1])
   }
   assert.deepEqual(mul(sub(y,x),k),mul(y,h))
 }
 // Free pair u0,u_last recovers L=(1-u0)*u_last, and
 // t=L^(n-3)*u0/(1-L-u0).
 const [x,y]=u[0],[z,w]=u[n-1]
 assert.deepEqual(mul(sub(y,x),z),mul(L,y,w))
 assert.deepEqual(mul(t,sub(mul(sub(one,L),y),x)),mul(mono(B*(n-3)),x))
 // Derive linear triangular steps solely from exponent vectors.
 for(let i=n-1;i>=4;i--){
   const b=a[i-1].map((v,j)=>v+a[0][j]-a[i][j])
   assert.equal(b[i-1],1)
   for(let j=1;j<i-1;j++)assert.equal(b[j],0)
   assert(b.every(v=>v>=0))
 }
 assert.equal(a[0][2],1);assert.equal(a[0][1],0);assert.equal(a[1][1],0)
 // For each boundary ideal, setting u_i=0 forces incompatible
 // coordinates to 1. Check the remaining two equations symbolically.
 let points=new Set(),empty=0
 for(let i=0;i<n;i++){
   const l=(i+n-1)%n, h=(i+1)%n
   const line=Array.from({length:n},(_,j)=>j==i?new Map():j==l?L:j==h?sub(one,L):one)
   for(let j=0;j<n;j++){
     if(![i,l,h].includes(j)){assert(a[j][i]>0);if(j>i)empty++}
     if(j==l||j==h){
       assert.equal(a[j][i]+a[j][j],0)
       assert.equal(a[j][j==l?h:l],1)
       points.add([i,j].sort().join(','))
     }
     let m=one
     for(let k=0;k<n;k++)for(let d=0;d<a[j][k];d++)m=mul(m,line[k])
     assert.deepEqual(add(line[j],m),one)
   }
   // Leading coefficient polynomials in c for L=c,t=r or 1/r
   // and L=r,t=c*r^(i-2). Check the whole generic line identically.
   function initial(p){
     let val=Infinity, lead=new Map()
     for(const [k,v] of p){
       const d=Math.floor(k/B),e=k%B
       const ord=i==0?e:i==1?-e:d+(i-2)*e
       if(ord<val){val=ord;lead=new Map()}
       if(ord===val)put(lead,(i<2?d:e)*B,v)
     }
     assert(lead.size)
     return [val,lead]
   }
   for(let j=0;j<n;j++){
     const [r,p]=initial(u[j][0]),[s,q]=initial(u[j][1])
     if(i===j){assert(r>s);continue}
     assert.equal(r,s)
     if(j!==l && j!==h){assert.deepEqual(p,q);continue}
     // i=0: u_last=c, u1=1-c. i=1: u0=1-c, u2=c.
     const num=i<2 ? ((i===0)===(j===l)?L:sub(one,L)) : j===l?one:L
     const den=i<2 ? one:add(one,L)
     assert.deepEqual(mul(p,den),mul(q,num))
   }
 }
 assert.equal(points.size,n);assert.equal(empty,n*(n-3)/2)
 console.log('PASS',n,'equations, reverse chart, lines and limits;',points.size,'points;',empty,'empty pairs')
}
// Additional exceptional point at L=1, b=N+1. Use pairs of BigInts.
function exceptional(n){
 const N=BigInt(n-3),b=N+1n
 const v=[[-1n,b-N],[1n,b],[b,b-1n]]
 for(let k=1n;k<N;k++)v.push([(b-k)**2n,(b-k+1n)*(b-k-1n)])
 v.push([b-N,b-N+1n])
 for(let i=0;i<n;i++){
    const [p,q]=v[i]
    assert(p*q!==0n)
    let A=1n,B=1n
    for(let j=0;j<n;j++){
       const d=Math.abs(j-i)
       if(d<2||d===n-1)continue
       const m=BigInt(i<2||j<2?1:d-1)
       A*=v[j][0]**m;B*=v[j][1]**m
    }
    assert.equal((q-p)*B,q*A)
 }
 console.log('PASS exceptional L=1 point for',n, v.map(([p,q])=>p+'/'+q).join(' '))
}
for(let n=5;n<=10;n++)verify(n)
for(let n of [7,9])exceptional(n)
for(let e of ['power','formula'])assert.throws(()=>verify(7,e),assert.AssertionError)
console.log('PASS 2 negative controls')
