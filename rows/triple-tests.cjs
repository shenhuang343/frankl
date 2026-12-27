"use strict";
// Diagnostics only. The finite proofs in triples.cjs do not use Math.log.
const assert=require("node:assert/strict");
const {setup,parameters,affine,compare}=require("./triples.cjs");
const data=require("./inputs.json");
const S=1e12,U=S/1e3;
let seed=31415;
function random(n){
    seed=(Math.imul(1664525,seed)+1013904223)>>>0;
    return seed%n;
}
function entropy(counts,n){
    assert.equal(counts.reduce((x,y)=>x+y),n);
    let H=0;
    for(let x of counts){
        assert(x>=0);
        if(x>0)H-=x/n*Math.log(x/n);
    }
    return H;
}
function sample(row,P,rep){
    let [l,h,B,,,a,b]=row;
    let p=l+random(h-l+1),d,e,f,L,R;
    do{
        [d,e,f]=Array.from({length:3},()=>random(p+1)).sort((x,y)=>y-x);
        if(rep===0)d=e=f=0;
        if(rep===1){d=e=p;f=0;}
        L=Math.max(0,p-e-f);
        R=Math.min(p-d,1000-d-e-f);
    }while(L>R);
    const y=L+random(R-L+1);
    // Order 000,001,010,011,100,101,110,111. Compute the output by 64 joins.
    let input=[1000-d-e-f-y,e+f-p+y,d+f-p+y,p-f-y,
               d+e-p+y,p-e-y,p-d-y,y],out=Array(8).fill(0);
    for(let i=0;i<8;i++)for(let j=0;j<8;j++)out[i|j]+=input[i]*input[j];
    for(let i of [1,2,4])assert.equal(input.reduce((s,z,j)=>s+((i&j)?z:0),0),p);
    let cost=entropy(out,1e6)-(1+Math.sqrt(5))/2*(1-p/1e3)*entropy(input,1e3)
       +(a*(h-p)+b*(p-l))/(h-l)/1e8;
    if(!P.small)cost*=1000/B;
    let xy=[p,d,e,f,y].map(x=>x*U),mid=xy.slice(),rad=Array(5).fill(0);
    for(let j=0;j<5;j++){
        const s=rep%3===0?0:rep%3===1?U/50:U*12;
        mid[j]=Math.max(0,mid[j]+random(2*s+1)-s);
        if(j===0)mid[j]=Math.min(P.H,Math.max(P.L,mid[j]));
        rad[j]=s;
    }
    const [z,A]=affine(P,mid,rad);
    let lower=z/S;
    for(let j=0;j<5;j++)lower+=A[j]/S*((xy[j]-mid[j])/S);
    assert(lower<=cost+1e-11,JSON.stringify({row,xy,mid,rad,cost,lower}));
}
function mutated(id,set){
    const rates=data.rates.slice();
    const r=rates[id]=rates[id].slice();set(r);return {rates};
}
setup();
let n=0;
for(let id of data.references){
    let p=parameters(data,id);
    for(let i=0;i<96;i++){sample(data.rates[id],p,i);n++;}
}
assert.throws(()=>compare(mutated(14,r=>{r[5]=r[6]=1;}),14),/pair 14/);
assert.throws(()=>parameters(mutated(88,r=>{r[7]=200;}),88));
assert.throws(()=>parameters(mutated(104,r=>{r[3]=20000;}),104));
assert.throws(()=>parameters(mutated(88,r=>{r[8]=500;}),88));
assert.throws(()=>compare(data,14,1),/seen/);
console.log(n+" point diagnostics and five rejection tests passed");
