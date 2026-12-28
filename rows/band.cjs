"use strict";
// Covers the three dimension ranges. See band.md.
const data=require("./inputs.json"),plan=require("./band.json");
const {S,check,grid,env}=require("./check.cjs");
const {policy}=require("./advance.cjs");
const {verifyTable}=require("./weighted.cjs");
const {verifyCoefficients,table}=require("./eighth.cjs");
const lift=require("./lift.cjs"),tri=require("./triples.cjs");
const first=701,M=729;
const keys=Object.keys(plan.comparisons).map(Number);
const earlier=new Set(table());

function validate(r,c,b){
    check(r[0]<=b[0]&&b[1]<=r[1]&&c[2]===r[2]*100000,"rate extent or coefficient");
    if(r.length===10)check(r[7]<=b[0]-b[5]&&b[1]-b[4]<=r[8],"distance interval");
    else check(r.length===7&&380<=b[0]&&b[1]<=445&&r[3]>=20000);
}
function fresh(box,id,c){
    verifyCoefficients(c);
    check(Number.isInteger(id)&&id>=0);
    if(keys.includes(id)){
        const [fee,r]=plan.comparisons[id];
        check(fee>0&&fee<=5000&&Number.isInteger(fee)&&r.length===10);
        validate(r,c,box);
        // The actual triple parameters are supplied by the policy below.
        return [{box,id,c,m:2},r];
    }
    check(earlier.has(id));
    const part={box,id,c,m:id<600?id+2:2};
    const row=lift.match(part,earlier);
    validate(row,c,box);
    return [part,row];
}
function cut(i,b){
    let x=[b[0],b[1]],w=[b[4],b[5]];
    if(i===1536||i===1594)x.splice(1,0,b[0]+2);
    if(i===1625||i===1735){
        x.splice(1,0,440,443);
        w.splice(1,0,211);
    }
    const pieces=[];
    for(let j=1;j<x.length;j++)for(let k=1;k<w.length;k++){
        const a=x[j-1],l=Math.max(w[k-1],Math.floor(a*a/1000));
        check(a<x[j]&&l<w[k]);
        pieces.push([a,x[j],b[2],b[3],l,w[k]]);
    }
    return pieces;
}
function build(n,base){
    check([15,16,17].includes(n));
    const use=plan.use[n]||{},rows=plan.rows[n];
    const ids=new Set([...Object.keys(use),...Object.keys(rows)]);
    const out=[];
    for(const item of base){
        const [i,{box,c}]=item;
        if(!Object.hasOwn(use,i)&&!Object.hasOwn(rows,i)){
            out.push(item);
            continue;
        }
        check(ids.delete(String(i)),"base must be a single piece");
        if(Object.hasOwn(use,i)){
            check(!Object.hasOwn(rows,i));
            out.push([i,...fresh(box,use[i],c)]);
            continue;
        }
        const pieces=cut(i,box);
        check(pieces.length===rows[i].length);
        for(const [j,b] of pieces.entries()){
            const [a,id,v]=rows[i][j];
            check(a.length===6&&b.every((x,k)=>x===a[k]),"altered subdivision");
            out.push([i,...fresh(b,id,v)]);
        }
    }
    check(!ids.size&&out.length===1827);
    return out;
}

function compute(n,item){
    const [i,{box,m,id,c},r]=item;
    const last=n===17?Math.floor(M/2):n;
    let E,H,charge;
    if(keys.includes(id)){
        E=env([box,[m,c]],M,first,{...policy,rate:()=>r},n,last);
        lift.elevate(E,c);
        H=1650;
        charge=E.goal>=9*S?plan.comparisons[id][0]:-1;
    }else{
        ({E,H,charge}=lift.evaluate(...item,[M,first,n,last]));
    }
    if(n===15)charge=-1;
    const {goal,p0,p1,h1,w1,t,r:mark,ycurve,mj,mk,Hlower,nFee,Y,J}=E;
    if(n===17&&H===1500&&charge>0)check(r&&p0*100+r[3]>=61000,"two-column omission");
    const row=[i,H,charge,m,M,n,goal,p0,p1,h1,w1,t,mark,ycurve,mj,mk,Hlower,n===17?nFee:0];
    check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
    const rate=m<2?null:(r||policy.rate(E,data.rates[m-2]));
    if(n===15&&goal>=0&&H>=930&&p0>=380&&p1<=445)
        check(m===1||rate&&rate[3]>=20000,"middle prefix entropy");
    return {row,record:[row,box,c,E.before,Y[0],rate],Y,J};
}

function comparisons(){
    tri.setup();
    for(const id of keys){
        const [fee,r]=plan.comparisons[id];
        const rates=data.rates.slice();
        rates[527]=r;
        const v=tri.compare({rates},527,5500000,true,1650,fee);
        console.log([id,1650,fee,v.seen,v.depth].join(" "));
    }
}
function prepare(){
    const base=lift.controls();
    check(Object.keys(plan.rows).join()==="15,16,17"&&Object.keys(plan.use).join()==="16");
    check(keys.join()==="702,703,704,707,708");
    const sets=[15,16,17].map(n=>build(n,base));
    check(keys.every(k=>sets.some(s=>s.some(item=>item[1].id===k))));
    function reject(fn){
        let refused=false;
        try{fn();}catch(e){refused=true;}
        check(refused,"negative test accepted");
    }
    const [b,k,c]=plan.rows[15][1625][0];
    reject(()=>fresh([...b.slice(0,5),218],k,c));
    const x=c.slice();
    x[2]++;
    reject(()=>fresh(b,k,x));
    reject(()=>fresh(b,709,c));
    reject(()=>build(18,base));
    const altered=base.map(item=>item[0]!==1625?item:
        [1625,{...item[1],box:[436,...item[1].box.slice(1)]},item[2]]);
    reject(()=>build(15,altered));
    return sets;
}
function main(args){
    if(args.join()==="--comparisons")return comparisons();
    const [how,s]=args,n=+s;
    const groups=prepare();
    grid();
    check(verifyTable()===30689);
    if(how==="--test"&&args.length===1){
        for(let j=0;j<3;j++)for(const item of groups[j])
            if([9,1120,1166,1291,1444,1536,1612,1625,1705,1735].includes(item[0]))
                compute(15+j,item);
        console.log("Three covers of 1827 boxes, five rejection tests and selected rows passed");
        return;
    }
    check(args.length===2&&["--stream","--ledger"].includes(how)&&[15,16,17].includes(n));
    for(const item of groups[n-15]){
        const {row,record,Y,J}=compute(n,item);
        process.stdout.write(how==="--stream"?row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n":
            JSON.stringify(record)+"\n");
    }
    if(how==="--stream")process.stdout.write("complete\n");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={build,compute,prepare,main};
