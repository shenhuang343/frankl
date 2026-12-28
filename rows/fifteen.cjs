"use strict";
// Fixed fifteen-column test before using any upper bound on that ground.
const data=require("./inputs.json");
const {check,grid}=require("./check.cjs");
const {verifyTable}=require("./weighted.cjs");
const {table,parents}=require("./eighth.cjs");
const {controls,match,evaluate,comparison}=require("./lift.cjs");
const tri=require("./triples.cjs");
const extra={7:1900,20:1400,95:1700,96:1600,105:1300,121:1400,122:1400,151:1300};
const revised=new Set([199,215,248,253,263,284,290,293,312,401,413,798]);
const M=651,first=601;
function comparisons(){
    tri.setup();
    let sum=0;
    for(const key of Object.keys(extra)){
        const id=Number(key),H=id<15?1500:1650,z=extra[id];
        check(comparison(id)[1]===data.rates[id]);
        const t=tri.compare(data,id,5500000,true,H,z);
        sum+=t.seen;
        console.log([id,H,z,t.seen,t.depth].join(" "));
    }
    console.log(Object.keys(extra).length+" comparisons on "+sum+" nodes");
}
function cases(){
    const ids=new Set([...table(),...Object.keys(extra).map(Number)]);
    const seen=new Set();
    let count=0,list=[];
    for(let [i,part,r] of controls()){
        let amount=part.id===null?-1:comparison(part.id)[0];
        if(revised.has(i)){
            const id=parents[part.m-2];
            check(part.id===null||part.id===id);
            part={...part,id};
            r=match(part,ids);
            amount=extra[id]??comparison(id)[0];
            seen.add(id);count++;
        }
        check(Number.isSafeInteger(amount)&&amount>=-1&&amount<=5000);
        list.push([i,part,r,amount]);
    }
    check(count===12&&list.length===1815&&Object.keys(extra).every(id=>seen.has(Number(id))));
    return list;
}
function build(i,part,r,amount){
    const {E,H}=evaluate(i,part,r,[M,first,15,15]);
    const {mode,goal,p0,p1,h1,w1,t,r:mark,ycurve,mj,mk,Hlower,Y,J}=E;
    const debit=mode<2?0:amount;
    const row=[i,H,debit,mode,M,15,goal,p0,p1,h1,w1,t,mark,ycurve,mj,mk,Hlower,0];
    check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
    return {row,Y,J,before:E.before};
}
function main(args){
    check(args.length===1&&["--test","--comparisons","--stream","--ledger"].includes(args[0]));
    const items=cases();
    if(args[0]==="--comparisons")return comparisons();
    grid();
    check(verifyTable()===30689);
    for(let item of items){
        if(args[0]==="--test"&&!revised.has(item[0]))continue;
        const {row,Y,J,before}=build(...item);
        if(args[0]==="--ledger"){
            process.stdout.write(JSON.stringify([row,item[1].box,item[1].c,before,Y[0]])+"\n");
        }else if(args[0]==="--stream")process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
    }
    if(args[0]==="--stream")process.stdout.write("complete\n");
    if(args[0]==="--test")console.log("Fifteen columns, coverage, tables and revised boxes passed");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={cases,build};
