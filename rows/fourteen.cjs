"use strict";
// Fourteen fixed columns, independent of the historical ground-size inputs.
const data=require("./inputs.json");
const {check,cover,grid,arithmetic,pieces,env,scalar}=require("./check.cjs");
const {assign,cuts,policy,checkChanges}=require("./advance.cjs");
const {pass,controls}=require("./range.cjs");
const {verifyTable,alternate}=require("./weighted.cjs");
const {elevate}=require("./lift.cjs");

const early=[[14,14,171,539,6],[14,14,541,579,6]],M=601,first=581;
const local=[-411240000,1065550000,548000000,513310000,173650000,-209600000,-870660000,450160000];
function cases(){
    const out=[];
    for(let i=0;i<data.leaves.length;i++){
        for(let leaf of pieces(i,cuts)){
            let [box,[m,c]]=assign(i,leaf);
            if(i===891){check(m===91);c=alternate;}
            if([821,824,826].includes(i)){check(m===11);m=93;c=local;}
            check(c.length>=8&&c.length<=55&&c.every(x=>Number.isSafeInteger(x)&&Math.abs(x)<=3e10));
            if(m===93)check(data.references.includes(91)&&data.rates[91][2]*100000===c[2]);
            out.push([i,box,m,c]);
        }
    }
    check(data.leaves.length===1797&&out.length===1801);
    return out;
}
function build(i,box,m,c){
    const E=env([box,[m,c]],M,first,policy,14,14);
    elevate(E,c);
    // No prefix deduction or credit and no variable-dimension correction.
    const {goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,Y,J}=E;
    const row=[i,0,-1,m,M,14,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,0];
    check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
    return {row,Y,J,before:E.before};
}
function tests(list){
    const reject=f=>{
        try{f();}catch(e){return;}
        throw Error("Expected rejection");
    };
    const [i,b,m,c]=list.find(v=>v[0]===824);
    const bad=c.slice();bad[2]++;
    reject(()=>build(i,b,m,bad));
    const w=b.slice();w[5]=190;
    reject(()=>build(i,w,m,c));
    for(let x of list)if([0,368,821,824,826,891,941,1135,1138,1796].includes(x[0]))build(...x);
}
function main(args){
    check(args.length===1&&["--early","--test","--stream","--ledger"].includes(args[0]));
    cover(data);grid();arithmetic();controls();
    check(verifyTable()===30689);
    const items=cases();
    tests(items);
    if(args[0]==="--test"){
        console.log("Fourteen columns, coverage, selected rows and rejection controls passed");
        return;
    }
    if(args[0]==="--early"){
        checkChanges(console.log);
        for(let stage of early.keys())pass(stage,console.log,null,null,early);
        const n=scalar();
        check(n===233302);
        console.log("Scalar subintervals  "+n);
        return;
    }
    for(let item of items){
        const {row,Y,J,before}=build(...item);
        if(args[0]==="--ledger"){
            process.stdout.write(JSON.stringify([row,item[1],item[3],before,Y[0]])+"\n");
        }else process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
    }
    if(args[0]==="--stream")process.stdout.write("complete\n");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={cases,build,early};
