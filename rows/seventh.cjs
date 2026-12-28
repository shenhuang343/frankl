"use strict";
// Seven free suffix positions on fifteen columns, with at least seven edges.
const {check,grid}=require("./check.cjs");
const {verifyTable}=require("./weighted.cjs");
const {controls,evaluate}=require("./lift.cjs");
const M=683,first=653;

function build(i,part,rate){
    const {E,H}=evaluate(i,part,rate,[M,first,15,15]);
    const {mode,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,Y,J}=E;
    // Drop the nonnegative extra charge regardless of the selected prefix.
    const row=[i,H,-1,mode,M,15,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,0];
    check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
    check([0,930,1500,1650,1700].includes(H));
    return {row,Y,J,before:E.before};
}
function main(args){
    check(args.length===1&&["--stream","--ledger","--test"].includes(args[0]));
    const items=controls();
    check(items.length===1815&&first%2===1&&M%2===1&&M<=750&&first>=653);
    grid();
    check(verifyTable()===30689);
    for(let item of items){
        if(args[0]==="--test"&&![199,368,548,692,769,790,891,981,1206,1590,1746].includes(item[0]))continue;
        const {row,Y,J,before}=build(...item);
        if(args[0]==="--ledger"){
            process.stdout.write(JSON.stringify([row,item[1].box,item[1].c,before,Y[0]])+"\n");
        }else if(args[0]==="--stream"){
            process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
        }
    }
    if(args[0]==="--stream")process.stdout.write("complete\n");
    if(args[0]==="--test")console.log("Seven edges, coverage, scalar tables and sample rows passed");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={build};
