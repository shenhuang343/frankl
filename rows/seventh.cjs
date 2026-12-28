"use strict";
// Seven free suffix positions on fifteen columns, with at least seven or at least ten edges.
const {check,grid}=require("./check.cjs");
const {verifyTable}=require("./weighted.cjs");
const {controls,evaluate}=require("./lift.cjs");
const {verifyCoefficients}=require("./eighth.cjs");
const early=process.argv.includes("--from-653");
const ten=early||process.argv.includes("--ten-edges");
const [M,first]=ten?[699,early?653:685]:[683,653];

function build(i,part,rate){
    const {E,H}=evaluate(i,part,rate,[M,first,15,15]);
    const {mode,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,Y,J}=E;
    // Drop the nonnegative extra charge regardless of the selected prefix.
    const row=[i,H,-1,mode,M,15,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,0];
    check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
    check([0,930,1500,1650,1700].includes(H));
    return {row,Y,J,before:E.before};
}
// The signed comparisons stay fixed. On this one box the
// high-entropy branch requires a separate row price on each side of .214.
function splitTen(items){
    const out=[];
    for(let entry of items){
        const [i,part,rate]=entry;
        if(i!==1625){out.push(entry);continue;}
        check(String(part.box)==="437,444,200,215,187,218"&&part.id===14&&part.m===16);
        const prices=[
            [-523941707,1287853441,600000000,1162471101,651842112,242515507,-1161646377,360006707],
            [-520243960,1282295664,600000000,1092399256,642255526,-778282,-1161646377,345720882]
        ];
        for(let j=0;j<2;++j){
            const box=part.box.slice(),c=prices[j];
            box[3-j]=214;
            verifyCoefficients(c);
            check(c[2]===rate[2]*100000&&rate[0]<=box[0]&&box[1]<=rate[1]);
            out.push([i,{...part,box,c},rate]);
        }
    }
    check(out.length===1816);
    return out;
}
function main(args){
    check(args.length===1&&["--stream","--ledger","--test"].includes(args[0]));
    const items=controls();
    check(items.length===1815&&first%2===1&&M%2===1&&M<=750&&first>=653);
    grid();
    check(verifyTable()===30689);
    for(let item of ten?splitTen(items):items){
        if(args[0]==="--test"&&![199,368,548,692,769,790,891,981,1206,1590,1625,1746].includes(item[0]))continue;
        const {row,Y,J,before}=build(...item);
        if(args[0]==="--ledger"){
            process.stdout.write(JSON.stringify([row,item[1].box,item[1].c,before,Y[0]])+"\n");
        }else if(args[0]==="--stream"){
            process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
        }
    }
    if(args[0]==="--stream")process.stdout.write("complete\n");
    if(args[0]==="--test")console.log((ten?"Ten":"Seven")+" edges, coverage, scalar tables and sample rows passed");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"&&a!=="--ten-edges"&&a!=="--from-653"));
module.exports={build};
