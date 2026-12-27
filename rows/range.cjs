"use strict";
// Reprove the small-size input from the fourteen-point theorem.
// The later 15-column exclusion is used only after the first three passes.
const data=require("./inputs.json");
const {S,U,check,cover,grid,arithmetic,env,scalar,pieces,down}=require("./check.cjs");
const {assign,policy,suffix,cuts,checkChanges}=require("./advance.cjs");

// min and max columns, first and last odd size, free suffix length
const stages=[
    [15,15,31,559,6],
    [15,15,561,599,6],
    [16,308,33,617,7],
    [16,319,619,639,7]
];
function controls(){
    for(let a of [-399999999999999,-123456789123,-100001,-1,0,1,700001,300000000000001]){
        for(let b of [-999999999999,-1000001,-500000,1,7,123456789101,901234567890]){
            for(let [x,y] of [[a,b],[b,a]]){
                let z=BigInt(down(x,y))*BigInt(S),n=BigInt(x)*BigInt(y);
                check(z<=n&&n<z+BigInt(S));
            }
        }
    }
    function reject(test){
        try{test();}catch{return;}
        throw Error("negative control failed");
    }
    const d=data.leaves[941];
    reject(()=>env(d,599,29,policy,15,15));
    reject(()=>env(d,599,31,policy,15,14));
    reject(()=>env(d,599,31,policy,15,300));
    reject(()=>suffix(env(d,599,31,policy,15,15),100,undefined,7));
    reject(()=>suffix(env(d,599,31,policy,15,15),100,undefined,5.5));
}
function pass(stage,write,ids=null,record=null,plan=stages){
    let [n,b,first,M,k]=plan[stage];
    let count=0,active=0,least=Infinity,refined=[];
    for(let i of ids||data.leaves.keys())for(let [j,x] of pieces(i,cuts).entries()){
        let E=env(assign(i,x),M,first,policy,n,b);
        let G=100,v=suffix(E,G,undefined,k);
        if(!v.every(x=>x>0)){
            G=200;v=suffix(E,G,undefined,k);refined.push(i);
        }
        count++;
        if(v.length){active++;check(v.length===k+1);}
        let gap=v.length?Math.min(...v):-E.goal;
        check(gap>0,"stage "+stage+", box "+i+", part "+j);
        if(record)record([i,j,G,E.goal,gap]);
        least=Math.min(least,gap);
    }
    if(!ids)check(count===1801);
    write("Stage "+stage+"   "+n+" to "+b+" columns   "+first+" to "+M+" odd rows   free "+k);
    write("Boxes "+count+", direct "+(count-active)+", suffix "+active+
          ", low-count cases "+((k+1)*active));
    write("Refined boxes "+refined.length+(refined.length?"   "+refined.join(" "):""));
    write("Least certified excess scaled by "+M+"   "+least+" / "+S);
}
function main(args,write){
    let test=args.length===1&&args[0]==="--test";
    let single=args.length===1&&/^[0-3]$/.test(args[0]);
    check(test||single||!args.length,"use no arguments, --test or one stage index");
    cover(data);grid();arithmetic();controls();
    write("Cover, arithmetic and negative controls passed");
    if(!args.length)checkChanges(write);
    let ids=test?[368,692,941,1135,1138,1206,1301,1596,1615,1631,1744]:null;
    for(let i of single?[Number(args[0])]:stages.keys())pass(i,write,ids);
    if(args.length){write("Partial check only");return;}
    let n=scalar();check(n===233302);
    write("Scalar subintervals  "+n);
    write("All four size and column ranges passed");
}
module.exports={stages,pass,controls,main};
if(require.main===module)main(process.argv.slice(2).filter(x=>x!=="--split"&&x!=="--exact"),console.log);
