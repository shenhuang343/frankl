"use strict";
// Small ground sets. No earlier exclusion by size or number of points.
const data=require("./inputs.json");
const {check,cover,grid,arithmetic,scalar}=require("./check.cjs");
const {pass,controls}=require("./range.cjs");
const {checkChanges}=require("./advance.cjs");
const plan=[[12,13,147,327,5],[12,13,147,465,5]];

function reduction(){
    // Includes the parity restriction, the density test and the column bound.
    let count=0;
    for(let n=1;n<=13;n++){
        for(let m=1;m<=2**n;m+=2){
            if(3200000*m>=127947*2**n)continue;
            check(m<=4096);
            if(m<=1+12*n)continue;
            count++;
            check(plan.every(([a,b,l,h,k])=>a<=n&&n<=b&&l<=m&&m<=h&&2*k<=a-2));
        }
    }
    check(count===94);
    return count;
}
function main(write){
    write("Candidate pairs with the two-downset bound  "+reduction());
    cover(data);grid();arithmetic();controls();
    write("Cover, arithmetic and negative controls passed");
    checkChanges(write);
    pass(0,write,null,null,plan);
    pass(1,write,null,null,plan);
    let n=scalar();
    check(n===233302);
    write("Scalar subintervals  "+n);
    write("Small ground-set calculation passed");
}
module.exports={plan,reduction,main};
if(require.main===module){
    check(process.argv.slice(2).every(x=>x==="--split"||x==="--exact"));
    main(console.log);
}
