"use strict";
// Row calculations for the additional sizes through 683. See eighth.md.
const data=require("./inputs.json"),plan=require("./eighth.json");
const {S,U,check,down,up,lu,ll,arithmetic,cover,grid,env,pieces}=require("./check.cjs");
const {policy,assign,cuts}=require("./advance.cjs");
const {reserveFor,alternate,verifyTable}=require("./weighted.cjs");
const tri=require("./triples.cjs");

const use=new Set(plan.use);
const parents=data.rates.map((_,i)=>i);
let cursor=164;
for(let i=104;i<164;i++)for(let n=data.rates[i][8]+1;n<=230;n++)parents[cursor++]=i;
check(cursor===527);
const headroom=new Map([[7,1250],[10,2650],[134,1250],[135,2430],[136,2430],[137,2430],
    [146,2430],[152,2150],[532,1800],[547,2430],[550,2430]]);
function rate(id){
    if(id>=600){
        check(Object.hasOwn(plan.rates,id));
        return plan.rates[id];
    }
    if(id===13||id===14)return policy.rate({mode:id+2},data.rates[id]);
    if(id===10){
        let z=data.rates[10].slice();
        z[5]-=50000;z[6]-=50000;
        return z;
    }
    return data.rates[id];
}
function amount(id){
    if(headroom.has(id))return headroom.get(id);
    if(id>=625)return 2650;
    if(id>=615)return 2100;
    return 3000;
}
function casesAt(i,legacy){
    if(!legacy&&Object.hasOwn(plan.split,i)){
        let table=plan.split[i];
        const b=data.leaves[i][0];
        let v=[];
        if(i===1521)v=[b.slice()];
        if(i===1558)v=[[421,425,186,215,125,199],[425,429,186,215,125,199],[421,429,186,215,199,250]];
        if(i===1603)v=[[429,437,186,215,187,206],[429,437,186,215,206,250]];
        if(i===1558)check(String(b)==="421,429,186,215,125,250");
        if(i===1603)check(String(b)==="429,437,186,215,187,250");
        check(v.length===table.length&&v.length>0);
        return table.map(([box,[id,c]],j)=>{
            // W >= p². Each retained interval still covers every feasible point.
            v[j][4]=Math.max(v[j][4],Math.floor(v[j][0]*v[j][0]/1000));
            check(String(v[j])===String(box));
            check(id===13||id===14||id>=600);
            return {box,m:id<15?id+2:2,id,c};
        });
    }
    return pieces(i,cuts).map(leaf=>{
        let [box,[m,c]]=assign(i,leaf);
        if(i===891){check(m===91);c=alternate;}
        let id=null;
        if(!legacy&&use.has(i)){
            if(Object.hasOwn(plan.rows,i))c=plan.rows[i];
            if(m>=2)id=plan.replace[i]??parents[m-2];
        }
        return {box,m,c,id};
    });
}
function verifyCoefficients(c){
    check(c.length>=8&&c.length<=55&&c.every(x=>Number.isSafeInteger(x)&&Math.abs(x)<=3e10));
}
function match(box,m,id,c){
    verifyCoefficients(c);
    if(id===null)return;
    check(Number.isSafeInteger(id)&&m>=2);
    if(id<600)check(parents[m-2]===id);
    const row=rate(id);
    if(id<600&&m-2!==id){
        // The coverage check verifies the loss of quadratic coefficient.
        check(164<=m-2&&m-2<527);
        check(row===data.rates[id]);
    }
    let applied=id<600&&m-2!==id?data.rates[m-2]:row;
    check(applied[0]<=box[0]&&box[1]<=applied[1]&&applied[2]*100000===c[2]);
    if(applied.length===10)check(applied[7]<=box[0]-box[5]&&box[1]-box[4]<=applied[8]);
    if(id<15)check(380<=box[0]&&box[1]<=445&&row[3]>=20000);
    return applied;
}
function table(){
    check(use.size===574&&plan.use.length===use.size);
    for(let i of use)check(Number.isInteger(i)&&0<=i&&i<1797);
    for(let d of [plan.rows,plan.replace,plan.split])for(let i in d)check(use.has(+i));
    let ids=new Set();
    for(let i of use)for(let {box,m,c,id} of casesAt(i,false)){
        match(box,m,id,c);
        if(id!==null)ids.add(id);
    }
    const rows=[...ids].sort((a,b)=>a-b);
    for(let k of Object.keys(plan.rates))check(ids.has(+k));
    return rows;
}
function comparisons(selected){
    tri.setup();
    let rows=table(),total=0,asked=new Set(selected);
    if(asked.size){
        check(asked.size===selected.length&&selected.every(n=>rows.includes(n)));
        rows=rows.filter(id=>asked.has(id));
    }
    for(let id of rows){
        const rates=data.rates.slice();
        // Slot 527 routes additional rows to the signed Gram test.
        const slot=id>=600?527:id;
        rates[slot]=rate(id);
        const H=id<15?1500:1650,z=amount(id);
        let r=tri.compare({rates},slot,5500000,true,H,z);
        console.log([id,H,z,r.seen,r.depth].join(" "));
        total+=r.seen;
    }
    console.log((asked.size?"Subset":"Full set")+" of "+rows.length+" comparisons on "+total+" nodes");
}
function constants(){
    // Require both tables in the second implementation to match the certified data.
    const text=require("node:fs").readFileSync(require.resolve("./suffix.cpp"),"utf8");
    const entries=(s)=>s.split("};",1)[0].match(/[0-9]+/g).map(Number);
    const a=require("./check.cjs").lines.map(([c,k])=>[c/(S/1000000),k/U]);
    const b=require("./weighted.cjs").table;
    check(String(entries(text.split("constexpr I lines[][2]={")[1]))===String(a));
    check(String(entries(text.split("constexpr int caps[][17]={")[1]))===String(b));
}
function checks(){
    arithmetic();cover(data);constants();
    // Entropy bounds at extreme diameter. See Section 3.
    const H=x=>-down(x,ll(x))-down(S-x,ll(S-x));
    const h=x=>-up(x,lu(x))-up(S-x,lu(S-x));
    check(H(70*U)+lu(2*S)<948*U&&h(550*U)>688*U&&ll(2*S)>693*U);
    check(2*465*(1000-465)>=490000&&2*524*524<=550000);
    check(up(161803398875,524*U)<848*U);
    check(688*U+down(490*U,693*U)-up(848*U,948*U)>down(10*S,down(35*U,250*U)));
    function reject(f){
        let ok=false;
        try{f();}catch(e){ok=true;}
        check(ok,"expected rejection");
    }
    reject(()=>verifyCoefficients([1,2,3]));
    reject(()=>match([398,399,223,224,175,176],133,626,[1,2,3,4,5,6,7,8]));
    reject(()=>match([398,399,223,224,150,176],133,626,[1,2,545200000,4,5,6,7,8]));
    reject(()=>rate(999));
}

function evaluate(i,item,legacy){
    let {box,m,c,id}=item;
    const M=legacy?651:683,first=legacy?641:653;
    const row=match(box,m,id,c);
    const rule=id===null?policy:{...policy,rate:()=>row};
    let E=env([box,[m,c]],M,first,rule);
    let H=reserveFor(E),charge=-1;
    if(!legacy&&use.has(i)){
        if(id!==null){
            H=id<15?1500:1650;
            if(E.goal>=9*S)charge=amount(id);
        }else if(m===1){
            check(E.p0>=380&&E.p1<=445);
            H=930;charge=0;
        }else{
            check(m===0&&E.p0>=476&&E.p1<=500&&E.B<=10*S&&E.p0>=E.w1);
            E.goal-=M*down(E.B,(E.p1-465)*(E.p0-E.w1)*(S/1000000));
            check(E.goal<0);
        }
    }
    return {E,H,charge};
}
function stream(legacy){
    grid();table();
    check(verifyTable()===30689);
    let count=0;
    for(let i=0;i<1797;i++)for(let part of casesAt(i,legacy)){
        let {E,H,charge}=evaluate(i,part,legacy);
        let {mode,M,minCols,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Y,J}=E;
        const row=[i,H,charge,mode,M,minCols,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk];
        check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
        process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
        count++;
    }
    check(count===(legacy?1801:1804));
    process.stdout.write("complete\n");
}
function main(args){
    checks();
    if(args.length===1&&args[0]==="--test"){
        const ids=table();
        grid();
        check(verifyTable()===30689);
        for(let i of [368,727,891,1044,1206,1234,1521,1558,1603,1746,1752])
            for(let part of casesAt(i,false))evaluate(i,part,false);
        console.log("Coverage, controls and selected row estimates passed");
        console.log(ids.length+" additional comparisons required");
        return;
    }
    if(args[0]==="--comparisons")return comparisons(args.slice(1).map(Number));
    check(args.length===1&&["--stream","--legacy"].includes(args[0]),
          "use --test, --comparisons [indices], --stream or --legacy");
    stream(args[0]==="--legacy");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={table,rate,amount,evaluate,casesAt,checks,parents,verifyCoefficients};
