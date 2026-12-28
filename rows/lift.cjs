"use strict";
// Empty-row mass, dimension and low-entropy feedback. See lift.md.
const data=require("./inputs.json"),plan=require("./lift.json");
const {S,U,exact,check,down,up,eu,lu,ll,grid,env}=require("./check.cjs");
const {policy}=require("./advance.cjs");
const {reserveFor,verifyTable}=require("./weighted.cjs");
const {parents,verifyCoefficients,table,amount,rate,checks,casesAt}=require("./eighth.cjs");
const tri=require("./triples.cjs");
const previous=new Set(require("./eighth.json").use);
const extra=Object.keys(plan.extra).map(Number);
const M=699,first=685,L=1460*U;

function pieces(box,cuts){
    check(cuts.length===3);
    let list=[[]];
    for(let j=0;j<3;++j){
        const a=[box[2*j],...cuts[j],box[2*j+1]];
        check(a.every((x,k)=>Number.isSafeInteger(x)&&(!k||x>a[k-1])));
        list=list.flatMap(b=>a.slice(1).map((x,k)=>b.concat(a[k],x)));
    }
    for(let b of list){
        b[4]=Math.max(b[4],Math.floor(b[0]**2/1000));
        check(b[4]<b[5]);
    }
    return list;
}
function parts(i){
    const base=casesAt(i,false);
    if(!Object.hasOwn(plan.rows,i))return base;
    // The extra subdivisions all start from single cells.
    const [box,[,old]]=data.leaves[i];
    check(base.length===1&&String(base[0].box)===String(box));
    const boxes=Object.hasOwn(plan.cuts,i)?pieces(box,plan.cuts[i]):[box];
    const rows=plan.rows[i];
    check(boxes.length===rows.length);
    return rows.map(([b,m,id,coef],j)=>{
        check(b.length===6&&b.every((x,k)=>x===boxes[j][k]));
        check(id!==null);
        return {box:b,m,id,c:coef===0?old:coef};
    });
}
function comparison(id){
    if(!Object.hasOwn(plan.extra,id))return [amount(id),rate(id)];
    const x=plan.extra[id];
    return Array.isArray(x)?x:[x,rate(id)];
}
function match({box,m,id,c},oldIds){
    verifyCoefficients(c);
    check(Number.isInteger(m)&&0<=m&&m<=data.rates.length+1);
    if(id===null)return null;
    check(Number.isInteger(id)&&m>=2&&(extra.includes(id)||oldIds.has(id)));
    const [discount,original]=comparison(id);
    check(Number.isInteger(discount)&&0<discount&&discount<=5000);
    let r=original;
    if(id<600){
        check(parents[m-2]===id);
        if(m!==id+2){
            check(164<=m-2&&m-2<527&&original===data.rates[id]);
            r=data.rates[m-2];
        }
    }
    check(r[0]<=box[0]&&box[1]<=r[1]&&r[2]*100000===c[2]);
    if(r.length===10)check(r[7]<=box[0]-box[5]&&box[1]-box[4]<=r[8]);
    if(id<15)check(380<=box[0]&&box[1]<=445&&r[3]>=20000);
    return r;
}
function coverage(){
    const oldIds=new Set(table()),used=new Set(),cases=[];
    check(extra.join()==="7,22,103,106,109,143,150,633,634");
    check(Object.keys(plan.rows).length===120);
    for(let i in plan.rows)check(Number.isInteger(+i)&&+i>=0&&+i<1797&&String(+i)===i);
    for(let i in plan.cuts)check(Object.hasOwn(plan.rows,i));
    for(let i=0;i<1797;++i)for(let part of parts(i)){
        const r=match(part,oldIds);
        if(r)used.add(part.id);
        cases.push([i,part,r]);
    }
    check(cases.length===1815&&extra.every(id=>used.has(id)));
    return cases;
}

function elevate(E,coef){
    const {M,first,h0,h1,p0,w0,z,Y,mj,mk,fee}=E;
    // J_empty = J(0) - (L-1)Z. Build a lower bound on Z.
    let Z=z;
    for(let [j,v] of coef.slice(8).entries())if(v){
        const [b,a]=data.terms[j];
        Z=exact(Z+down(2*v*(S/100000000),a,b>0?100:1000));
    }
    const chi=up(161803398875,S-p0*U),loss=up(L,lu(L));
    const change=exact(down(L-S,Z)-up(up(chi,loss),S,h0*U));
    const correction=change>=0?change:down(change,M,first);
    const peak=up(up(L,L),S,first*h0*h0*(S/1000000));
    let empty=0;
    for(let j=1;j<=120;++j){
        const y=j*50*U;
        empty=Math.max(empty,down(S-eu(-y),Y[0])-up(peak,y));
    }
    E.before=exact(E.goal+E.empty);
    E.goal=exact(E.before-empty-correction);
    E.nFee=Math.max(0,exact(mj-mk-M*fee));
    E.Hlower=exact(ll(first*h0*U)+1780*p0*(U/1000)+3270*w0*(U/1000)-up(loss,S,first*h0*U));
}
function evaluate(i,{box,m,c,id},r,interval=[M,first]){
    const [upper,lower,n,b]=interval;
    const rule=r?{...policy,rate:()=>r}:policy;
    const E=env([box,[m,c]],upper,lower,rule,n,b);
    elevate(E,c);
    let H=reserveFor(E),charge=-1;
    if(id!==null){
        H=id<15?1500:1650;
        if(E.goal>=9*S)charge=comparison(id)[0];
    }else if(previous.has(i)){
        if(m===1){
            check(E.p0>=380&&E.p1<=445);
            H=930;charge=0;
        }else{
            check(m===0&&E.p0>=476&&E.p1<=500&&E.B<=10*S&&E.p0>=E.w1);
            const saved=upper*down(E.B,(E.p1-465)*(E.p0-E.w1)*(S/1000000));
            E.goal=exact(E.goal-saved);
            E.before=exact(E.before-saved);
            check(E.goal<0);
        }
    }
    return {E,H,charge};
}
function comparisons(){
    tri.setup();
    let total=0;
    for(let id of extra){
        const rates=data.rates.slice(),slot=id>=600?527:id;
        const [z,row]=comparison(id);
        rates[slot]=row;
        const H=id<15?1500:1650;
        const result=tri.compare({rates},slot,5500000,true,H,z);
        console.log([id,H,z,result.seen,result.depth].join(" "));
        total+=result.seen;
    }
    console.log(extra.length+" comparisons on "+total+" nodes");
}
function controls(){
    checks();
    const cases=coverage();
    function reject(f){
        let failed=false;
        try{f();}catch(e){failed=true;}
        check(failed,"expected rejection");
    }
    reject(()=>pieces([396,398,225,227,175,179],[[397,397],[],[]]));
    const item=parts(910)[0],b=item.box.slice();
    b[4]=100;
    reject(()=>match({...item,box:b},new Set()));
    reject(()=>match({...item,id:990},new Set()));
    const ext=parts(291)[0];
    reject(()=>match({...ext,id:135},new Set([135])));
    return cases;
}
function main(args){
    const cases=controls();
    if(args.length===1&&args[0]==="--comparisons")return comparisons();
    const test=args.length===1&&args[0]==="--test";
    const ledger=args.length===1&&args[0]==="--ledger";
    check(test||ledger||args.length===1&&args[0]==="--stream",
        "use --test, --comparisons, --stream or --ledger");
    grid();
    check(verifyTable()===30689);
    for(let item of cases){
        const i=item[0];
        if(test&&![291,368,790,798,891,910,1140,1206,1234,1590,1746,1752].includes(i))continue;
        const {E,H,charge}=evaluate(...item);
        const {mode,minCols,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,nFee,Y,J}=E;
        const row=[i,H,charge,mode,M,minCols,goal,p0,p1,h1,w1,t,r,ycurve,mj,mk,Hlower,nFee];
        check(row.every(Number.isSafeInteger)&&Y.length===4001&&J.length===4001);
        if(ledger){
            process.stdout.write(JSON.stringify([row,item[1].box,item[1].c,E.before,Y[0]])+"\n");
        }else if(!test)process.stdout.write(row.join(" ")+"\n"+Y.join(" ")+"\n"+J.join(" ")+"\n");
    }
    if(test)console.log(cases.length+" boxes, controls and selected row estimates passed");
    else if(!ledger)process.stdout.write("complete\n");
}
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"));
module.exports={coverage,parts,comparison,controls,elevate,evaluate,match};
