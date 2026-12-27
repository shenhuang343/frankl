"use strict";
// Increment above 618. See advance-zh.md for the mathematical reductions.
// Triple constants below are checked with the same directed predicates as triples.cjs.
const data=require("./inputs.json");
const {S,U,check,exact,down,up,el,lu,arithmetic,cover,grid,env,
       cells,fill,scalar,slope,ambiguity,pieces}=require("./check.cjs");
const triples=require("./triples.cjs");
const first=619,M=639,theta=[26,25,24,22,20,19,17];
const cuts={"368":[[1,214,368],[2,183,368],[0,392,368],[0,394,478],584]};
const changes=[[13,255000],[14,315000],[12,165000],[88,280000,223,234],[89,230000,222,234],[163,250000,222,245]];
const byId=new Map(changes.map(a=>[a[0],a]));

function changed(row,edit){
    let [id,amount,x,y]=edit;
    check(row===data.rates[id]&&amount>=0&&Number.isSafeInteger(amount));
    let a=row.slice();
    a[5]-=amount;a[6]-=amount;
    if(x!==undefined){
        check(row.length===10&&Number.isSafeInteger(x)&&Number.isSafeInteger(y));
        a[7]=x;a[8]=y;
    }
    return a;
}
const policy={
    rate(E,row){
        const edit=byId.get(E.mode-2);
        if(!edit)return row;
        const a=changed(row,edit);
        if(a.length>7&&(a[7]>E.p0-E.w1||E.p1-E.w0>a[8]))return row;
        return a;
    },
    // Uniform improvement on the two closed mesh cells incident to d.
    discount(E,d){
        let e=Math.max(0,d-U-Math.ceil(S/3));
        let t=Math.max(0,(E.p0-E.w1)*U-Math.ceil((d+U)/2));
        return Math.max(0,down(e,t));
    }
};
function checkChanges(write){
    triples.setup();
    check(byId.size===changes.length);
    let rows=data.rates.slice(),total=0;
    for(let edit of changes){
        let id=edit[0];
        check(data.references.includes(id));
        rows[id]=changed(data.rates[id],edit);
        let r=triples.compare({rates:rows},id,5000000,true);
        write("Revised comparison "+id+" passed on "+r.seen+" nodes");
        total+=r.seen;
    }
    write("All revised comparisons passed on "+total+" nodes");
}


/* Mixture of an empty history with the diagonal pair. */
const highCache=new Map();
function high(Q,d0,theta,M,step=U/4){
    let name=[Q,d0,theta,M,step].join(",");
    if(!highCache.has(name)){
        let h=Infinity;
        for(let x=theta;x<694*U;x+=step)h=Math.min(h,M*down(x,slope(Q,d0,x+step))+selfBonus(x,d0,M));
        highCache.set(name,h);
    }
    return highCache.get(name);
}

function selfBonus(x,d0,M){
  if(x<=194*U)return 0;
  let z=x-194*U;
  return Math.max(0,down(z,z,S+up(S,S,M*d0)));
}

/* Dual bounds for the last j large conditional entropies. */
const ln2a=693148*(S/1000000);
const basis=[[0,0,0],[230,650,0],[275,1100,198],[285,1600,236],[290,2300,268],
             [235,2550,252],[185,2550,218],[150,2550,192]];
const basisB=[[0,0,0],[210,600,0],[230,900,151],[240,1300,188],[240,1800,220],
              [230,2250,218],[205,2550,206],[170,2550,183]];
const memoTail=new Map(),linesTail=new Map();
function constantTail(j,G,base){
 let [k,l,g]=base[j];
 let key=[j,k,l,g,G].join(",");
 if(linesTail.has(key))return linesTail.get(key);
 let worst=0;
 for(let t=2;t<=2**j;t++){
    let u=Math.min(Math.floor(l/2),Math.floor(Math.sqrt(k*k*t)));
    check(u*u<=t*k*k&&2*u<=l);
    let s=u*U;
    let v=up(G,up(s,s))-s+up(l*U,ln2a)+up(g*U,lu(t*S));
    worst=Math.max(worst,v);
 }
 worst+=2*up(k*U,k*U);
 linesTail.set(key,worst);
 return worst;
}
function tails(C,th,base=null,credit=0){
 check(Number.isInteger(credit)&&credit>=0&&credit<=3000);
 let {M,d0,Q,E}=C,G=E.h1*U;
 if(!base)base=Q<585*U?basisB:basis;
 let key=[M,d0,Q,G,th,base===basis,credit].join(",");
 if(memoTail.has(key))return memoTail.get(key);
 const step=U/4,cut=450*U;
 let charges=[];
 let mid=Infinity;
 for(let x=th*U;x<694*U;x+=step){
    let v=M*down(x,slope(Q,d0,x+step))+down(credit*U,x);
    if(x<cut)mid=Math.min(mid,v);else charges.push([x,v]);
 }
 let low=[],hi=high(Q,d0,th*U,M);
 const sums=new Map();
 function column(a){
   if(!sums.has(a)){
     let v=Infinity;
     for(let [x,h] of charges)v=Math.min(v,h+down(a*U,x));
     sums.set(a,v);
   }
   return sums.get(a);
 }
 for(let j=1;j<=7;j++)low[j]=constantTail(j,G,base);
 let out=[0];
 for(let k=1;k<=7;k++){
   let v=0,gamma=0;
   for(let j=k;j>=1;j--){
      gamma+=base[j][2];
      v+=column(base[j][1]+gamma)-low[j];
   }
   out.push(Math.max(k*hi,Math.min(out[k-1]+mid,v)));
 }
 memoTail.set(key,out);
 return out;
}


// Price five, six and seven complete edges separately, then use a uniform bound from eight on.
const discountCache=new Map();
function adjust(C,r,e,type=0){
    if(e>7)return C.table.discount[r];
    let key=[C.T,r,e,type].join(",");
    if(discountCache.has(key))return discountCache.get(key);
    let val=0;
    for(let j=0;j<r;j++){
        let p=[S];
        for(let i=1;i<=3;i++)p[i]=j<i?0:Math.ceil(p[i-1]*(j-i+1)/(r-i));
        let u=e===5?(type?2*p[1]+p[2]+p[3]:3*p[1]+p[2]):(e-1)*p[1];
        let n=Math.min(2**j*S,S+u);
        let k=Math.floor(n/S),x=n-k*S;
        const f=l=>el(down(-lu(l*S),1,C.T));
        val+=down(f(k),S-x)+down(f(k+1),x);
    }
    val=Math.max(C.table.discount[r],Math.floor(val/r));
    discountCache.set(key,val);
    return val;
}
function separate(C,i,r,edges,alpha,kappa){
    let {E,G,table,step,gap,headIn,headOut,mark,ordinary}=C;
    let disc=adjust(C,r,edges),u=Math.min(S,(i+1)*step);
    let head=mark[i]+Math.max(0,down(alpha,headIn[i]))+Math.max(0,down(adjust(C,r,edges,1),headOut[i]));
    const k=Math.min(kappa,Math.floor(2*E.t/r));
    check(k*r<=2*E.t&&k>=0&&alpha>=0&&edges>=5);
    let [ins,outs]=ordinary[i]||fill(C,i);
    let a=Infinity,b=Infinity,c=Infinity,x=0;
    for(let j=0;j<=G-i;j++){
        let z=Math.max(0,down(alpha,ins[j])+down(disc,outs[j])+Math.floor(gap[j]/r));
        a=Math.min(a,z);
        b=Math.min(b,z+down(Math.floor(k/2),x));
        c=Math.min(c,z-up(k,Math.min(S,x+step)));
        x+=step;
    }
    let v=(edges-1)*a;
    if(edges<=6)v=Math.max(v,2*b+2*c+down(k,S-u)+(edges-5)*a);
    return head+v;
}
function payment(C,i,r,edges,alpha,kappa){
    let ans=Infinity;
    for(let j=edges;j<=8;j++){
        let e=j;
        let a=separate(C,i,r,e,alpha,kappa);
        ans=Math.min(ans,a);
    }
    return ans;
}
function trial(C,i,r,j,theta,target,edges,kappa){
    const {M,mark,step,Q,d0,T,lam}=C;
    if(mark[i]>=target)return target;
    let u=Math.min(S,(i+1)*step);
    let t=Math.min(j*u,Math.ceil(j*S/r)),D=ambiguity(t);
    let past=up(722*U,C.past),z=0,y=theta;
    for(let k=0;k<7;k++){
        let next=slope(Q,Math.max(d0,Q-up(y,S,D)-past),y);
        if(next<=z)break;
        z=next;
        y=Math.min(y,up(target-mark[i],S,M*z));
    }
    let alpha=Math.floor(((T-1)*z-lam)/T);
    let loss=alpha<0?M*down(alpha,y):0;
    let v=payment(C,i,r,edges,Math.max(0,alpha),kappa)+loss;
    return Math.min(target,Math.max(mark[i],v));
}
function lowest(C,r,j,theta,limit,edges=5,start=0,kappa=750*U,precision=2*U){
    let best=limit;
    for(let i=start;i<=C.G;i++){
        if(C.mark[i]>=best)continue;
        let a=trial(C,i,r,j,theta,best,edges,kappa),b=best;
        if(a>=best)continue;
        while(b-a>precision){
            let m=Math.floor((a+b)/2),v=trial(C,i,r,j,theta,m,edges,kappa);
            if(v===m)a=m;
            else {b=m;a=Math.max(a,v);}
        }
        best=a;
    }
    return best;
}
function transfer(C,lambda){
 if(!lambda)return {...C,net:0,thetaWeight:0};
 let mark=C.mark.slice(),base=Infinity;
 for(let i=0;i<=C.G;i++){
   let x=down(lambda*U,i*C.step);
   mark[i]+=Math.max(0,x);
   base=Math.min(base,mark[i]);
 }
 return {...C,mark,net:base,thetaWeight:lambda*U};
}
function lowBound(C,r,th,H,goal,kappa,lambda,pr=2*U){
 let B=transfer(C,lambda); B.past=0;
 let val=H+(C.E.minCols-r)*B.net-B.thetaWeight;
 let g=goal-val;

 for(let j=1;j<=r&&val<goal;j++){
    let limit=Math.min(goal-val,Math.ceil(g/r)+520*U);
    let v=lowest(B,r,j,th[j-1]*U,limit,5,0,kappa,pr);
    val+=v;
    B.past+=th[j-1]*U;
 }
 return val;
}


function requireOrder(th){
    check(th.length===7&&th.every((t,j)=>Number.isInteger(t)&&t>0&&t<450&&(!j||t<=th[j-1])),
          "thresholds must decrease weakly");
}
function suffix(E,G,th=theta,n=7){
    requireOrder(th);
    check(E.M>=E.first&&E.first>=2*E.minCols+1&&E.M<=900);
    check(Number.isInteger(n)&&1<=n&&n<=7&&2*n<=E.minCols-2);
    if(E.goal<0)return [];
    let C=cells(E,G,9),v=[tails(C,th[0])[n]];
    for(let r=1;r<=n;r++){
        let H=r===n?0:tails(C,th[r])[n-r];
        v.push(lowBound(C,r,th,H,E.goal+U/10,750*U,r<4?0:900));
    }
    return v.map(x=>exact(x-E.goal));
}
function assign(i,l){
    let [b,[m,c]]=l;
    // These two leaves have the same quadratic coefficient as comparison 89.
    if(i===1135||i===1138){
        check(m===537);
        m=91;
    }
    return [b,[m,c]];
}
function ledger(i,l){
    let E=env(assign(i,l),M,first,policy);
    for(let G of [100,200]){
        let v=suffix(E,G);
        if(v.every(a=>a>0))return {E,v,G};
    }
    throw Error("Insufficient bound in box "+i+" ["+l[0]+"]");
}
function controls(){
    function reject(f){
        try{f();}catch(e){return;}
        throw Error("negative control passed");
    }
    reject(()=>requireOrder([26,25,24,22,20,19,20]));
    reject(()=>changed(data.rates[89],[88,280000,223,234]));
    let row=data.rates[89],x=changed(row,byId.get(89));
    check(policy.rate({mode:91,p0:404,p1:405,w0:174,w1:175},row)[5]===x[5]);
    check(policy.rate({mode:91,p0:404,p1:405,w0:174,w1:183},row)===row);
    let e=env(data.leaves[941],M,first,policy);
    check(suffix({...e,goal:50*S},100).some(v=>v<0));
    let C=cells(e,100,9);
    for(let r=1;r<=7;r++)for(let n=5;n<=8;n++){
        let a=adjust(C,r,n),b=adjust(C,r,n,1);
        check(C.table.discount[r]<=a&&a<=b&&b<=S);
        if(r===1)check(a===S&&b===S);
    }
}
function main(args,write){
    check(!args.length||args.length===1&&["--test","--comparisons"].includes(args[0])||
          args.length===2,"use no arguments, --test, --comparisons or START STOP");
    if(args[0]==="--comparisons")return checkChanges(write);
    cover(data);
    arithmetic();grid();controls();
    write("Coverage, arithmetic and negative controls passed");
    let ids;
    if(args.length===1)ids=[368,692,941,1135,1138,1206,1301,1596,1615,1631,1744];
    else{
        let [l,h]=args.length?args.map(Number):[0,data.leaves.length];
        check(Number.isInteger(l)&&Number.isInteger(h)&&0<=l&&l<h&&h<=data.leaves.length);
        ids=Array.from({length:h-l},(_,j)=>j+l);
    }
    if(!args.length)checkChanges(write);
    let count=0,active=0,weak=Infinity,refined=[];
    for(let i of ids)for(let leaf of pieces(i,cuts)){
        let {E,v,G}=ledger(i,leaf);count++;
        if(v.length)active++;
        if(G>100)refined.push(i);
        weak=Math.min(weak,v.length?Math.min(...v):-E.goal);
    }
    write("Boxes "+count+", direct "+(count-active)+", suffix "+active+
          ", low-count cases "+(8*active));
    write("Finer mesh on "+refined.join(" "));
    write("Least certified excess in units scaled by "+M+"  "+weak+" / "+S);
    check(weak>0);
    if(args.length){write("Partial check only");return;}
    check(count===1801);
    let n=scalar();
    check(n===233302);
    write("Scalar subintervals  "+n);
    write("Verified incremental certificate for odd sizes "+first+" through "+M);
}
module.exports={main,ledger,suffix,policy,adjust,tails,checkChanges,assign,cuts,transfer,separate,requireOrder};
if(require.main===module)main(process.argv.slice(2).filter(a=>a!=="--exact"&&a!=="--split"),console.log);
