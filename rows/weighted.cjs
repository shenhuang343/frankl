"use strict";
// Additional bounds beyond 640. See weighted.md and weighted-zh.md.
const data=require("./inputs.json");
const {S,U,check,exact,down,up,el,ll,lu,binaryL,arithmetic,cover,grid,env,
       cells,fill,slope,ambiguity,pieces}=require("./check.cjs");
const {policy,assign,cuts,transfer,separate,requireOrder,tails}=require("./advance.cjs");
const triples=require("./triples.cjs");
const first=641,M=651,level=830,theta=[37,37,37,36,35,32,26];
const alternate=[-484026969,1213212108,594000000,1180946406,682744434,149036317,709685802,707327951];
const revised=[12,13,57,89,131,156,160,161,530,535,536,540,542,544,545];
const raised=new Map();
for(let id of revised){
    let row=data.rates[id];
    // Only 12, 13 and 89 have an earlier amendment in this list.
    let a=[12,13,89].includes(id)?policy.rate({mode:id+2,p0:402,p1:402,w0:174,w1:174},row):row;
    check(data.references.includes(id)&&(!raised.has(id)));
    raised.set(id,a);
}
function reserveFor(E){
    let id=E.mode-2,row=data.rates[id];
    if(!row||E.p0<380||E.p1>445||row[3]<20000)return 0;
    if(raised.has(id)&&policy.rate(E,row).join(",")===raised.get(id).join(","))
        return id<15?1500:1700;
    return 930;
}
function comparisons(write){
    triples.setup();
    check(level*1000<=1320*M);
    // Endpoints for the pair-entropy lower bound, on d in [.2,p].
    for(let p of [380*U,445*U])for(let d of [200*U,p]){
        let h=0;
        for(let x of [S-p-d,d,d,p-d])if(x)h-=up(x,lu(x));
        check(h>=930*U);
    }
    let rows=data.rates.slice(),seen=0;
    for(let [id,row] of raised){
        rows[id]=row;
        let value=id<15?1500:1700;
        const report=triples.compare({rates:rows},id,3000000,id===89,value);
        write("Comparison "+id+"  reserve "+value+"  nodes "+report.seen);
        seen+=report.seen;
    }
    write("Checked "+raised.size+" comparisons on "+seen+" nodes");
}

// In each row, the weight limit, g, A and D are in thousandths.
const table=[
    [75,1840,[[7,232,50],[12,211,31],[20,193,20],[30,181,14],[50,167,9]]],
    [100,1997,[[7,238,54],[12,216,34],[20,198,22],[30,185,16],[50,171,10]]],
    [125,2156,[[7,243,59],[12,220,38],[20,202,24],[30,189,17],[50,174,11]]],
    [150,2316,[[7,248,64],[12,226,41],[20,207,26],[30,193,19],[50,178,12]]],
    [175,2475,[[7,253,69],[12,230,45],[20,211,29],[30,198,20],[50,182,13]]],
    [200,2635,[[7,258,75],[12,236,48],[20,216,31],[30,202,22],[50,186,14]]],
    [225,2793,[[7,262,81],[12,241,52],[20,221,34],[30,206,24],[50,190,16]]],
    [250,2949,[[7,267,86],[12,245,57],[20,226,37],[30,211,26],[50,194,17]]],
    [275,3104,[[7,271,92],[12,251,61],[20,231,40],[30,216,28],[50,199,18]]],
    [300,3256,[[7,275,98],[12,255,66],[20,236,43],[30,220,31],[50,203,20]]],
    [400,3835,[[7,285,121],[12,272,84],[20,254,57],[30,239,41],[50,220,27]]],
    [500,4360,[[7,282,141],[12,282,103],[20,268,73],[30,256,53],[50,237,35]]]
];
function verifyTable(rows=table){
    let count=0,last=0;
    for(let [u,g,list] of rows){
        check(last<u&&u<=1000&&Number.isInteger(u)&&Number.isInteger(g)&&g>0);
        last=u;
        let r=el(-up(8320*U,u,1000)+down(3270*U,u*u,1000000));
        const cap=up(S+r,lu(S+r))-down(r,ll(r));
        check(down(g*U,r)>=cap,"edge cap");
        for(let [t,A,D] of list){
            check([t,A,D].every(Number.isInteger)&&1<=t&&t<=100&&0<D&&D<A&&A<1000);
            A*=U;D*=U;
            // x <= .001 or 1-x <= 10^(-7)
            check(ll(1000*S)>6*S&&D*(1+6*t)*6>=2*S);
            check(7*ll(10*S)>16*S&&down(S-S/1e7,16*A-up(A-D,g*U))>=2*lu(2*S));
            function visit(x,y){
                let h=Math.min(binaryL(x),binaryL(y));
                let first=up(S+y,lu(S+y))+up(S-y,lu(S-y));
                let loss=up(S-x,first);
                let rhs=down(D,h)+down(A-D,Math.max(0,h-up(g*U,S-x)));
                if(down(x+t*h,rhs)>=loss)return 1;
                let z=Math.floor((x+y)/2);
                check(x<z&&z<y,"coefficient check "+[u,g,t,A,D,x,y]);
                return visit(x,z)+visit(z,y);
            }
            count+=visit(U,S-S/1e7);
        }
    }
    return count;
}
function stronger(alpha,lam,Q,u,D,y,past,T){
    if(u>table[table.length-1][0]*U)return alpha;
    const v=up(y,S,D)+past,R=down(38196*(S/100000),Q)-Math.ceil(lam/(T-1));
    const [,,list]=table.find(a=>a[0]*U>=u);
    for(let [t,A,d] of list){
        let b=v+t*y;
        if(up(A*U,b)<=R)alpha=Math.max(alpha,Math.floor((T-1)*(R-up(d*U,b))/T));
    }
    return alpha;
}


// Projections of the five bases on the three separating coordinates.
const memoFive=new Map();
function five(T){
    if(memoFive.has(T))return memoFive.get(T);
    const code=[0,1,3,5,7],w=[1,1,6,6,14];
    let d=code.map((a,i)=>{
        let v=0;
        for(let x=0;x<8;x++){
            let t=0;
            for(let k=0;k<5;k++)if(((a^code[k])&~x)===0)t+=w[k];
            v+=(x===0||x===7?3:1)*el(Math.floor((ll(w[i]*S)-lu(t*S))/T));
        }
        return Math.floor(v/12);
    });
    let answer=[d[4],Math.min(d[0],d[1]),Math.min(d[2],d[3])];
    memoFive.set(T,answer);
    return answer;
}
function fiveEdges(C,i,r,alpha,k){
    let {G,step,gap,headIn,headOut,mark,ordinary}=C;
    let [dm,dp,df]=five(C.T),u=Math.min(S,(i+1)*step);
    let head=mark[i]+down(alpha,headIn[i])+down(dm,headOut[i]);
    let [ins,outs]=ordinary[i]||fill(C,i);
    let a=Infinity,b=Infinity,c=Infinity,e=Infinity,x=0;
    for(let j=0;j<=G-i;j++){
        let z=down(alpha,ins[j])+Math.floor(gap[j]/r);
        let l=down(dp,outs[j])+z,h=down(df,outs[j])+z;
        a=Math.min(a,l);e=Math.min(e,h);
        b=Math.min(b,l+down(Math.floor(k/2),x));
        c=Math.min(c,h-up(k,Math.min(S,x+step)));
        x+=step;
    }
    return head+Math.max(2*a+2*e,2*b+2*c+down(k,S-u));
}
function payment(C,i,r,alpha,kappa){
    let ans=fiveEdges(C,i,r,alpha,kappa);
    for(let e=6;e<=8;e++)ans=Math.min(ans,separate(C,i,r,e,alpha,kappa));
    return ans;
}


// Positions preceding the free suffix. No lower bound on a zero history is used.
const memoEarly=new Map();
function early(C){
    let {M,Q,G,lam,T,mark,headOut,net}=C;
    let key=[Q,lam,M,T].join(","),pair=memoEarly.get(key);
    if(!pair){
        let direct=Infinity,low=0;
        for(let x=0;x<694*U;x+=U/4){
            let z=slope(Q,0,x+U/4);
            let a=M*down(x,z)+down(level*U,x);
            let b=down(x+U/4,Math.floor(((T-1)*z-lam)*M/T)+level*U);
            if(x<8*U)low=Math.min(low,b);
            else direct=Math.min(direct,a);
        }
        pair=[direct,low];memoEarly.set(key,pair);
    }
    let value=Infinity;
    for(let j=0;j<=G;j++)value=Math.min(value,mark[j]+headOut[j]-net);
    return Math.max(0,Math.min(pair[0],pair[1]+value));
}
function credit(C,r,reserve){
    let {E,M}=C,t=theta[r];
    let basic=r===7?0:tails(C,t)[7-r],f=early(C);
    // The empty list gains three middle positions. A small-support pair gains one.
    if(reserve===1500&&f<up(level*U,570*U))reserve=930;
    if(3*f<up(level*U,reserve*U))return basic;
    let H=lu(M*E.h1*U)+up(1780*U,E.p1*U)+up(3270*U,E.w1*U);
    let v=6*f-up(level*U,H-reserve*U);
    if(r<7)v+=tails(C,t,null,level)[7-r];
    return Math.max(basic,v);
}

function trial(C,i,r,j,theta,target,kappa){
    const {M,mark,step,Q,d0,T,lam}=C;
    if(mark[i]>=target)return target;
    let u=Math.min(S,(i+1)*step);
    let t=Math.min(j*u,Math.ceil(j*C.weightCap/r)),D=ambiguity(t);
    let past=up(722*U,C.past),z=0,y=theta;
    for(let k=0;k<7;k++){
        let next=slope(Q,Math.max(d0,Q-up(y,S,D)-past),y);
        if(next<=z)break;
        z=next;
        y=Math.min(y,up(target-mark[i],S,M*z));
    }
    let alpha=Math.floor(((T-1)*z-lam)/T);
    alpha=stronger(alpha,lam,Q,u,D,y,past,T);
    let loss=alpha<0?M*down(alpha,y):0;
    let v=payment(C,i,r,Math.max(0,alpha),kappa)+loss;
    return Math.min(target,Math.max(mark[i],v));
}
function lowest(C,r,j,theta,limit,kappa,precision){
    let best=limit;
    for(let i=0;i<=C.G;i++){
        if(C.mark[i]>=best)continue;
        let a=trial(C,i,r,j,theta,best,kappa),b=best;
        if(a>=best)continue;
        while(b-a>precision){
            let m=Math.floor((a+b)/2),v=trial(C,i,r,j,theta,m,kappa);
            if(v===m)a=m;
            else {b=m;a=Math.max(a,v);}
        }
        best=a;
    }
    return best;
}

function segment(C,B,r,H,kappa,price,lower,upper,pr){
    const target=C.E.goal+U/10,lambda=B.thetaWeight;
    check(0<=price&&price*U<=lambda&&0<=lower&&lower<upper&&upper<=1000);
    let D=transfer(C,price);
    D.past=0;D.weightCap=upper*U;
    let val=H+(16-r)*B.net-lambda+down(lambda-D.thetaWeight,lower*U);
    let aim=val<target?Math.ceil((target-val)/r)+600*U:0;
    for(let j=1;j<=r&&val<target;j++){
        let top=Math.min(target-val,aim);
        val+=lowest(D,r,j,theta[j-1]*U,top,kappa,pr);
        D.past+=theta[j-1]*U;
    }
    return val;
}
function attempt(C,r,reserve,lambda,kappa,edges,pr){
    let B=transfer(C,lambda),H=credit(B,r,reserve);
    if(r===0){check(lambda===0);return H;}
    let x=0,v=Infinity;
    for(let h of edges){
        let rate=Math.max(0,lambda-(x<530?0:(x-480)*3));
        v=Math.min(v,segment(C,B,r,H,kappa,rate,x,h,pr));
        if(v<=C.E.goal)return v;
        x=h;
    }
    check(x===1000);
    return v;
}
const parts=[530,600,660,720,780,860,1000];
function evaluate(E){
    if(E.goal<0)return {v:[],methods:[]};
    let key=new Map(),res=reserveFor(E);
    let v=[],methods=[];
    for(let r=0;r<=7;r++){
        let ans=-Infinity,num=-1;
        let runs=[
            [100,9,r<4?0:900,800,[1000],2*U],
            [200,9,r<4?0:850,800,[1000],U],
            [400,9,r<4?0:(r===4?500:r===5?800:1250),800,parts,U/4],
            [500,8,r<4?0:(r<=5?800:1200),800,parts,U/4],
            [500,9,r<4?0:1350,800,parts,U/4]
        ];
        for(let [G,T,l,k,z,pr] of runs){
            num++;
            const name=G*100+T;
            if(!key.has(name))key.set(name,cells(E,G,T));
            let w=attempt(key.get(name),r,res,l,k*U,z,pr);
            ans=Math.max(ans,w-E.goal);
            if(ans>0)break;
        }
        methods.push(num);v.push(exact(ans));
    }
    return {v,methods};
}
function ledger(i,leaf){
    let [b,[m,c]]=assign(i,leaf);
    if(i===891){check(m===91);c=alternate;}
    let E=env([b,[m,c]],M,first,policy);
    return {E,...evaluate(E)};
}


function controls(){
    function reject(f){
        let bad=false;
        try{f();}catch(e){bad=true;}
        check(bad,"negative control");
    }
    reject(()=>verifyTable([[200,1500,[[7,240,50]]]]));
    reject(()=>verifyTable([[100,2200,[[12,100,1]]]]));
    requireOrder(theta);
    const e=env(data.leaves[941],M,first,policy);
    let c=cells(e,100,9);
    check(reserveFor(e)===1700);
    check(attempt({...c,E:{...e,goal:80*S}},0,1700,0,800*U,[1000],U)<80*S);
    reject(()=>attempt(c,1,0,0,800*U,[0],U));
    check(reserveFor({...e,mode:0})===0&&reserveFor({...e,p0:370})===0);
}
function main(args,write){
    let selected=args[0]==="--test",comp=args[0]==="--comparisons";
    check(!args.length||args.length===1&&(selected||comp)||args.length===2,
          "use --test, --comparisons, START STOP or no arguments");
    if(comp)return comparisons(write);
    arithmetic();grid();cover(data);controls();
    check(M<=900&&first<=M&&M%2&&first%2&&level*1000<=1320*M);
    write("Coverage, arithmetic and negative controls passed");
    write("Weighted loss subintervals  "+verifyTable());
    let ids;
    if(selected)ids=[368,891,941,1109,1135,1493,1609,1615];
    else{
        let [l,h]=args.length?args.map(Number):[0,data.leaves.length];
        check(Number.isInteger(l)&&Number.isInteger(h)&&0<=l&&l<h&&h<=data.leaves.length);
        ids=Array.from({length:h-l},(_,k)=>k+l);
    }
    if(!args.length)comparisons(write);
    let count=0,active=0,weak=Infinity,used=[0,0,0,0,0],firstHard=[];
    let byReserve=new Map();
    for(let i of ids)for(let leaf of pieces(i,cuts)){
        let {E,v,methods}=ledger(i,leaf);
        count++;
        if(v.length){
            active++;
            check(v.length===8&&methods.length===8&&v.every(x=>x>0),"unproved box "+i+" "+v);
            let t=reserveFor(E);
            byReserve.set(t,(byReserve.get(t)||0)+1);
            if(methods.includes(4))firstHard.push(i);
            for(let j of methods)used[j]++;
        }else check(E.goal<0);
        weak=Math.min(weak,v.length?Math.min(...v):-E.goal);
    }
    write("Boxes "+count+", direct "+(count-active)+", suffix "+active+
          ", low-count cases "+(8*active));
    for(let t of [0,930,1500,1700])write("Reserve "+t+"  boxes "+(byReserve.get(t)||0));
    write("Methods in order  "+used.join(" "));
    write("Final method needed on  "+firstHard.join(" "));
    write("Least certified excess in units scaled by "+M+"  "+weak+" / "+S);
    check(weak>0);
    if(args.length){write("Partial check only");return;}
    check(count===1801);
    write("Verified incremental certificate for odd sizes "+first+" through "+M);
}
module.exports={main,ledger,evaluate,verifyTable,comparisons,early,stronger,five,reserveFor,alternate,table};
if(require.main===module)main(process.argv.slice(2).filter(x=>x!=="--split"&&x!=="--exact"),console.log);
