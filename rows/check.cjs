"use strict";
// Finite integer certificate. The analytical inputs are listed in README.md.
const data=require("./inputs.json");
const plan={
  "first": 601,
  "M": 617,
  "cuts": {
    "368": [
      [
        1,
        214,
        368
      ],
      [
        2,
        183,
        368
      ],
      [
        0,
        392,
        368
      ],
      [
        0,
        394,
        478
      ],
      584
    ],
    "1206": [
      [
        0,
        389,
        1206
      ],
      [
        2,
        188,
        309
      ],
      1206
    ]
  },
  "mods": {
    "1137": [
      200,
      8,
      20
    ],
    "1301": [
      200,
      8,
      20
    ],
    "1305": [
      200,
      8,
      20
    ],
    "1631": [
      200,
      8,
      20
    ],
    "1206-0": [
      400,
      7,
      17
    ]
  }
};
const S=100000000000, U=100000000, V=1000000, N=4000;
const PHI=161803398874, LN=69314718055, L=1780*U, K=3270*U;

function check(a,msg="check failed"){if(!a)throw new Error(msg);}
function exact(x){check(Number.isSafeInteger(x));return x;}
// Optional fast path for denominator 10^11. See range.md for the proof.
const splitProducts=typeof process!=="undefined"&&process.argv.includes("--split");
function down(a,b,d=S){
    if(!a||!b)return 0;
    exact(a);exact(b);
    if(splitProducts&&d===S&&Math.abs(a)<4e14&&Math.abs(b)<4e14&&
        Math.min(Math.abs(a),Math.abs(b))<1e12){
        const h=Math.floor(a/1e5),i=Math.floor(b/1e6),u=a-h*1e5,v=b-i*1e6;
        const c=h*v,e=i*u,p=Math.floor(c/1e6),q=Math.floor(e/1e5);
        const end=(c-p*1e6)*1e5+(e-q*1e5)*1e6+u*v;
        return exact(h*i+p+q+Math.floor(end/S));
    }
    let n=BigInt(a)*BigInt(b),m=BigInt(exact(d));
    check(m>0n);
    return exact(Number(n<0n?-((-n+m-1n)/m):n/m));
}
function up(a,b,d=S){return -down(-a,b,d);}
function floorQ(a,d){
    let n=BigInt(a),q=BigInt(d);
    check(q>0n);
    return exact(Number(n/q-(n%q<0n?1n:0n)));
}
function ceilQ(a,d){return -floorQ(-a,d);}
function powerFrac(a,n,d){
    const v=BigInt(a)**BigInt(n),w=BigInt(d)**BigInt(n-1);
    return [floorQ(v,w),ceilQ(v,w)];
}
// Taylor on [0, 1/1024], then multiplication by a certified grid value.
const ES=10n**18n, DEL=S/1024;
const expTables=new Map();
function smallExp(r,upper){
    check(Number.isSafeInteger(r)&&r>=0&&r<=DEL);
    let v=ES;
    for(let i=5;i>=1;i--){
        let d=BigInt(i*S);
        v=ES+(v*BigInt(r)+(upper?d-1n:0n))/d;
    }
    return upper?v+1n:v;
}
function expTable(){
    const a=smallExp(DEL,false),b=smallExp(DEL,true);
    expTables.set(0,[ES,ES]);
    let x=ES,y=ES;
    for(let j=1;j<=7*1024;j++){
        x=x*a/ES;y=(y*b+ES-1n)/ES;
        expTables.set(j,[x,y]);
    }
    x=ES;y=ES;
    for(let j=-1;j>=-26*1024;j--){
        x=x*ES/b;y=(y*ES+a-1n)/a;
        expTables.set(j,[x,y]);
    }
}
function ex(x,direction){
    if(x< -26*S)return direction<0?0:1;
    if(!x)return S;
    if(!expTables.size)expTable();
    check(x<=7*S);
    let j=Math.floor(x/DEL),r=x-j*DEL;
    let b=direction>0,[lo,hi]=expTables.get(j),d=ES*ES/BigInt(S);
    return exact(Number(((b?hi:lo)*smallExp(r,b)+(b?d-1n:0n))/d));
}
const el=x=>ex(x,-1),eu=x=>ex(x,1);
// Lower logarithm after reduction to [1,2) and the atanh series.
function ll(x){
    check(0<x&&x<=2000*S);
    let e=0,y=S;
    while(x<S){x*=2;e--;}
    while(x>=2*y){y*=2;e++;}
    let t=Math.max(0,down(x-y,S,x+y)),q=Math.max(0,down(t,t)),a=0;
    for(let j=33;j>0;j-=2)a=Math.floor(2*S/j)+down(q,a);
    return Math.max(0,down(t,a))+e*(e<0?LN+1:LN);
}
const lu=x=>ll(x)+300;
function hl(x){return x?Math.max(0,-up(x,lu(x))):0;}
function hu(x){return x?-down(x,ll(x)):0;}
function binaryL(x){return hl(x)+hl(S-x);}
function binaryU(x){return hu(x)+hu(S-x);}
function hom(x){return Math.max(0,down(S+x,ll(S+x))+hl(x));}
function arithmetic(){
    const p=BigInt(PHI),s=BigInt(S);
    check(p*(p-s)<s*s&&(p+1n)*(p+1n-s)>s*s);
    let a=0n;
    for(let j=1n;j<41n;j+=2n)a+=2n*s*10000n/(j*3n**j);
    check(a>BigInt(LN)*10000n&&a+25n<BigInt(LN+1)*10000n);
    check(BigInt(el(6500*U))**4n>s**5n);
}

// Coverage does not use the order of the original binary tree.
function cover(d){
    const {leaves,skips,terms,rates,references}=d;
    check(leaves.length===1797&&skips.length===49&&terms.length===47&&rates.length===552);
    const base=[0,500,70,1000,0,500];
    const boxes=leaves.map(x=>x[0]).concat(skips);
    let volume=0;
    for(let i=0;i<boxes.length;i++){
        let b=boxes[i],v=1;
        check(b.length===6&&b.every(Number.isInteger));
        for(let j=0;j<6;j+=2){
            check(base[j]<=b[j]&&b[j]<b[j+1]&&b[j+1]<=base[j+1]);
            v*=b[j+1]-b[j];
        }
        volume+=v;
        for(let j=0;j<i;j++){
            let a=boxes[j];
            check(a[1]<=b[0]||b[1]<=a[0]||a[3]<=b[2]||b[3]<=a[2]
                ||a[5]<=b[4]||b[5]<=a[4],"overlapping interiors");
        }
    }
    check(volume===500*930*500);
    for(let [p,q,h,k,w,y] of skips)check(w>q||1000*y<p*p);
    let parent=rates.map((_,i)=>i),next=164;
    for(let i=104;i<164;i++){
        let r=rates[i];
        for(let t=r[8]+1;t<=230;t++){
            let v=rates[next],q=r.slice();
            q[2]=v[2];q[8]=t;
            check(v[2]>0&&v[2]*(200000+t*r[4])<=r[2]*(200000+r[8]*r[4]));
            check(String(v)===String(q));
            parent[next++]=i;
        }
    }
    check(next===527);
    let ids=new Set();
    for(let [b,[mode,v]] of leaves) {
        check(Number.isInteger(mode)&&0<=mode&&mode<=rates.length+1);
        check(v.length>=8&&v.length<=55&&v.every(x=>Number.isInteger(x)&&Math.abs(x)<=30000000000));
        if(mode<2)continue;
        let r=rates[mode-2];
        check(r[0]<=b[0]&&r[1]>=b[1]&&v[2]===r[2]*100000);
        if(r.length===10)check(r[7]<=b[0]-b[5]&&b[1]-b[4]<=r[8]);
        else check(r.length===7);
        ids.add(parent[mode-2]);
    }
    check(ids.size===104&&String(Array.from(ids).sort((a,b)=>a-b))===String(references));
}

const {terms,rates,leaves}=data;
const cache=new Map(),floats=n=>new Float64Array(n+1),vec=()=>floats(N);
const fl=vec(),fu=vec();
function grid(){
    check(S%(N*N)===0);
    for(let j=0;j<=N;j++){
        let s=(S/N)*j,t=(S/N/N)*j*j;
        fl[j]=el(-up(L,s)-up(K,t));
        fu[j]=eu(-down(L,s)-down(K,t));
    }
    for(let [b,a,c] of terms){
        check(Number.isInteger(b)&&b!==0&&Math.abs(b)<=32&&a>0&&c>=0);
        if(b<0)check(b<-1&&14*a>=b*(b+1)/2*c);
        for(let k of [b,b>0?c:b+1])if(!cache.has(k)){
            let lo=vec(),hi=vec();
            for(let j=0;j<=N;j++){
                let x=(S/N)*j;
                if(k<0)[lo[j],hi[j]]=powerFrac(S-x,-k,S);
                else {lo[j]=el(-x*k);hi[j]=eu(-x*k);}
            }
            cache.set(k,[lo,hi]);
        }
    }
}
const pairCache=new Map();
// The pair attaining maximum half-disagreement.
function pairs(i){
    check(i>=330&&i<=482);
    if(pairCache.has(i))return pairCache.get(i);
    const p=i*U,q=S-p;
    let m=20*U;
    function tangent(x){return x>=m?hu(x):m-x-down(x,x>=0?ll(m):lu(m));}
    let r=[[0,0],[230*U,0]];
    for(let j=230;j<=482;j++){
        let d=j*U,x=(1000-i-j)**2*V/10,y=(1000-i)**2*V/10-x,z=S-x-2*y;
        let H=tangent(q-d)+2*tangent(d)+tangent(p-d);
        check(H>0&&Math.min(x,y,z)>0);
        let v=hl(x)+2*hl(y)+hl(z)-up(up(PHI+1,q),H);
        r.push([d,v-S/20000]);
    }
    pairCache.set(i,r);
    return r;
}
const logs=[];
function logm(m){
    return logs[m]||(logs[m]=ll(m*S));
}
function sizeTerm(lam,E){
    let diff=lam-S,{c0,c2,J,t,r,fee,M,first}=E;
    let {minCols,maxCols}=E;
    let D=exact(2*(minCols*(c2-c0)+J[0]+J[N]+r-2*c0)-t);
    let v=Infinity;
    for(let m=first;m<=M;m+=2){
        let y=logm(m)+(diff<0?300:0);
        v=Math.min(v,down(diff,y)-up(D,1,2*m));
    }
    // The fixed 14-column proof uses the exact dimension. Other runs pay for 15 or more.
    return v-c0-up(t,1,2)-Math.max(minCols-15,0)*fee+
        (maxCols-minCols)*Math.min(0,down(c0-c2,1,M)-fee);
}
// Minimum over size and the endpoints of each multi-affine comparison.
function price(E,policy){
    let {p0,p1,h0,h1,w0,w1,mode,A,B,c,z,u,v,cost}=E;
    let rat=mode>=2?rates[mode-2]:null;
    if(rat){
        if(policy)rat=policy.rate(E,rat);
        check(rat[0]<=p0&&p1<=rat[1]&&rat[2]*U===B);
        if(rat.length>7)check(rat[7]<=p0-w1&&p1-w0<=rat[8]);
    }
    const step=mode===0?p1-p0:1;
    let ans=Infinity;
    for(let i=p0;i<=p1;i+=step){
        let p=i*U,q=S-p,lam=down(PHI,q),pp=i*i*(S/1000000);
        let base=S+sizeTerm(lam,E)+c+down(A,2*p-pp);
        for(let w of [w0*U,w1*U]){
            let tri=0;
            if(mode===0)tri=-Math.max(0,up(B,up(p1*U,p-w)));
            else if(mode===1){
                tri=Infinity;
                for(let [d,g] of pairs(i)){
                    let discount=policy?policy.discount(E,d):0;
                    tri=Math.min(tri,g-up(B,up(d,p-w)-discount));
                }
            }else{
                let [a,b,,C,,l,r]=rat;
                let val=((b-i)*l+(i-a)*r)*(S/100000000);
                tri=-up(B,up(C*(S/100000),p-w))-up(val,1,b-a);
            }
            for(let h of [h0*U,h1*U]){
                let t=base+tri+down(lam,ll(h)+down(L,p)+down(K,w))
                    -up(B,pp+2*up(q,w))-up(h,z+up(u,p)+up(v,w))
                    -up(cost,up(h,h));
                ans=Math.min(ans,t);
            }
        }
    }
    let allowance=up(Math.max(0,-A-B-down(PHI,L)),step*step,4000000);
    return ans-allowance;
}
// Bound J, J minus the mark price, and the residual target for each box.
function env(leaf,M,first=601,policy=null,minCols=16,maxCols=Math.floor(M/2)){
    check(Number.isInteger(minCols)&&Number.isInteger(maxCols)&&minCols>=2&&minCols<=maxCols);
    check(Number.isInteger(M)&&Number.isInteger(first)&&first%2===1&&M%2===1&&
          2*minCols<first&&first<=M&&maxCols<=Math.floor(M/2));
    let [[p0,p1,h0,h1,w0,w1],[mode,coef]]=leaf;
    let [c,A,B,t,z,u,v,r,...beta]=coef.map(a=>exact(a*(S/100000000)));
    check(B>=0&&t>=0&&r>=0&&beta.length<=terms.length&&coef.length>=8);
    const Y=vec(),J=vec();
    let items=[],curv=0,ycurve=0,cost=0,per=0;
    for(let [i,w] of beta.entries())if(w){
        check(w>0);
        let [b,a,k]=terms[i],f=cache.get(b);
        ycurve+=w*b*b;
        if(b>0){
            let g=floorQ(2*w*a,100);
            items.push([w,...f,g,cache.get(k)[0]]);
            cost+=up(up(w,a*a,10000),eu(ceilQ((b-k)**2*S,b)));
            curv+=g*(80+18*k+k*k);
        }else{
            let j=b*(b+1)/2,q=j*k;
            let g0=floorQ(2n*BigInt(w)*BigInt(14*a-q),14000);
            let g1=floorQ(2n*BigInt(w)*BigInt(q),14000);
            items.push([w,...f,g0,f[0]],[0,...f,g1,cache.get(b+1)[0]]);
            if(minCols===14&&maxCols===14)cost+=up(w,196*a*a+13*j*k*k,196000000);
            else cost+=up(w,14*a*a+j*k*k,14000000);
            per+=up(w,j*k*k,196000000);
            curv+=g0*(80-18*b+b*b)+g1*(80-18*(b+1)+(b+1)**2);
        }
    }
    exact(curv);exact(ycurve);
    let emax=0,mj=-Infinity,mk=-Infinity;
    for(let j=0;j<=N;j++){
        let x=(S/N)*j,xx=(S/N/N)*j*j;
        let a=c+down(A,x)-up(B,xx),b=c+up(A,x)-down(B,xx);
        let h=z+down(u,x)+down(v,xx);
        for(let k=0;k<items.length;k++){
            let Q=items[k];
            a+=down(Q[0],Q[1][j]); b+=up(Q[0],Q[2][j]);
            h+=down(Q[3],Q[4][j]);
        }
        Y[j]=el(a);
        let high=eu(b);
        emax=Math.max(emax,high);
        J[j]=high-down(t,x)-down(h,h>=0?fl[j]:fu[j]);
        mj=Math.max(mj,J[j]);
        mk=Math.max(mk,J[j]-Math.max(0,down(r,S-x)));
    }
    curv+=2*up(B,up(emax,eu(ceilQ(B,4*N*N))))+2*Math.abs(v)+18*(Math.abs(u)+2*Math.abs(v))
           +80*(Math.abs(z)+Math.abs(u)+Math.abs(v));
    let pad=ceilQ(exact(curv),8*N*N),c0=mj+pad,c2=mk+pad;
    let fee=up(per,up(h1*U,h1*U));
    let peak=up(S,S,first*h0*h0*(S/1000000)),empty=0;
    for(let i=1;i<=120;i++){
        let y=i*50*U;
        empty=Math.max(empty,down(S-eu(-y),Y[0])-up(peak,y));
    }
    let E={M,first,minCols,maxCols,p0,p1,h0,h1,w0,w1,mode,c,A,B,t,z,u,v,r,Y,J,ycurve,cost,fee,pad,mj,mk,c0,c2,empty};
    E.goal=exact(Math.max(-S,-price(E,policy))*M-empty);
    return E;
}

const DA=38196*(S/100000);
const lines=[[0,0],[2103,2],[4201,4],[7283,7],[10289,10],[13223,13],[16086,16],
[19800,20],[24280,25],[28591,30],[32742,35],[36741,40],[40596,45],[44313,50],
[47900,55],[51363,60],[54708,65],[57941,70],[64088,80],[69843,90],[75239,100],
[82727,115],[89566,130],[97805,150],[106901,175],[114880,200],[123247,230],
[130535,260],[138907,300],[147686,350],[156365,410],[164623,480],[172290,560],
[179303,650],[185665,750],[191888,870],[197389,1000],[202598,1150],[208209,1350],
[212751,1550],[217383,1800],[221872,2100],[227652,2600],[233564,3300],[239950,4500]]
.map(([c,k])=>[c*(S/1000000),k*U]);
function scalar(){
    check(DA+PHI+1<2*S&&ll(1000*S)+ll(10*S)>9200*U);
    check(2*(10200-695)*S>(PHI+1+240*U)*10200);
    const a=down(binaryL(618*U),S,618*U);
    for(const [c,k] of lines)check(0<=k&&0<=c&&c<=240*U&&c<=down(k,a));
    function visit(l,h){
        let ar=down(binaryL(h),S,h),al=up(binaryU(l),S,l);
        const s=up(h,h),t=down(binaryL(s),S,s);
        let bonus=0;
        for(let i=1;i<lines.length;i++){
            let [c,k]=lines[i];
            bonus=Math.max(bonus,c-down(k,ar));
        }
        if(bonus===0||t>=up(al,PHI+1+bonus))return 1;
        let m=Math.floor((l+h)/2);
        check(l<m&&m<h,"scalar subdivision");
        return visit(l,m)+visit(m,h);
    }
    return visit(618*U,S-U/10);
}
// This search selects a valid line. No optimality of the search is needed.
function choice(b,v){
    let i=0,j=lines.length-1;
    while(i<j){
        let k=(i+j)>>1;
        if((lines[k+1][0]-lines[k][0])*v>b*(lines[k+1][1]-lines[k][1]))i=k+1;
        else j=k;
    }
    return lines[i];
}
function slope(Q,d,b){
    check(Q>=d&&d>=0);
    let [c,k]=choice(b,Q-d);
    return down(DA,d)+Math.max(0,down(c,Q-d)-up(k,b));
}
const dTable=new Map();
function ambiguity(w){
    if(!dTable.has(w)){
        check(0<=w&&w<=S);
        const x=el(-up(L+2*K,w)+down(K,down(w,w)));
        dTable.set(w,hom(x));
    }
    return dTable.get(w);
}
const highCache=new Map();
function high(Q,d0,theta,M,step=U/4){
    let name=[Q,d0,theta,M,step].join(",");
    if(!highCache.has(name)){
        let h=Infinity;
        for(let x=theta;x<694*U;x+=step)h=Math.min(h,down(x,slope(Q,d0,x+step)));
        highCache.set(name,M*h);
    }
    return highCache.get(name);
}

const chords=new Map(),RATIO=1000;
function edgeTable(T){
    if(!chords.has(T)){
        check(6<=T&&T<=20&&Number.isInteger(T));
        let input=floats(RATIO),drop=floats(RATIO),discount=floats(14);
        for(let j=1;j<=RATIO;j++){
            let x=j*(S/RATIO);
            input[j]=hom(x);
            let a=eu(up(lu(x),T,T-1)),b=eu(up(lu(S+a),T-1,T));
            drop[j]=Math.max(0,S+x-b);
        }
        let d=el(down(-LN-1,1,T)),a=S,sum=0;
        for(let i=1;i<=14;i++){
            sum+=a;a=down(a,d);
            discount[i]=Math.floor(sum/i);
        }
        chords.set(T,{input,drop,discount});
    }
    return chords.get(T);
}
function chord(a,b,v){
    if(a<b){let t=a;a=b;b=t;}
    if(b===0)return 0;
    let x=exact(b*RATIO),j=Math.floor(x/a);
    let left=exact(j*a);
    check(left<=x&&j<=RATIO&&(x-left)<a);
    let y=down(a,v[j]);
    if(j<RATIO)y+=down(x-left,v[j+1]-v[j]);
    return Math.max(0,y);
}
function cells(E,G,T){
    check(N%G===0);
    let {M,p0,p1,h1,Y,J,mj,mk,r,ycurve}=E;
    let table=edgeTable(T),step=S/G,B=N/G;
    let F=floats(G),Ymin=floats(G),gap=floats(G),mark=floats(G);
    let headIn=floats(G),headOut=floats(G),ordinary=[],heavy=floats(G);
    const mult=el(-ceilQ(ycurve,8*N*N));
    for(let i=0;i<=G;i++){
        let l=i*B,h=Math.min(N,l+B),g=-Infinity,z=-Infinity,y=Infinity;
        for(let j=l;j<=h;j++){
            y=Math.min(y,Y[j]);
            g=Math.max(g,J[j]);
            z=Math.max(z,J[N-j]-Math.max(0,down(r,j*(S/N))));
        }
        Ymin[i]=Math.max(0,down(y,mult));
        F[i]=Math.max(0,down(fl[h],S,h1*U));
        gap[i]=mj-g;
        mark[i]=mk-z;
        check(gap[i]>=0&&mark[i]>=0);
    }
    for(let i=G;i>=0;i--){
        let j=Math.max(0,G-i-1);
        headIn[i]=chord(F[j],F[G],table.input);
        headOut[i]=chord(Ymin[j],Y[N],table.drop);
        heavy[i]=i===G?mark[i]:Math.min(heavy[i+1],mark[i]);
    }
    let Q=S-p1*U,lam=up(PHI+1,S-p0*U),d0=down(S,S,M*h1*U);
    check(0<d0&&d0<Q);
    return {E,G,T,M,step,B,table,F,Ymin,gap,mark,headIn,headOut,ordinary,heavy,Q,lam,d0};
}
function fill(C,i){
    let {G,F,Ymin,table}=C;
    let a=floats(G-i),b=floats(G-i);
    for(let j=0;j<=G-i;j++){
        let k=j+i,h=Math.min(G,k+1);
        a[j]=chord(F[j],F[h],table.input);
        b[j]=chord(Ymin[j],Math.min(Ymin[k],Ymin[h]),table.drop);
    }
    return C.ordinary[i]=[a,b];
}
// A common input coefficient and a discounted output norm drop.
function payment(C,i,r,edges,alpha,kappa){
    let {E,G,table,step,gap,headIn,headOut,mark,ordinary}=C;
    let disc=table.discount[r],u=Math.min(S,(i+1)*step);
    let head=mark[i]+Math.max(0,down(alpha,headIn[i]))+Math.max(0,down(disc,headOut[i]));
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
    if(edges<=6)v=Math.min(6*a,Math.max(v,2*b+2*c+down(k,S-u)));
    return head+v;
}
// If direct payment fails, tighten the upper bound on input entropy.
function trial(C,i,r,j,theta,target,edges,kappa){
    const {M,mark,step,Q,d0,T,lam}=C;
    if(mark[i]>=target)return target;
    let u=Math.min(S,(i+1)*step);
    let t=Math.min(j*u,Math.ceil(j*S/r)),D=ambiguity(t);
    let past=up(722*U,(j-1)*theta),z=0,y=theta;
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
// A trial certifies its returned value even if it misses the requested target.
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

const boundaries=new Map();
// At least nine distinct nonempty traces remain outside the seven.
function boundary(k,M){
    let key=k+" "+M;
    if(boundaries.has(key))return boundaries.get(key);
    let edges=[0,0];
    for(let j=1;j<=k;j++){
        let a=Array(2*edges.length-1).fill(0);
        for(let i=0;i<edges.length;i++)for(let h=0;h<edges.length;h++)
            a[i+h]=Math.max(a[i+h],edges[i]+edges[h]+Math.min(i,h));
        edges=a;
    }
    let cost=edges.map((v,i)=>k*i-2*v);
    check(cost.every(t=>t>=0));
    let T=Array(M+1).fill(Infinity);
    T[0]=0;
    for(let l=1;l<=9;l++){
        const A=Array(M+1).fill(Infinity);
        for(let t=l;t<=M;t++)for(let h=1;h<cost.length&&h<=t;h++){
            A[t]=Math.min(A[t],cost[h]+T[t-h]);
            if(l===9)A[t]=Math.min(A[t],cost[h]+A[t-h]);
        }
        T=A;
    }
    boundaries.set(key,T);
    return T;
}
function omitted(E,edges){
    let {first,M}=E,k=edges?6:7,T=boundary(k,M),n=Infinity;
    for(let m=first;m<=M;m+=2){
        n=Math.min(n,Math.ceil((T[m-1-edges]+(edges?k*(4-edges):0))/(2*k)));
    }
    return Math.max(n,0);
}
const MULT=10*U,MAX=27,dual=[];
// Bound a nonempty unpaired row by its least-score lift after projection.
function witnesses(C,n,project){
    let {E,B,G,Ymin,F,d0,Q}=C;
    check((n+1)*d0<=Q&&n<=10);
    if(!dual.length)for(let i=0;i<=120;i++)dual.push(S-eu(-50*U*i));
    const f2=floats(G),prices=[floats(MAX)];
    for(let i=0;i<G;i++){
        let x=(S/G)*i;
        f2[i]=eu(-down(L,x)-down(K/2,down(x,x)));
    }
    for(let j=1;j<=n;j++){
        let s=floats(MAX).fill(Infinity);
        for(let i=0;i<G;i++){
            let f=fu[i*B];
            let coeff=2*j*f+up(f,f)+(j-1)*(j-2)*f2[i];
            if(project)coeff=4*(coeff-f);
            let z=up(coeff,S,E.first*E.h0*E.h0*(S/1000000));
            let best=0;
            for(let k=1;k<=120;k++){
                let v=down(dual[k],Ymin[i])-up(50*U*k,z);
                if(v<best)break;
                best=v;
            }
            for(let k=0;k<=MAX;k++)s[k]=Math.min(s[k],best+Math.max(0,down(k*MULT,F[i])));
        }
        for(let k=0;k<=MAX;k++)s[k]+=prices[j-1][k];
        prices.push(s);
    }
    return prices;
}
// Interpolate a concave lower envelope of affine functions.
function supplement(s,rho){
    check(0<=rho&&rho<=MAX*MULT);
    let i=Math.min(MAX-1,Math.floor(rho/MULT));
    return s[i]+down(s[i+1]-s[i],rho-i*MULT,MULT);
}
function witnessGain(C,s,project,w,theta,H,step=U/2){
    let {M,d0,Q}=C;
    let D=ambiguity(w),prev=project?up(722*U,theta):0,ans=Infinity;
    for(let x=theta;x<694*U;x+=step){
        let y=x+step,d=Math.max(d0,Q-up(y,S,D)-prev);
        let gain=Math.max(H,M*down(x,slope(Q,d,y)));
        if(gain>=ans)continue;
        let [c,k]=choice(y,Q-d0);
        function probe(c,k){
            const v=down(DA,d0)+down(c,Q-d0)-up(k,y);
            if(v>0)gain=Math.max(gain,M*down(x,v)+supplement(s,down(x,DA-c)));
        }
        probe(c,k);
        if(gain<ans&&c>0)probe(0,0);
        ans=Math.min(ans,gain);
    }
    return ans-H;
}

// The three cases refer to the number of selected low bits.
function none(C,theta,H,goal){
    if(7*H>=goal)return 7*H;
    let n=Math.min(5,omitted(C.E,0)),w=witnesses(C,n,false),best=0;
    for(let t of [400,320,280,220,500,1000]){
        let g=witnessGain(C,w[n],false,t*U,theta,H);
        let add=t===1000?g:Math.min(g,C.heavy[Math.floor(t*U/C.step)]);
        best=Math.max(best,add);
        if(best+7*H>=goal)break;
    }
    return best+7*H;
}
function one(C,theta,H,goal){
    let req=goal-6*H;
    if(req<=0)return 6*H;
    let low=lowest(C,1,1,theta,req);
    if(low>=req)return 6*H+low;
    let n=Math.min(3,omitted(C.E,5)),w=witnesses(C,n,true);
    let ans=req;
    for(let e=5;e<=11;e++){
        let count=Math.min(n,omitted(C.E,e));
        if(e>5)low=lowest(C,1,1,theta,req,e);
        if(low>=req)break;
        if(!count||e===11){ans=Math.min(ans,low);break;}
        let best=low;
        for(let [x,y] of [[320,300],[260,365],[210,450],[390,240]]){
            let gain=witnessGain(C,w[count],true,(x+y)*U,theta,H);
            let a=Math.min(req,low+Math.min(gain,C.heavy[Math.floor(y*U/C.step)]));
            if(a<=best)continue;
            a=lowest(C,1,1,theta,a,e,Math.floor(x*U/C.step));
            best=Math.max(best,a);
            if(best>=req)break;
        }
        ans=Math.min(ans,best);
    }
    return ans+6*H;
}
function many(C,r,theta,H,goal,kappa){
    let val=(7-r)*H;
    for(let j=1;j<=r&&val<goal;j++){
        let limit=Math.min(goal-val,Math.ceil((goal-H*(7-r))/r)+450*U);
        val+=lowest(C,r,j,theta,limit,5,0,kappa);
    }
    return val;
}
function suffix(E,G=100,T=10,th=18,kappa=750*U){
    if(E.goal<0)return [];
    const C=cells(E,G,T),goal=E.goal+U/10,theta=th*U;
    let H=high(C.Q,C.d0,theta,E.M);
    let vals=[none(C,theta,H,goal),one(C,theta,H,goal)];
    for(let r=2;r<=7;r++)vals.push(many(C,r,theta,H,goal,kappa));
    return vals.map(v=>v-E.goal);
}

function pieces(i,cuts){
    let key=cuts[i]||[i],b=leaves[i][0].slice(),ans=[];
    function use(box,j){
        check(Number.isInteger(j));
        let [mode,v]=leaves[j][1];
        if(j===1744)mode=1;
        ans.push([box,[mode,v]]);
    }
    for(let q of key.slice(0,-1)){
        let [k,t,j]=q,a=b.slice();
        check([0,1,2].includes(k)&&b[2*k]<t&&t<b[2*k+1]);
        a[2*k+1]=b[2*k]=t;
        use(a,j);
    }
    use(b,key[key.length-1]);
    return ans;
}

function replay(plan,ids=null,limit=null){
    let {M,first,cuts,mods}=plan,inside=0,n=0,active=0,tries=0,weak=Infinity,index=null,failed=[];
    if(!ids)ids=Array.from(leaves.keys());
    for(let i of ids){
        for(let [k,l] of pieces(i,cuts).entries()){
            let e=env(l,M,first),mode=mods[i+"-"+k]||mods[i]||[100,10,18];
            if(limit&&e.goal<limit)continue;
            n++;
            let vals=suffix(e,...mode);
            if(vals.length)active++;
            tries+=vals.length;
            let v=vals.length?Math.min(...vals):-e.goal;
            if(v<weak){weak=v;index=[i,k];}
            if(v<=0)failed.push([i,k,e.goal,vals]);
            if(vals.length===0)inside++;
        }
    }
    return {M,first,n,inside,active,tries,weak,index,failed};
}

function controls(data,plan){
    const bad=(fn)=>{
        let caught=false;
        try{fn();}catch(e){caught=true;}
        check(caught,"negative control accepted");
    };
    const L=data.leaves.slice();
    L[1]=L[0];
    bad(()=>cover({...data,leaves:L}));
    const R=data.rates.slice();
    R[164]=R[164].slice();
    R[164][2]++;
    bad(()=>cover({...data,rates:R}));
    const [box,[m,v]]=data.leaves[1301];
    let u=v.slice();u[2]++;
    bad(()=>env([box,[m,u]],plan.M,plan.first));
    let a=box.slice();a[1]=500;
    bad(()=>env([a,[m,v]],plan.M,plan.first));
    let e=env(data.leaves[1301],plan.M,plan.first);
    check(e.goal>0&&none(cells(e,100,10),18*U,0,100*S)<100*S);
    check(suffix({...e,goal:50*S},100,10,18).some(v=>v<0));
}

function main(args,write){
    check(!args.length||args.length===1&&args[0]==="--test"||args.length===2,
          "use node check.cjs, node check.cjs --test, or node check.cjs START STOP");
    cover(data);
    arithmetic();
    grid();
    controls(data,plan);
    write("Coverage, arithmetic and negative controls passed");
    let counts=[0,5,6,7,8,9,10].map(k=>omitted(plan,k));
    check(String(counts)==="7,3,2,2,1,1,0");
    write("Unpaired omissions for 0,5,6,7,8,9,10 edges  "+counts.join(" "));
    if(args.length===1){
        const r=replay(plan,[368,1137,1206,1301,1305,1631,1744]);
        check(r.failed.length===0&&r.n===13);
        write("Sample of 13 boxes passed. The full run was skipped.");
        return;
    }
    let [start,stop]=args.length?args.map(Number):[0,leaves.length];
    check(Number.isInteger(start)&&Number.isInteger(stop)&&0<=start&&start<stop&&stop<=leaves.length);
    let n=0,active=0,tries=0,weak=Infinity;
    for(let i=start;i<stop;i+=150){
        let next=Math.min(i+150,stop);
        const res=replay(plan,Array.from({length:next-i},(_,j)=>i+j));
        check(!res.failed.length,JSON.stringify(res.failed));
        n+=res.n;
        active+=res.active;
        tries+=res.tries;
        weak=Math.min(weak,res.weak);
        write("Passed ["+i+", "+next+")");
    }
    write([n,"boxes,",n-active,"direct,",active,"with suffix,",tries,"cases"].join(" "));
    write("Certified margin in scaled units  "+weak+" / "+S);
    if(args.length){
        write("Range check only. The scalar subdivision was skipped.");
        return;
    }
    check(n===1803&&active===1224&&tries===9792&&weak>0);
    let sub=scalar();
    check(sub===233302);
    write("Scalar subintervals  "+sub);
    write("Verified incremental certificate for odd sizes 601 through 617");
}

module.exports={main,S,U,check,exact,down,up,el,eu,lu,ll,binaryL,arithmetic,cover,grid,env,
                cells,fill,scalar,slope,ambiguity,pieces,lines};
if(require.main===module)main(process.argv.slice(2),console.log);
