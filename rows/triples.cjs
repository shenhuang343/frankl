"use strict";
// Directed bounds for all parent comparisons used by check.cjs.
// With --exact all scaled multiply-divides use signed integer division.
const allInteger=process.argv.includes("--exact");
const S=1000000000000, U=S/1000, PHI=1618033988750, LN2=693147180559;
const {abs,min,max,floor,ceil}=Math;
function test(ok,hint="assertion failed"){if(!ok)throw Error(hint);}
function exact(n){test(Number.isSafeInteger(n));return n;}
function df(a,b,d=S){
    if(a===0||b===0)return 0;
    if(!allInteger){
        let r=a*b/d;
        if(abs(r)<2**50&&d>0)return floor(r)-1;
    }
    const z=BigInt(exact(a))*BigInt(exact(b)),q=BigInt(exact(d));
    test(q>0n);
    return exact(Number(z/q-(z%q<0n?1n:0n)));
}
function uf(a,b,d=S){return -df(-a,b,d);}
function root(a,b,upper){
    if(!a||!b)return 0;
    let n=Math.sqrt(a*b),v=upper?ceil(n)+1:max(0,floor(n)-1);
    let x=BigInt(v),y=BigInt(a)*BigInt(b);
    test(upper?x*x>=y:x*x<=y);
    return v;
}
function ln(x){
    test(x>0&&x<=S);
    let e=0;
    while(x<S){x*=2;e++;}
    let t=max(0,df(x-S,S,x+S)),q=max(0,df(t,t)),z=0;
    for(let j=33;j>0;j-=2)z=floor(2*S/j)+df(q,z);
    return max(0,df(t,z))-e*(LN2+1);
}
const cents=new Map(),slopes=new Map();
function entropy(x){
    if(x===0||x===S)return 0;
    let v=cents.get(x);
    if(v===undefined){
        if(cents.size>150000)cents.clear();
        v=max(0,-uf(x,ln(x)+150));cents.set(x,v);
    }
    return v;
}
function tangent(x){
    let v=slopes.get(x);
    if(v===undefined){
        if(slopes.size>150000)slopes.clear();
        v=-ln(x)-S;slopes.set(x,v);
    }
    return v;
}
function setup(){
    const s=BigInt(S),P=BigInt(PHI);
    test(P*(P-s)>s*s&&(P-1n)*(P-1n-s)<s*s);
    let v=0n;
    for(let j=1n;j<43n;j+=2n)v+=2n*s*100000n/(j*3n**j);
    test(v>BigInt(LN2)*100000n&&v+30n<BigInt(LN2+1)*100000n);
}
const pattern=[
 [0,-1,-1,-1,-1],[-1,0,1,1,1],[-1,1,0,1,1],[-1,1,1,0,1],
 [1,-1,0,0,-1],[1,0,-1,0,-1],[1,0,0,-1,-1],[0,0,0,0,1]
];
const squares=[
 [0,-1,-1,-1,-1],[-1,-1,0,0,0],[-1,0,-1,0,0],[-1,0,0,-1,0],[-1,0,0,0,0]
];
const out=[
 [1,0,0,0,0],[-1,1,0,0,0],[-1,0,1,0,0],[-1,0,0,1,0],
 [1,0,-1,-1,1],[1,-1,0,-1,1],[1,-1,-1,0,1],[-1,1,1,1,-3]
];
function radius(a,r){
    return abs(a[0])*r[0]+abs(a[1])*r[1]+abs(a[2])*r[2]+abs(a[3])*r[3]+abs(a[4])*r[4];
}
function parameters(data,id,forceGram=false){
    let row=data.rates[id];
    let [l,h,b,c,t,u,v,x,y,z]=row;
    test(row.every(Number.isInteger)&&365<=l&&l<h&&h<=452&&0<c&&c<l*100&&0<u&&u<=v&&b>0);
    let L=l*U,H=h*U,B=b*U,C=c*(S/100000),V=h*(1000-h)*(S/1000000);
    let base=u*(S/100000000),slope=df((v-u)*(S/100000000),S,H-L);
    let r={id,L,H,B,C,V,base,slope};
    if(id<15){
        test(t>=0&&row.length===7);
        let k=t*(S/100000),alpha=uf(B,V,2*V+C+2*k);
        return {...r,small:true,k,alpha};
    }
    test(id<164||id>=527);
    test(row.length===10&&h<2*x&&x<=y&&x*U<V&&t>0&&t*y<200000&&z>=0);
    test(200<=t&&t<=700);
    const gram=forceGram||id>=104;
    if(gram)test(C>=V);
    const tau=t*(S/100),delta=t*y*(S/100000);
    return {...r,small:false,gram,tau,low:x*U,stop:y*U,
            bb:2*S-delta,kk:2*S+delta,eps:z*(S/1000000)};
}
function cost(a,r){
    return uf(abs(a[0]),r[0])+uf(abs(a[1]),r[1])+uf(abs(a[2]),r[2])
        +uf(abs(a[3]),r[3])+uf(abs(a[4]),r[4]);
}
// Return an affine lower bound for (G_I+a)/B, or G_I+a in the first test.
function affine(P,m,r){
    const [p,d,e,f,y]=m,q=S-p,a=S-d-e-f-y;
    let probs=[a,e+f-p+y,d+f-p+y,d+e-p+y,p-d-y,p-e-y,p-f-y,y];
    let A=[0,0,0,0,0],H=0;
    for(let i=0;i<8;i++){
        let x=probs[i],v=pattern[i],u=x+radius(v,r);
        if(u<0)return null;
        const t=min(S,max(x,floor(u/4),1)),b=tangent(t);
        H+=t+uf(b,x);
        for(let j=0;j<5;j++)A[j]+=b*v[j];
    }
    let l=uf(PHI,q);
    let Z=P.base+df(P.slope,p-P.L)-uf(l,H)
          -uf(uf(PHI,r[0]),cost(A,r))-24;
    // See weighted.md for the optional entropy adjustment on triples.
    // At a feasible point the probability of three absent bits is 1-d-e-f-y.
    if(P.absence&&a+r[1]+r[2]+r[3]+r[4]>=200*U)Z-=P.absence*(S/1000000);
    if(P.reserve){
        const loss=P.reserve*U-H+cost(A,r);
        Z-=max(0,uf(1320*(S/1000000),loss));
    }
    for(let j=0;j<5;j++)A[j]=df(-l,A[j]);
    A[0]+=df(PHI,H)+P.slope;
    const v=[a,q-d,q-e,q-f,q],slo=[],shi=[],rad=[],W=[0,0,0,0,0];
    for(let j=0;j<5;j++){
        let t=v[j],h=radius(squares[j],r);
        if(t+h<0)return null;
        let x=max(0,t-h);
        slo.push(max(0,df(x,x)));
        shi.push(uf(t+h,t+h));
        rad.push(h);
    }
    for(let i=0;i<8;i++){
        let c=out[i],lo=i===7?S:0,hi=lo;
        for(let j=0;j<5;j++){
            let w=c[j];if(!w)continue;
            lo+=w*(w>0?slo[j]:shi[j]);
            hi+=w*(w>0?shi[j]:slo[j]);
        }
        lo=max(0,lo);hi=min(S,hi);
        if(hi<lo)return null;
        const l0=entropy(lo),l1=entropy(hi);
        const u=lo===hi?0:Math.round((l1-l0)*S/(hi-lo));
        test(abs(exact(u))<=100*S);
        Z+=min(l0-uf(u,lo),l1-uf(u,hi))+(i===7?u:0);
        for(let j=0;j<5;j++)W[j]+=u*c[j];
    }
    for(let j=0;j<5;j++){
        let w=W[j],a=v[j],h=rad[j];
        let j2=w>=0?df(a,a):uf(a,a)+uf(h,h);
        Z+=df(w,j2);
        let g=df(2*w,a);
        // The error in this derivative multiplies a displacement of radius h/S.
        Z-=ceil(3*h/S);
        for(let i=0;i<5;i++)A[i]+=g*squares[j][i];
    }
    test(abs(exact(Z))<250*S&&A.every(a=>abs(exact(a))<500*S));
    if(P.small)return [Z,A];
    Z=df(Z,S,P.B)-16;
    for(let i=0;i<5;i++)A[i]=df(A[i],S,P.B);
    return [Z,A];
}
const pairTable=new Map();
function pairGain(p){
    if(pairTable.has(p))return pairTable.get(p);
    const q=S-p,lambda=uf(PHI,q),shift=20*U;
    function upper(x){return x>=shift? -df(x,ln(x)):shift-x-df(x,x>=0?ln(shift):ln(shift)+150);}
    let values=[[0,0],[230*U,0]];
    for(let d=230*U;d<=480*U;d+=U){
        const x=((q-d)/U)**2*(S/1000000),y=(q/U)**2*(S/1000000)-x,z=S-x-2*y;
        let H=upper(q-d)+2*upper(d)+upper(p-d);
        test(H>0);
        values.push([d,entropy(x)+2*entropy(y)+entropy(z)-uf(lambda,H)-S/20000]);
    }
    pairTable.set(p,values);
    return values;
}
function checkPairs(P){
    let least=Infinity;
    for(let p=P.L;p<=P.H;p+=U){
        let a=P.base+df(P.slope,p-P.L);
        for(let [d,g] of pairGain(p))
            least=min(least,2*(a+g)-uf(P.B,uf(d,d-P.C)));
    }
    test(least>=0,"pair "+P.id+" "+least);
    return least;
}
function smallTest(P,m,r,Z,A){
    let {alpha,C,k}=P,z=uf(k,k);
    for(let i=1;i<=3;i++){
        z+=uf(m[i],m[i]-C)+uf(r[i],r[i]);
        A[i]-=df(alpha,2*m[i]-C);
    }
    return Z-uf(alpha,z)-cost(A,r)-10>=0;
}
// Quick bound by ranges, then a joint affine bound including the dependence on G.
function weighted(P,l,h,m,r,Z,A){
    const {bb,kk,low,eps,V,C,tau,B}=P;
    const minT=df(P.base+df(P.slope,l[0]-P.L),S,B);
    let R=cost(A,r),T=max(minT,Z-R);
    test(T>=0&&R<250*S&&Z<250*S&&minT>=6000000);
    const b0=(!P.gram||l[3]>=V)?S:S-uf(98*(V-l[3]),S,100*V);
    test(b0>=0);
    let gl=[0],gh=[0],D=[0],minus=[0];
    let sum=0,neg=0;
    for(let i=1;i<=3;i++){
        let x=l[i],y=h[i];
        let a=2*V-y;
        test(a>0);
        let gap=a-root(a,2*(V-low),true);
        test(gap>0);
        D.push(uf(max(0,h[1]+h[2]+h[3]-y-x),S,gap));
        test(D[i]>=0&&D[i]<600*S);
        let f=max(0,df(x,x-C)),g=max(0,uf(y,y-C));
        gl.push(f);gh.push(g);
        sum+=f;
        neg+=max(0,min(df(x,C-x),df(y,C-y)));
    }
    let refund=df(df(kk,T),neg);
    let coarse=uf(2*(gh[1]+gh[2]),gh[3])-df(gl[3],gl[3])
             -df(max(0,gl[1]-gh[2]),max(0,gl[1]-gh[2]))-df(eps,sum);
    for(let i=1;i<=3;i++){
        let u=uf(gh[i],gh[i]+eps)-df(df(bb,T),gl[i])-df(max(0,df(tau,l[i])),max(0,df(T,T)));
        minus.push(max(0,-u));
        coarse+=uf(u,u>0?D[i]:i===3?S:b0);
    }
    if(P.gram&&l[3]>V){
        for(let i=1;i<=3;i++){
            let j=i%3+1,k=j%3+1;
            let w=df(V,l[k]-V)+df(l[i]-V,l[j]-V);
            let v=df(w,S,uf(V,V));
            refund+=df(df(1960*U,v),root(minus[i],minus[j],false));
        }
    }
    if(coarse<=refund)return 1;
    if(Z<R)return 0;
    let center=[0],rad=[0],s=0,dr=0;
    for(let i=1;i<=3;i++){
        let x=floor((gl[i]+gh[i])/2),b=gh[i]-x;
        center.push(x);rad.push(b);s+=x;dr+=b;
    }
    let total=uf(s,s-eps)+uf(dr,dr),gain=[0],directions=[0],price=0;
    let c1=uf(bb,Z),c2=uf(tau,uf(Z,Z));
    for(let i=1;i<=3;i++){
        let g=center[i],h0=rad[i],d=m[i],w=r[i];
        total-=df(2*g,g);
        // Linearize U in g, distance and x. The discarded term -tau*d*(x-Z)^2 is nonpositive.
        let seed=uf(g,g+eps)-df(df(bb,Z),g)-df(max(0,df(tau,d)),max(0,df(Z,Z)))
                +uf(h0,h0)+uf(uf(bb,R),h0)+uf(uf(2*tau,Z),uf(R,w));
        let dg=2*g+eps-c1,dd=-c2,dx=-uf(bb,g)-uf(uf(2*tau,d),Z);
        seed+=uf(3,h0)+uf(3*(ceil(tau/S)+1),w)+uf(3*(ceil(2*Z/S)+2),R);
        let width=uf(abs(dg),h0)+uf(abs(dd),w)+uf(abs(dx),R);
        let a=i===3?S:b0,b=D[i],slope=selectSlope(a,b,seed,width);
        test(slope>=0);
        if(a>=b)total+=uf(slope,seed);
        else total+=max(uf(a,seed)+uf(abs(a-slope),width),
                        uf(b,seed)+uf(abs(b-slope),width));
        gain.push(2*s-4*g-eps+df(slope,dg));
        directions.push(df(slope,dd));
        price+=df(slope,dx);
        total+=uf(3,h0+w+R);
        test(abs(total)<2**51&&abs(price)<2**51&&abs(gain[i])<2**51&&abs(directions[i])<2**51);
    }
    total+=uf(uf(abs(price),abs(A[0])),r[0])+uf(uf(abs(price),abs(A[4])),r[4]);
    for(let i=1;i<=3;i++){
        let g=gain[i],linear=directions[i]+df(price,A[i]);
        total+=uf(3,r[i]);
        if(g>=0){
            let lo=max(0,uf(l[i],l[i]-C))-center[i];
            total+=max(uf(g,lo)+uf(linear,l[i]-m[i]),
                       uf(g,gh[i]-center[i])+uf(linear,h[i]-m[i]));
        }else{
            let a=max(0,df(m[i],m[i]-C)),v=m[i]<=C?0:2*m[i]-C;
            total+=uf(g,a-center[i])+uf(abs(linear+df(g,v))+3,r[i]);
        }
    }
    return total<=refund?2:0;
}
function selectSlope(a,b,z,r){
    if(a>=b)return z<=0?a:b;
    if(z>=r)return b;
    if(z<=-r)return a;
    return exact(a+Math.round((b-a)*(z+r)/(2*r)));
}
function compare(data,id,cap=5000000,forceGram=false,reserve=0,absence=0){
    const P=parameters(data,id,forceGram);
    test(Number.isInteger(reserve)&&0<=reserve&&reserve<=2000);
    test(Number.isInteger(absence)&&0<=absence&&absence<=5000);
    P.reserve=reserve;P.absence=absence;
    let smallest=P.small?checkPairs(P):null;
    const {L,H,C}=P,c=P.small?C:0;
    let seen=0,pruned=0,coarse=0,deep=0,best=Infinity,depth=0;
    // Sort distances in descending order. Below C all three positive parts vanish.
    const stack=[[[L,C,c,c,0],[H,H,H,H,H-C],0]];
    while(stack.length){
        let [l,h,dep]=stack.pop();
        h[1]=min(h[1],h[2]+h[3],h[0]-l[4]);
        h[2]=min(h[2],h[1]);h[3]=min(h[3],h[2]);
        l[2]=max(l[2],l[3],floor(l[1]/2),l[1]-h[3]);
        l[3]=max(l[3],l[1]-h[2]);
        l[1]=max(l[1],l[2]);
        l[4]=max(l[4],l[0]-h[2]-h[3]);
        h[4]=min(h[4],h[0]-l[1],S-l[1]-l[2]-l[3]);
        // The half of the longest distance can be nonintegral.
        if(l[0]>h[0]||l[1]>h[1]||l[2]>h[2]||l[3]>h[3]||l[4]>h[4])continue;
        let m=[],r=[];
        for(let j=0;j<5;j++){m.push(floor((l[j]+h[j])/2));r.push(h[j]-m[j]);}
        depth=max(depth,dep);
        seen++;
        let a=affine(P,m,r);
        if(!a){pruned++;continue;}
        let ok=P.small?smallTest(P,m,r,a[0],a[1]):weighted(P,l,h,m,r,a[0],a[1]);
        if(ok){if(ok===2)deep++;else coarse++;continue;}
        let width=0,index=0,w=P.small?[2,2,2,2,3]:[3,4,4,4,4];
        for(let j=0;j<5;j++)if((h[j]-l[j])*w[j]>width){width=(h[j]-l[j])*w[j];index=j;}
        best=min(best,width);
        if(width<1e4||seen>cap)throw Error(JSON.stringify({id,l,h,seen,coarse,deep,a,best}));
        let h0=h.slice(),l1=l.slice();
        h0[index]=l1[index]=m[index];
        stack.push([l,h0,dep+1],[l1,h,dep+1]);
    }
    return {id,seen,pruned,coarse,deep,best,depth,smallest};
}
function main(data,ids,write){
    setup();
    const list=ids.length?ids:data.references;
    test(data.references.length===104&&new Set(data.references).size===104);
    let sum=0,resolved=0,panels=0;
    write("row nodes excluded simple affine depth");
    for(let i of list){
        test(data.references.includes(i));
        const r=compare(data,i);
        sum+=r.seen;
        panels+=r.pruned;
        resolved+=r.coarse+r.deep;
        write([i,r.seen,r.pruned,r.coarse,r.deep,r.depth].join(" "));
    }
    write("Checked "+list.length+" comparisons, "+sum+" nodes, "+
        panels+" infeasible and "+resolved+" proved directly");
    if(ids.length)write("Selected rows only");
}
if(require.main===module)main(require("./inputs.json"),process.argv.slice(2).filter(x=>x!=="--exact").map(Number),console.log);
module.exports={main,compare,affine,setup,parameters};
