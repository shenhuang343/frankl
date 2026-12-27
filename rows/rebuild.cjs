"use strict";

// Reconstruct the numerical inputs from two pinned upstream revisions.
// Parse numbers and tree cuts only. None of the retrieved Python is executed.
const revisions=["18258f3fbf294ec1a6cb84071dc7559620c16998","5bacb24ef68849495be2122952ee679bb4f17bf5"];
const hashes={
    "521/check.py": "abe3e607e19ac1f8999d4d21a94fa97b5817897a7bf8a3f9f0e0758efebd5bf1",
    "521/sizes.json": "241e9c16c867144ab1e36b8bd4a9e9dada41bed5808a4e3efd883668acf3ac67",
    "521/gram.json": "c0ace3eb576fd797f87575a7c1a9bba5a780c6ab337848f204b9226132df1e1f",
    "521/lines.json": "99d9310a29081b5d54d0c730f8dea5635a306b19fca4d3bd6742ad8a04a7ed0d",
    "521/rates.json": "9c4a971b3a5821cee498407941b97bac637ab7c0c1a5374c884a792c0921d9f6",
    "521/tables.txt": "db9537fca91fe40fff88abcee2c8ce283c405162e9f8ebd5611c859ba42ec154",
    "551/verify.py": "630ccf576053d5be9ca51c5a6ae3e2ed19719e76335d62b9488e924a8fb2ce5d",
    "551/run.txt": "e4d819c37e770e1ff29cca1ef75781d793fb91665ec59df7d86c9e6558f1b7c0",
    "551/patch.json": "ae7f2e38899a73cebc70f5b9e9d5e7858280b62d6414e84ce0ff0a350562071d",
    "551/frontier/patch18.json": "517a5eec9083be8ff7db184ff73ab0fd6142be63bc1f2f540a280ec5347ea4a4",
    "551/frontier/extra.json": "b1b75567ba3177e4a4b0d712b2697832af002b5c71ba574b7b1f6b4c125464c4",
    "551/frontier/replay.txt": "26d31fe6537bb097d7446596895709f84d3c584385c69208f7e5cdc78fe148bd",
    "551/dense/extra.json": "3024d795f2843a7265498f955c0479a5ea4b13903b02df7962b4a279b6b5eb65",
    "551/dense/patch.json": "5db4d2d92edb42445a4b25e77dbbc9b2bfd5fcf2b38e26d7a85833de25371e71",
    "551/dense/replay.txt": "0eae98b62aced7becaaae26d66f2cf8ba4799c7a8e6371bfdd001f1ffe9e631b",
    "601/patch.json": "faeea46fac7f33561c91c337fd731d90c4f889d537059c80eb08c3273bdc8767",
    "601/extra.json": "273785a0417539f5c0dd6ac16819ea40557de7497fb4b5bcefcb63697f49e98a",
    "601/replay.txt": "89401bf7e56e237b45383c894726e57e164ba3b206d6b8f5154efda06fdfd5b8"
};
function collect(input) {
    function requireTrue(ok) {
        if(!ok)throw new Error("Inconsistent parameters");
    }
    const read=name=>JSON.parse(input[name+".json"]);
    const rates=[...read("521/rates"),...read("521/lines"),...read("521/gram")];
    requireTrue(rates.length===164);
    let certified=new Set();
    for(let s of input["521/tables.txt"].trim().split("\n").slice(1)){
        let [id,...line]=s.split(/\s+/).map(Number);
        requireTrue(line.pop()>0&&String(line)===String(rates[id]));
        certified.add(id);
    }
    requireTrue(certified.size===86);
    const parents=rates.map((_,i)=>i);
    for(let i=104;i<164;i++){
        let [p,q,b,c,t,l,r,r0,r1,eps]=rates[i];
        for(let end=r1+1;end<=230;end++){
            let num=b*(200000+t*r1),den=200000+t*end;
            let rounded=Math.floor(num/den);
            requireTrue(0<rounded&&rounded*den<=num);
            rates.push([p,q,rounded,c,t,l,r,r0,end,eps]);
            parents.push(i);
        }
    }
    requireTrue(rates.length===527);
    const extras=JSON.parse(input["551/verify.py"].match(/extra=(\[.*\])/)[1]);
    for(let [name,more] of [
        ["551/run.txt",extras],
        ["551/frontier/replay.txt",read("551/frontier/extra")],
        ["551/dense/replay.txt",read("551/dense/extra")],
        ["601/replay.txt",read("601/extra")]]){
        let listed=input[name].split("\n").filter(s=>/^(New Gram|Gram comparison) /.test(s));
        requireTrue(listed.length===more.length);
        for(let [j,row] of more.entries()){
            let line=listed[j].split(/\s+/).slice(2).map(Number);
            requireTrue(line.pop()>0&&String(line)===String(row));
            certified.add(rates.length);
            parents.push(rates.length);
            rates.push(row);
        }
    }
    requireTrue(rates.length===552);
    const src=input["521/check.py"];
    function tuples(s){
        return [...s.matchAll(/\(([0-9,]+)\)/g)].map(m=>JSON.parse("["+m[1]+"]"));
    }
    const terms=tuples(src.slice(src.indexOf("terms=["),src.indexOf("orders=")))
        .map(([b,a,c])=>[b,a,c||b]);
    requireTrue(terms.length===19);
    for(let [k,a,c] of tuples(src.slice(src.indexOf("orders="),src.indexOf("terms.extend"))))
        terms.push([-k,a,c]);
    requireTrue(terms.length===47);
    const skips=[];
    function walk(b,n) {
        if(n==="skip"){
            requireTrue(b[4]>b[1]||1000*b[5]<b[0]*b[0]);
            skips.push(b);
            return [];
        }
        if(n.length===2)return [[b,n]];
        requireTrue(n.length===3&&[0,1,2].includes(n[0]));
        let i=2*n[0],l=b.slice(),h=b.slice();
        l[i+1]=h[i]=Math.floor((b[i]+b[i+1])/2);
        requireTrue(l[i+1]>b[i]&&h[i]<b[i+1]);
        return [...walk(l,n[2]),...walk(h,n[1])];
    }
    let leaves=walk([0,500,70,1000,0,500],read("521/sizes"));
    requireTrue(skips.length===49&&leaves.length===1090);
    for(let [name,num] of [
        ["551/patch",1153],["551/frontier/patch18",1302],
        ["551/dense/patch",1795],["601/patch",1797]]){
        let patch=read(name),byBox=Array.isArray(patch);
        if(byBox)patch=Object.fromEntries(patch);
        leaves=leaves.flatMap(([b,n],i)=>{
            let key=byBox?b:i;
            let ans=walk(b,patch[key]||n);
            delete patch[key];
            return ans;
        });
        requireTrue(!Object.keys(patch).length&&leaves.length===num&&skips.length===49);
    }
    let used=new Set();
    for(let [[p,q,h,k,w,y],[m,a]] of leaves)if(m>1){
        let [l,r,b,c,t,d,e,i,j]=rates[m-2];
        requireTrue(l<=p&&q<=r&&b*100000===a[2]&&(i===undefined||i<=p-y&&q-w<=j));
        requireTrue(certified.has(parents[m-2]));
        used.add(parents[m-2]);
    }
    const references=Array.from(used).sort((a,b)=>a-b);
    return {rates,terms,leaves,skips,references};
}

function serialize(data){
    return "{\n"+Object.entries(data).map(([k,v])=>
        JSON.stringify(k)+":[\n"+v.map(a=>JSON.stringify(a)).join(",\n")+"\n]"
    ).join(",\n")+"\n}\n";
}

async function main(){
    const fs=require("node:fs"),crypto=require("node:crypto");
    const input={};
    if(!process.argv[2]&&(process.env.HTTPS_PROXY||process.env.https_proxy)){
        // Recent Node releases can apply the user's configured HTTPS proxy to fetch.
        require("node:http").setGlobalProxyFromEnv?.();
    }
    for(const [name,digest] of Object.entries(hashes)){
        let path="research/finite"+name,ref=revisions[name.startsWith("521/")?0:1];
        let bytes;
        if(process.argv[2]){
            bytes=require("node:child_process").execFileSync("git",
                ["-C",process.argv[2],"show",ref+":"+path]);
        }else{
            let root="https://raw.githubusercontent.com/long-mathematics/frankl-union-closed-sets/";
            let r=await fetch(root+ref+"/"+path);
            if(!r.ok)throw Error(path+" HTTP "+r.status);
            bytes=Buffer.from(await r.arrayBuffer());
        }
        if(crypto.createHash("sha256").update(bytes).digest("hex")!==digest)
            throw Error("Checksum mismatch for "+path);
        input[name]=bytes.toString("utf8");
    }
    const ref=collect(input);
    if(serialize(ref)!==fs.readFileSync(__dirname+"/inputs.json","utf8"))
        throw Error("Parameter mismatch");
    console.log("Matched",ref.leaves.length,"boxes,",ref.skips.length,"discards,",
                ref.references.length,"source comparisons");
}
module.exports={collect,serialize};
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
