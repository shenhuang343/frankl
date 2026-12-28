// Alternate test of the two-projection inequalities. Fix the odd
// row count, then scan possible internal cardinalities and costs.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
namespace {
constexpr int start=701;
constexpr int P[]={5149,5042,5042,4983,4881,4666,4316,3740,2980,2273,1698,2122};
int choose[15][15];
struct Entry{int cap,sum,score;};
struct Order{int global=0; vector<Entry> table[15];};
int rounds,tests;
long long active;
int up(int a,int b){
    assert(a>=0&&b>0);
    return (a+b-1)/b;
}
void verify(int s,int r,int t,Entry i,Entry j){
    int h=r+t, C=-i.sum-j.sum;
    int u=i.score+j.score, w=s-2, q=107-8*s;
    int tail=0,weight=0;
    for(int a=2;a<=s;++a){
        tail+=choose[s][a];
        weight+=(2*a-s)*choose[s][a];
    }
    assert(weight==s*(s-1));
    int limit=(P[s]+q*(1<<s)-u)/8;
    for(int m=start;m<=limit;m+=2){
        int D=(m-1)/2, A=D+1,B=A+2-r;
        int T=max(up(A,i.cap),up(B,j.cap));
        if(T>(1<<(14-s)))break;
        int need=8*m+u-P[s];
        int n0=up(need,q);
        assert(n0>=2);
        if((n0-2)*weight>(C+2*s-2)*tail)break;
        ++active;
        for(int type=0;type<3;++type){
            int single=(type!=0);
            if(type==1&&(A>i.cap*((h-1)/2)+h||B>j.cap*((h-1)/2)+h))continue;
            for(int n=n0;n<=1+single+tail;++n){
                int rank=up(weight*(n-1-single),tail)-s-(s-2)*single;
                if(rank>C)break;
                // Even the good groups alone must fit.
                if(max(1,T-(C-max(0,rank))/2)*n>m-h)break;
                int cost=max(0,rank),base=0;
                if(type==2){
                    // Try all possible counts of rows without x and
                    // fill the smallest available sizes first.
                    int least=100000,possible=0;
                    for(int a=1;a<=n/2;++a){
                        int rest=a-1, total=n-a-s;
                        for(int k=3;k<s&&rest;++k){
                            int qty=choose[s-1][k];
                            if(k==3)qty=min(qty,2*(s-1)/3);
                            total+=(2*k-s)*min(qty,rest);
                            rest-=min(qty,rest);
                        }
                        if(!rest&&n-a<=(1<<(s-1))){
                            possible=a;
                            least=min(least,total);
                        }
                    }
                    cost=max(cost,least);
                    base=n-possible;
                }
                if(type==0&&s==6&&n>22)cost=max(cost,11);
                if(type==0&&s==4&&n>10)base=n-2;
                for(int c=cost+((cost+s*n)%2);c<=C&&q*n-8*c>=need;c+=2){
                    int f=base;
                    if(type==0&&s==5&&n>15&&c<=13)f=n-4;
                    int b=min(T-1,(C-c)/2), good=T-b;
                    if(type==1&&good>(h-1)/2)continue;
                    if(f>0&&good*f+b>D)continue;
                    int bill=good*(w*n+c)+b*(w*(n/2)+1);
                    assert(bill>w*(m-h)+C);
                }
            }
        }
    }
}
void compare(int r,int t,const Order& one,const Order& two){
    ++rounds;
    assert(one.global&&two.global);
    int floor=8*start+one.global+two.global;
    assert(floor>P[0]);
    for(int s=1;s<=3;++s)assert(floor>P[s]+(107-8*s)*((1<<s)-s+1));
    for(int s=4;s<=14;++s)for(auto a:one.table[s])for(auto b:two.table[s]){
        if(a.sum+b.sum>0 || (b.cap<<(14-s))<353-r)continue;
        ++tests;
        assert(s<=11);
        verify(s,r,t,a,b);
    }
}
}
int main(){
    for(int i=0;i<15;++i){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;++j)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    }
    map<int,Order> a,b;
    Order* x=nullptr;
    string word;
    int lines=0;
    while(cin>>word){
        if(word=="first"||word=="second"){
            int e;cin>>e;
            auto& d=word=="first"?a:b;
            assert(!d.count(e));
            x=&d[e];
            cin>>x->global;
        }else{
            ++lines;
            int s=stoi(word);
            Entry v{};
            cin>>v.cap>>v.sum>>v.score;
            assert(x&&4<=s&&s<=14&&0<v.cap&&v.cap<=(1<<(s+1)));
            x->table[s].push_back(v);
        }
        assert(cin.good());
    }
    assert(lines==3430&&a.size()==6&&b.size()==9);
    for(int i=5;i<=10;++i)for(int j=3;j<=11;++j)
        if((i<=7&&j<=10)||(i==5&&j==11)||(i>7&&2*j>=i&&i+j<=16))
            compare(i,j,a.at(i),b.at(j));
    assert(rounds==35&&tests==31756);
    cout<<rounds<<" loss pairs, "<<tests<<" profile pairs, "<<active
        <<" row counts after initial tests, no survivors\n";
}
