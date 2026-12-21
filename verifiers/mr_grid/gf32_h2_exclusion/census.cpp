// Geometric search for arbitrary two global checks modulo local sums.
// Encode a column by M=[A B], two vectors in F_q^2. The three row pairs
// have coefficients A, B, A+B. Fix the first two columns to 0 and I.
// g++ -std=c++17 -O3 -march=native -fopenmp census.cpp -o census
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint32_t;
using Count=uint64_t;
template<int d, U polynomial> struct Field{
    static constexpr U Q=1<<d, L=Q*Q, N=L*L, U1=1, U2=Q, I=U1+(U2<<2*d);
    U times[Q][Q], dir[L], recip[Q], square[L];
    vector<U> inv,rep,seeds,all;
    U vec(U x,U y)const {return x|(y<<d);}
    U mat(U a,U b)const {return a|(b<<2*d);}
    U x(U v)const{return v&(Q-1);}
    U y(U v)const{return v>>d;}
    U a(U m)const{return m&(L-1);}
    U b(U m)const{return m>>2*d;}
    U scale(U v,U f)const{return vec(times[x(v)][f],times[y(v)][f]);}
    U det(U m)const{return times[x(a(m))][y(b(m))]^times[y(a(m))][x(b(m))];}
    U act(U m,U v)const{return scale(a(m),x(v))^scale(b(m),y(v));}
    U prod(U m,U n)const{return mat(act(m,a(n)),act(m,b(n)));}
    U norm(U r,U s,U t)const{return prod(inv[r^s],r^t);}
    U sq(U m)const{return mat(square[a(m)],square[b(m)]);}
    array<U,3> pts(U m)const{return {a(m),b(m),a(m)^b(m)};}
    Field():inv(N),rep(N){
        for(U i=0;i<Q;i++)for(U j=0;j<Q;j++){
            U z=0,v=i;
            for(U w=j;w;w>>=1){
                if(w&1)z^=v;
                v<<=1;
                if(v&Q)v^=polynomial;
            }
            times[i][j]=z;
            if(z==1)recip[i]=j;
        }
        for(U i=1;i<Q;i++)assert(times[i][recip[i]]==1);
        for(U v=0;v<L;v++){
            dir[v]=v?(x(v)?times[y(v)][recip[x(v)]]:Q):Q+1;
            square[v]=vec(times[x(v)][x(v)],times[y(v)][y(v)]);
        }
        for(U m=1;m<N;m++){
            U z=det(m);if(!z)continue;
            U u=vec(y(b(m)),y(a(m))),v=vec(x(b(m)),x(a(m)));
            inv[m]=mat(scale(u,recip[z]),scale(v,recip[z]));
            assert(prod(m,inv[m])==I);
        }
        for(U t=1;t<N;t++){
            if(rep[t]){all.push_back(t);continue;}
            if(!triangle(t))continue;
            seeds.push_back(t);all.push_back(t);
            // Orbit under permutations of row pairs, the ordered column triple,
            // and the field automorphisms. The lowest integer names the orbit.
            U row[3]={U1,U2,U1^U2};
            for(U l:row)for(U r:row)if(l!=r){
                U p=mat(l,r);
                U cols[3]={0,I,prod(prod(inv[p],t),p)};
                for(U i:cols)for(U j:cols)if(i!=j){
                    U u=norm(i,j,I^cols[2]^i^j);
                    for(int k=0;k<d;k++){
                        assert(t<=u && (rep[u]==0 || rep[u]==t));
                        rep[u]=t;
                        u=sq(u);
                    }
                }
            }
        }
        cerr<<"q="<<Q<<" ordered extensions "<<all.size()<<" triangle classes "<<seeds.size()<<'\n';
    }
    bool triangle(U t)const {
        if(!inv[t]||!inv[t^I])return false;
        U h[9],i=0;
        for(U m:{I,t,t^I})for(U v:pts(m)){
            U s=dir[v];
            for(U k=0;k<i;k++)if(h[k]==s)return false;
            h[i++]=s;
        }
        return true;
    }
    bool tetra(U i,U j,U k,U l)const{
        // Check every partition into two disjoint pairs. Cross-pair squares
        // (2,2,0) and thetas (2,1,1) are the only remaining four-column cores.
        return split(i,j,k,l)&&split(i,k,j,l)&&split(i,l,j,k);
    }
    bool split(U i,U j,U k,U l)const {
        auto u=pts(i^j),v=pts(k^l);
        for(int s=0;s<3;s++)for(int t=0;t<3;t++)
            if(s!=t && dir[u[s]]==dir[v[t]])return false;
        auto w=pts(i^k);
        // A_i+B_k+C_l = A_(i+k)+C_(k+l), etc. In the reverse direction
        // A_k+B_i+C_j = A_(i+k)+C_(i+j).
        for(int s=0;s<3;s++)for(int t=0;t<3;t++)if(s!=t){
            if(dir[u[s]]==dir[w[s]^v[t]] || dir[v[s]]==dir[w[s]^u[t]])return false;
        }
        return true;
    }
    bool insert(const vector<U>& old,U t,U base)const{
        for(size_t i=0;i<old.size();i++)
            for(size_t j=0;j<i;j++)if(rep[norm(old[i],old[j],t)]<base)return false;
        for(size_t i=0;i<old.size();i++)
            for(size_t j=0;j<i;j++)for(size_t k=0;k<j;k++)
                if(!tetra(old[i],old[j],old[k],t))return false;
        return true;
    }
    vector<U> options(U t,bool commute=false)const{
        vector<U> next;
        auto test=[&](U z){
            if(rep[z]<t || rep[prod(inv[t],z)]<t ||
              rep[prod(inv[t^I],z^I)]<t)return;
            if(tetra(0,I,t,z))next.push_back(z);
        };
        if(commute){
            for(U s=0;s<Q;s++)for(U u=1;u<Q;u++){
                U z=mat(scale(a(t),u)^vec(s,0),scale(b(t),u)^vec(0,s));
                assert(prod(t,z)==prod(z,t));
                test(z);
            }
            sort(next.begin(),next.end());
        } else {
            for(U z:all)test(z);
        }
        return next;
    }
    void graph(bool direct){
        // q=8 and 16 work above the fixed pair, without a third-column
        // symmetry reduction. q=32 uses the minimum triangle orbit.
        // An extension must be a clique. Isolated vertices cannot take
        // part in a clique of size >=2, so only output edges.
        size_t branches=direct?1:seeds.size();
        vector<vector<pair<U,U>>> edges(branches);
        vector<Count> order(branches);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for(size_t p=0;p<branches;p++){
            U root=direct?0:seeds[p];
            vector<U> base={0,I};
            if(!direct)base.push_back(root);
            vector<U> cand=direct?all:options(root);
            order[p]=cand.size();
            for(size_t i=0;i<cand.size();++i)for(size_t j=i+1;j<cand.size();++j) {
                U a=cand[i],b=cand[j];
                if(extends(base,a,b,direct?1:root))edges[p].emplace_back(a,b);
            }
        }
        for(size_t p=0;p<branches;p++){
            cout<<"g "<<(direct?0:seeds[p])<<" "<<order[p]<<" "<<edges[p].size()<<"\n";
            for(auto e:edges[p])cout<<e.first<<" "<<e.second<<"\n";
        }
    }
    bool extends(const vector<U>& old,U v,U z,U base)const{
        U m=inv[v^z]; if(!m)return false;
        for(U r:old)if(rep[prod(m,r^v)]<base)return false;
        for(size_t i=0;i<old.size();++i)for(size_t j=0;j<i;++j)
            if(!tetra(v,z,old[i],old[j]))return false;
        return true;
    }
    struct Stats {
        Count nodes[22]{},checks=0;
        int best=0;
        vector<U> witness;
        void visit(const vector<U>& p){
            nodes[p.size()]++;
            if(int(p.size())>best){best=int(p.size());witness=p;}
        }
    };
    bool search(vector<U>& old,const vector<U>& opts,int target,Stats& stats,bool find)const{
        stats.visit(old);
        if(int(old.size())==target)return find;
        int need=target-int(old.size());
        if(need==1){
            if(!opts.empty()){
                old.push_back(opts[0]);
                stats.visit(old);
                old.pop_back();
                stats.nodes[target]+=find?0:opts.size()-1;
                return find;
            }
            return false;
        }
        vector<U> next;
        for(int i=0;i+need<=int(opts.size());i++){
            U v=opts[i];
            next.clear();
            for(size_t j=i+1;j<opts.size();j++){
                stats.checks++;
                if(extends(old,v,opts[j],old[2]))next.push_back(opts[j]);
                if(find&&need==2&&!next.empty())break;
            }
            if(int(next.size())<need-1)continue;
            old.push_back(v);
            if(search(old,next,target,stats,find)){old.pop_back();return true;}
            old.pop_back();
        }
        return false;
    }
    void run(int target,size_t start,size_t stop,bool find){
        if(target==0){graph(Q<=16);return;}
        bool commute=target<0;
        if(commute)target=-target;
        stop=min(stop,seeds.size());
        assert(start<stop && target>=3 && target<=20);
        vector<Stats> stats(stop-start);
        vector<U> sizes(stop-start);
        int found=0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for(size_t index=start;index<stop;index++){
            int done;
#ifdef _OPENMP
#pragma omp atomic read
#endif
            done=found;
            if(find && done)continue;
            U t=seeds[index];
            auto& s=stats[index-start];
            vector<U> p={0,I,t},cand;
            if(target>3)cand=options(t,commute);
            sizes[index-start]=cand.size();
            if(search(p,cand,target,s,find)){
#ifdef _OPENMP
#pragma omp atomic write
#endif
                found=1;
            }
        }
        Count nodes[22]{},checks=0;
        vector<U> win;
        for(const auto& s:stats) {
            if(win.size()<s.witness.size())win=s.witness;
            for(int i=3;i<=target;i++)nodes[i]+=s.nodes[i];
            checks+=s.checks;
        }
        cout<<"{\"q\":"<<Q<<",\"poly\":"<<polynomial<<",\"target\":"<<target
            <<",\"commuting\":"<<(commute?"true":"false")
            <<",\"first\":"<<start<<",\"stop\":"<<stop<<",\"find\":"<<(find?"true":"false")
            <<",\"ordered_triangles\":"<<all.size()<<",\"classes\":"<<seeds.size()
            <<",\"fourth\":"<<accumulate(sizes.begin(),sizes.end(),Count(0))
            <<",\"max_fourth\":"<<*max_element(sizes.begin(),sizes.end())<<",\"checks\":"<<checks
            <<",\"nodes\":[";
        for(int i=3;i<=target;i++)cout<<(i>3?",":"")<<nodes[i];
        cout<<"],\"witness\":[";
        for(size_t j=0;j<win.size();j++){
            auto m=win[j];
            cout<<(j?",":"")<<"["<<x(a(m))<<","<<y(a(m))<<","<<x(b(m))<<","<<y(b(m))<<"]";
        }
        cout<<"]}\n"<<flush;
    }
};
int main(int argc,char **argv){
    if(argc<3)return 2;
    int d=atoi(argv[1]),n=atoi(argv[2]);
    size_t a=argc>=4?atoll(argv[3]):0,z=argc>=5?atoll(argv[4]):1000000;
    bool first=argc>=6 && atoi(argv[5]);
    switch(d){
        case 3:Field<3,0xb>().run(n,a,z,first);break;
        case 4:Field<4,0x13>().run(n,a,z,first);break;
        case 5:Field<5,0x25>().run(n,a,z,first);break;
        case 6:Field<6,0x43>().run(n,a,z,first);break;
        default:return 2;
    }
}
