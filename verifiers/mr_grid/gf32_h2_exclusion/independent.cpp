// Second implementation. Certify orbit coverage, then abandon all minimum-orbit
// rules on later columns. Test directly in PG(1,q) with direction bit sets.
// Build with -O3 -march=native -fopenmp -std=c++17.
#include <array>
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <fstream>
using namespace std;
using Mask=uint64_t;
using P=array<int,3>;
template<int D,int MOD> struct Checker{
    enum {q=1<<D, L=q*q,N=L*L,I=1+q*L};
    using Col=int;
    vector<Mask> masks=vector<Mask>(N);
    vector<P> coeff=vector<P>(N);
    array<Mask,L> line{};
    int product[q][q]{};
    vector<int> possible;
    int low(int z)const{return z%L;}
    int high(int z)const{return z/L;}
    int cp(int x,int y)const{return product[x%q][y/q]^product[x/q][y%q];}
    int smul(int x,int y)const{return product[x][y%q]+product[x][y/q]*q;}
    Checker(){
        for(int i=0;i<q;i++)for(int j=0;j<q;j++){
            int p=0;
            for(int a=0;a<D;a++)if(i&(1<<a))p^=j<<a;
            for(int a=D-1;a>=0;--a)if((p>>a)&q)p^=MOD<<a;
            product[i][j]=p;
        }
        int count=0;
        for(int x=1;x<L;x++)if(!line[x]){
            for(int i=1;i<q;i++)line[smul(i,x)]=Mask(1)<<count;
            count++;
        }
        assert(count==q+1);
        for(int m=0;m<N;m++){
            coeff[m]={low(m),high(m),low(m)^high(m)};
            if(cp(low(m),high(m)))for(int x:coeff[m])masks[m]|=line[x];
        }
        for(int t=0;t<N;++t)if(tri(0,I,t))possible.push_back(t);
    }
    bool tri(int u,int v,int w)const{
        return __builtin_popcountll(masks[u^v]|masks[u^w]|masks[v^w])==9;
    }
    int expanded(int s,int t,int col)const{
        int a=cp(s,t);
        int r=1;
        assert(a);
        while(product[a][r]!=1){r++;assert(r<q);}
        auto coords=[&](int x){return product[cp(x,t)][r]+q*product[cp(s,x)][r];};
        return coords(low(col))+L*coords(high(col));
    }
    int automorphism(int x)const{
        int r=0;
        for(int i=0;i<4;++i){
            r+=(product[x%q][x%q]<<(D*i));
            x/=q;
        }
        return r;
    }
    void cover(const vector<int>& roots)const{
        vector<uint8_t> seen(N);
        for(int x:roots){
            int v[3]={0,I,x};
            for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
                auto s=coeff[v[a]^v[b]],u=coeff[v[a]^v[3-a-b]];
                for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
                    int t=expanded(s[i],s[j],u[i]+L*u[j]);
                    for(int e=0;e<D;e++){seen[t]=1;t=automorphism(t);}
                }
            }
        }
        for(int t:possible)assert(seen[t]);
        assert(count(seen.begin(),seen.end(),1)==int(possible.size()));
    }
    bool disjoint(int x,int y)const{
        Mask common=masks[x]&masks[y];
        if(!common)return true;
        for(int j=0;j<3;j++)common&=~(line[coeff[x][j]]&line[coeff[y][j]]);
        return !common;
    }
    bool four(int a,int b,int c,int d)const{
        if(!disjoint(a^b,c^d)||!disjoint(a^c,b^d)||!disjoint(a^d,b^c))return false;
        // All 24 ordered triples from four positions. Each direction must
        // miss the three colour-specific lines to the remaining position.
        P v[]={coeff[a],coeff[b],coeff[c],coeff[d]};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(j!=i){
            for(int k=0;k<4;k++)if(k!=i&&k!=j){
                int t=6-i-j-k;
                int u=v[i][0],w=v[j][1],z=v[k][2];
                if(line[u^w^z]&(line[u^v[t][0]]|line[w^v[t][1]]|line[z^v[t][2]]))return false;
            }
        }
        return true;
    }
    array<uint64_t,4> explore(int root)const{
        vector<int> valid;
        if(!root)valid=possible;
        else for(int x:possible)
            if(tri(0,root,x)&&tri(I,root,x)&&four(0,I,root,x))valid.push_back(x);
        vector<vector<int>> adj(valid.size());
        uint64_t count=0,triangles=0,quads=0;
        for(size_t i=0;i<valid.size();i++)for(size_t j=i+1;j<valid.size();j++){
            int v=valid[i],w=valid[j];
            if(!tri(0,v,w)||!tri(I,v,w)||(root&&!tri(root,v,w)))continue;
            if(!four(0,I,v,w)||(root&&(!four(0,root,v,w)||!four(I,root,v,w))))continue;
            adj[i].push_back(j);
            count++;
        }
        for(auto& next:adj)for(int b:next)for(int c:adj[b]){
            if(!binary_search(next.begin(),next.end(),c))continue;
            triangles++;
            for(int d:adj[c])
                if(binary_search(next.begin(),next.end(),d)&&binary_search(adj[b].begin(),adj[b].end(),d))quads++;
        }
        if constexpr(D==3)assert(!count);
        assert(!quads);
        return {valid.size(),count,triangles,quads};
    }
    void run(const char* path)const{
        ifstream f(path);assert(f);
        vector<int> roots;int t,n,e;char h;
        while(f>>h>>t>>n>>e){
            assert(h=='g');roots.push_back(t);
            for(int j=0;j<e;j++){int a,b;f>>a>>b;assert(a<b);}
        }
        if constexpr(D==5)cover(roots);else assert(roots.size()==1 && roots[0]==0);
        vector<array<uint64_t,4>> reports(roots.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for(int i=0;i<int(roots.size());i++)reports[i]=explore(roots[i]);
        uint64_t totals[4]{};
        for(const auto& r:reports)for(int i=0;i<4;i++)totals[i]+=r[i];
        cout<<"{\"q\":"<<q<<",\"ordered\":"<<possible.size()<<",\"roots\":"<<roots.size()
            <<",\"vertices\":"<<totals[0]<<",\"edges\":"<<totals[1]<<",\"triangles\":"<<totals[2]
            <<",\"four_cliques\":"<<totals[3]<<"}"<<flush;
    }
};
int main(){
    // Prerequisite: decompress edges{3,4,5}.txt.gz into the working directory first
    // (e.g., `gzip -dk edges3.txt.gz edges4.txt.gz edges5.txt.gz`).
    cout<<"[";
    Checker<3,11>().run("edges3.txt"); cout<<",\n";
    Checker<4,19>().run("edges4.txt"); cout<<",\n";
    Checker<5,37>().run("edges5.txt"); cout<<"]\n";
}
