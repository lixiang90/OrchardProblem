// Exhaustive combinatorial search for candidate projection orders on 20 points.
// The program is independent of Lean. See Search/README.md for the reductions.
// Build with a C++20 compiler, e.g. clang++ -std=c++20 -O3 -pthread Enumerate.cpp.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {
using Key = std::uint64_t;
static_assert(std::numeric_limits<unsigned>::digits >= 24);
static_assert('q'-'a' == 16 && 'P'-'A' == 15);
using Words = std::unordered_multimap<Key, std::string>;

// Column indices 0..8 each occur twice. Stable ordering within a column
// recovers the labels 0..17 uniquely. Bit i indicates a rise at positions
// (i,i+1), indexed from zero. The score checks bits 0,2,...,16.
constexpr unsigned odd_gaps = 0x15555;
struct Row {
    int left, gap; // number of pairs before and between the two singletons
    std::array<int,18> reverse; // reverse groups, preserving order in each pair
    unsigned required;
};
std::vector<Row> rows;
std::array<unsigned,1<<17> options;
bool singles;
int first_d, first_q, second_d;
Words endpoints;

void prepare() {
    for(int g=0;g<=(singles?2:0);++g) {
        for(int u=0;u<=(singles?8-g:0);++u) {
            Row r{u,g,{},0};
            for(int i=0; i<18;) {
                if(singles && (i==2*u || i==2*u+2*g+1)) {
                    r.reverse[17-i]=i;
                    ++i;
                } else {
                    r.reverse[16-i]=i;
                    r.reverse[17-i]=i+1;
                    r.required|=1u<<i;
                    i+=2;
                }
            }
            for(unsigned mask=r.required; mask<options.size(); mask=(mask+1)|r.required)
                options[mask]|=1u<<rows.size();
            rows.push_back(r);
        }
    }
}

struct State {
    std::array<int,18> a{}, mate{};
    // For the case without a clean edge, keep a lower bound on the number
    // of vertices of final ordinary degree >= 3, excluding the two axes.
    unsigned used=0, repeated=0, isolated=0;
    // At most 144 inversions, at most ten ordinary steps. All other
    // steps consume at least three inversions. Thus depth <= 54.
    char word[64]{};
    State(){ for(int i=0;i<18;++i) a[i]=i; }
    // The largest key is below 32 * 9^18 < 2^63.
    Key key(const Row& row,bool first) const {
        Key k=0;
        for(int j=0;j<18;++j) k=9*k+a[first?j:row.reverse[j]]/2;
        int u=first || !singles ? row.left : 8-row.gap-row.left;
        return 32*k + 9*row.gap + u;
    }
};
struct Work {State s; int prev,d,q,len; unsigned mask;};
std::vector<Work> tasks;
std::atomic<std::size_t> next{0};
struct Search {
    State st;
    int min_score=singles?6:9;
    std::uint64_t visited=0, final=0,hits=0;
    std::vector<std::string> result;
    template<bool First>
    void accept(int len,unsigned mask) {
        unsigned possible=options[mask];
        while(possible) {
            const Row& row=rows[std::countr_zero(possible)];
            possible&=possible-1;
            if(singles) {
                unsigned bit1=1u<<st.a[2*row.left], bit2=1u<<st.a[2*(row.left+row.gap)+1];
                if(st.used&(bit1|bit2))continue;
            }
            ++final;
            Key k=st.key(row,First);
            if constexpr(First) {
                endpoints.emplace(k,std::string(st.word,len));
            } else {
                const auto& table=endpoints;
                auto [l,r]=table.equal_range(k);
                for(auto it=l;it!=r;++it) {
                    ++hits;
                    result.push_back(std::to_string(k)+" "+it->second+" "+std::string(st.word,len));
                }
            }
        }
    }

    // A step reverses a strictly increasing interval. All interior rises
    // disappear. Only the two neighbouring gaps can acquire new rises.
    unsigned flipped(unsigned mask,int j,int end) const {
        unsigned inside=((1u<<end)-(1u<<j));
        mask&=~inside;
        const auto& a=st.a;
        if(j>0 && a[j-1]/2<a[end]/2)mask|=1u<<(j-1);
        if(end<17 && a[j]/2<a[end+1]/2)mask|=1u<<end;
        return mask;
    }

    template<bool First,bool Split,bool Track>
    void go(int prev,int d,int q,int len,unsigned mask) {
        ++visited;
#ifdef SAMPLE_CHECKS
        // Compare the incremental state against direct reconstruction.
        if (len <= 4 || (visited & 0x3ffffu) == 0) {
            unsigned direct=0;
            for(int k=0;k<17;++k)
                if(st.a[k]/2 < st.a[k+1]/2)direct |= 1u<<k;
            if(direct!=mask)throw std::logic_error("rise mask mismatch");
            if constexpr(Track) {
                State copy;
                int degree[18]{}, partner[18]{};
                for(int k=0;k<len;++k) {
                    int pos=st.word[k];
                    bool pair=pos>='a';
                    int j=pos-(pair?'a':'A');
                    if(pair) {
                        int x=copy.a[j],y=copy.a[j+1];
                        degree[x]++;degree[y]++;
                        partner[x]=y;partner[y]=x;
                    }
                    std::swap(copy.a[j],copy.a[j+(pair?1:2)]);
                }
                unsigned u=0,r=0,i=0;
                for(int k=0;k<18;++k) {
                    if(degree[k])u|=1u<<k;
                    if(degree[k]>=2)r|=1u<<k;
                    if(degree[k]==1 && degree[partner[k]]==1)i|=1u<<k;
                }
                if(st.a!=copy.a || st.used!=u || st.repeated!=r || st.isolated!=i)
                    throw std::logic_error("ordinary graph mismatch");
            }
        }
#endif
        if(std::popcount(mask&odd_gaps)+2*d+q<min_score)return;
        if constexpr(Split) {
            if(len==6) {
                tasks.push_back({st,prev,d,q,len,mask});
                return;
            }
        }
        if(d+q==0 && options[mask])accept<First>(len,mask);
        auto& a=st.a;
        // Choose the lexicographically first representative up to commuting
        // disjoint consecutive steps. Intervals wholly to the left are skipped.
        unsigned starts=mask & (~0u<<std::max(0,prev-2-q));
        while(starts) {
            int j=std::countr_zero(starts);
            starts&=starts-1;
            if(d && j+1>=prev) {
                unsigned u=st.used,r=st.repeated,i=st.isolated;
                if constexpr(Track) {
                    int x=a[j],y=a[j+1];
                    unsigned b=(1u<<x)|(1u<<y);
                    if(i>>x&1) i&=~(1u<<st.mate[x]);
                    if(i>>y&1) i&=~(1u<<st.mate[y]);
                    i&=~b;
                    if(!(u&b)){i|=b; st.mate[x]=y; st.mate[y]=x;}
                    r|=b&u;
                    u|=b;
                }
                if(!Track || 2*std::popcount(r)+std::popcount(i)<=10){
                    std::swap(st.used,u);std::swap(st.repeated,r);std::swap(st.isolated,i);
                    st.word[len]=char('a'+j);
                    auto m=flipped(mask,j,j+1);
                    std::swap(a[j],a[j+1]);
                    go<First,Split,Track>(j,d-1,q,len+1,m);
                    std::swap(a[j],a[j+1]);
                    std::swap(st.used,u);std::swap(st.repeated,r);std::swap(st.isolated,i);
                }
            }
            if(!(mask>>(j+1)&1))continue;
            if(j+2>=prev) {
                st.word[len]=char('A'+j);
                auto m=flipped(mask,j,j+2);
                std::swap(a[j],a[j+2]);
                go<First,Split,Track>(j,d,q,len+1,m);
                std::swap(a[j],a[j+2]);
            }
            if(q && (mask>>(j+2)&1)) {
                // Quadruples occur only in the case whose two endpoint
                // sets turn out disjoint. The code for position j is ASCII 48+j.
                st.word[len]=char('0'+j);
                auto m=flipped(mask,j,j+3);
                std::swap(a[j],a[j+3]);std::swap(a[j+1],a[j+2]);
                go<First,Split,Track>(j,d,q-1,len+1,m);
                std::swap(a[j],a[j+3]);std::swap(a[j+1],a[j+2]);
            }
        }
    }
};
template<bool Track>
void run(unsigned threads){
    prepare();
    Search a,b;
    a.go<true,false,Track>(0,first_d,first_q,0,0xaaaa);
    std::cerr<<"first nodes="<<a.visited<<" ends="<<a.final<<std::endl;
    b.go<false,true,Track>(0,second_d,0,0,0xaaaa);
    std::vector<Search> workers(threads);
    std::vector<std::thread> pool;
    for(unsigned t=0;t<threads;++t) pool.emplace_back([t,&workers]{
        auto& w=workers[t];
        while(true){
            std::size_t i=next.fetch_add(1);
            if(i>=tasks.size())break;
            const auto& v=tasks[i];
            w.st=v.s;
            w.go<false,false,Track>(v.prev,v.d,v.q,v.len,v.mask);
        }
    });
    for(auto& t:pool)t.join();
    for(auto& w:workers){
        b.visited+=w.visited;
        b.final+=w.final;
        b.hits+=w.hits;
        for(auto& line:w.result)b.result.push_back(std::move(line));
    }
    std::sort(b.result.begin(),b.result.end());
    for(const auto& line:b.result) std::cout<<line<<'\n';
    std::cerr<<"second nodes="<<b.visited-tasks.size()<<" ends="<<b.final<<" matches="<<b.hits<<std::endl;
}
}
int main(int argc,char** argv){
    if(argc<2 || argc>3){std::cerr<<"Usage: Enumerate case [threads]\n";return 1;}
    const std::string mode=argv[1];
    if(mode=="quad"){first_d=4;first_q=1;second_d=5;}
    else if(mode=="59a"){first_d=5;second_d=7;}
    else if(mode=="59b"){first_d=6;second_d=6;}
    else if(mode=="58a"){first_d=5;second_d=10;}
    else if(mode=="58b"){first_d=6;second_d=9;}
    else if(mode=="58c"){first_d=7;second_d=8;}
    else if(mode.size()==2 && mode[0]=='s' && mode[1]>='3' && mode[1]<='6'){
        singles=true;first_d=mode[1]-'0';second_d=13-first_d;
    } else {std::cerr<<"Unknown case\n";return 1;}
    int threads=argc==3?std::atoi(argv[2]):1;
    if(threads<1 || threads>64)return 1;
    if(singles)run<true>(threads);
    else run<false>(threads);
    return std::cout.good()?0:1;
}
