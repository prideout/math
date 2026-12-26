"""Monodromy of a fibered 3-manifold with b_1 = 1, as a sequence of flips.

Used by list_extensions.py. Looks for an ideal triangulation that is stacked up in layers over the fiber: a taut structure
with an integer class in H^1 that is positive on every directed cycle of the dual graph. Then each tetrahedron is one flip of
a triangulation of the punctured fiber. The combinatorics is exact, and flipper can rebuild the mapping torus as a check.
"""
from fractions import Fraction
from math import gcd
PI=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
ED=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
class Tri:
    def __init__(s,M):
        d=M._get_tetrahedra_gluing_data(); s.n=len(d); s.nb=[x[0] for x in d]; s.pm=[x[1] for x in d]
        s.cls={}; s.walks=[]          # directed edge corner (t,a,b) -> (class, sign)
        for t in range(s.n):
            for a,b in ED:
                if (t,a,b) in s.cls: continue
                k=len(s.walks); walk=[]; c,e=[x for x in range(4) if x not in (a,b)]
                T,A,B,C,D=t,a,b,c,e      # enter through face C (opposite C), leave through face D
                while True:
                    s.cls[T,A,B]=(k,1); s.cls[T,B,A]=(k,-1); walk.append((T,A,B,C,D))
                    p=s.pm[T][D]; T2=s.nb[T][D]; T,A,B,C,D=T2,p[A],p[B],p[D],p[C]
                    if (T,A,B,C,D)==(t,a,b,c,e): break
                s.walks.append(walk)
        s.corner={}
        for k,w in enumerate(s.walks):
            for (T,A,B,C,D) in w: s.corner[T,frozenset((A,B))]=k
    def tauts(s,limit=2000):
        """Choices of a pair of opposite angle-pi edges in each tetrahedron, with two pi's at each edge."""
        left=[len(w) for w in s.walks]; pis=[0]*len(s.walks); out=[]
        inc=[[[s.corner[t,frozenset(e)] for e in PI[q]] for q in range(3)] for t in range(s.n)]
        allc=[[s.corner[t,frozenset(e)] for e in ED] for t in range(s.n)]; ch=[None]*s.n
        def go(i):
            if len(out)>=limit: return
            if i==s.n: out.append(tuple(ch)); return
            for q in range(3):
                for k in allc[i]: left[k]-=1
                for k in inc[i][q]: pis[k]+=1
                if all(pis[k]<=2 and pis[k]+left[k]>=2 for k in allc[i]): ch[i]=q; go(i+1)
                for k in allc[i]: left[k]+=1
                for k in inc[i][q]: pis[k]-=1
        go(0); return out
    def coorient(s,ch):
        """Bottom edge of each tetrahedron, or None. Faces opposite the vertices of the top edge are at the bottom."""
        bot=[None]*s.n; bot[0]=PI[ch[0]][0]; todo=[0]
        low=lambda t: [v for v in range(4) if v not in bot[t]]
        while todo:
            t=todo.pop(); L=low(t)
            for f in range(4):
                u=s.nb[t][f]; g=s.pm[t][f][f]; need_low=f not in L     # top face of t is a bottom face of u
                e=next(e for e in PI[ch[u]] if (g not in e)==need_low)
                if bot[u] is None: bot[u]=e; todo.append(u)
                elif bot[u]!=e: return None
        return bot
    def cocycle(s,bot):
        """Integer class generating H^1, on faces directed upwards: key (t,f) with f a top face of t."""
        top=[(t,f) for t in range(s.n) for f in bot[t]]; idx={x:i for i,x in enumerate(top)}
        up=lambda t,f: (idx[t,f],1) if f in bot[t] else (idx[s.nb[t][f],s.pm[t][f][f]],-1)
        rows=[]
        for w in s.walks:
            r=[0]*len(top)
            for (T,A,B,C,D) in w: i,e=up(T,D); r[i]+=e
            rows.append(r)
        seen={0}; todo=[0]                # spanning tree
        while todo:
            t=todo.pop()
            for f in range(4):
                u=s.nb[t][f]
                if u not in seen: seen.add(u); todo.append(u); r=[0]*len(top); r[up(t,f)[0]]=1; rows.append(r)
        A=[[Fraction(x) for x in r] for r in rows]; piv=[]; r=0
        for c in range(len(top)):
            p=next((i for i in range(r,len(A)) if A[i][c]),None)
            if p is None: continue
            A[r],A[p]=A[p],A[r]; q=A[r][c]; A[r]=[x/q for x in A[r]]
            for i in range(len(A)):
                if i!=r and A[i][c]: m=A[i][c]; A[i]=[x-m*y for x,y in zip(A[i],A[r])]
            piv.append(c); r+=1
        free=[c for c in range(len(top)) if c not in piv]
        if len(free)!=1: raise ValueError('b_1 != 1')
        v=[Fraction(0)]*len(top); v[free[0]]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-A[i][free[0]]
        l=1
        for x in v: l=l*x.denominator//gcd(l,x.denominator)
        v=[int(x*l) for x in v]; g=0
        for x in v: g=gcd(g,x)
        return top,up,[x//g for x in v]
    def potential(s,top,c):
        """n_T with n_A + c(f) - n_B >= 0, if every directed cycle has positive c."""
        N=s.n+1; E=[(t,s.nb[t][f],c[i]) for i,(t,f) in enumerate(top)]
        d=[0]*s.n
        for _ in range(s.n+1):
            ch=False
            for a,b,w in E:
                if d[a]+N*w-1<d[b]: d[b]=d[a]+N*w-1; ch=True
            if not ch: break
        else: return None
        d=[0]*s.n
        for _ in range(s.n+1):
            for a,b,w in E:
                if d[a]+w<d[b]: d[b]=d[a]+w
        assert all(d[a]+w-d[b]>=0 for a,b,w in E); return d
    def layered(s,limit=2000):
        for ch in s.tauts(limit):
            bot=s.coorient(ch)
            if bot is None: continue
            top,up,c=s.cocycle(bot)
            for sg in (1,-1):
                cc=[sg*x for x in c]; n=s.potential(top,cc)
                if n is not None: return bot,top,up,cc,n
        return None

def monodromy(s,data):
    """flipper encoding of the monodromy on the punctured fiber."""
    import flipper
    bot,top,up,c,n=data
    off={}                                  # offset of each edge corner: edge e of the lift T_k is (class, k+off)
    for k,w in enumerate(s.walks):
        o=0
        for (T,A,B,C,D) in w:
            assert off.setdefault((T,frozenset((A,B))),-o)==-o
            i,e=up(T,D); o+=e*c[i]
        assert o==0
    def edge(T,k,a,b): cl,sg=s.cls[T,a,b]; return (cl,k+off[T,frozenset((a,b))]),sg
    EVEN={(0,1,2,3),(0,2,3,1),(0,3,1,2),(1,0,3,2),(1,2,0,3),(1,3,2,0),(2,0,1,3),(2,1,3,0),(2,3,0,1),(3,0,2,1),(3,1,0,2),(3,2,1,0)}
    def tri(T,k,f):                          # boundary of the face opposite f, seen from above
        a,b,d=[v for v in range(4) if v!=f]
        if ((f,a,b,d) in EVEN)!=(f in bot[T]): b,d=d,b
        return [edge(T,k,a,b),edge(T,k,b,d),edge(T,k,d,a)]
    lev=list(n); surf=[]
    for i,(A,f) in enumerate(top):           # lifts f_k with A_k below the surface, B above
        B=s.nb[A][f]
        for k in range(n[B]-c[i],n[A]): surf.append(tri(A,k,f))
    edges=sorted({e for t in surf for e,_ in t}); slot={e:j for j,e in enumerate(edges)}; sign={e:1 for e in edges}
    lab=lambda e,sg: slot[e] if sg*sign[e]>0 else ~slot[e]
    canon=lambda ts: {min(tuple(t[i:]+t[:i]) for i in range(3)) for t in ts}
    start=[[lab(e,g) for e,g in t] for t in surf]
    T0=flipper.create_triangulation([tuple(t) for t in start]); cur=T0; flips=[]
    want=lambda: canon([[lab(e,g) for e,g in t] for t in surf]); have=lambda T: canon([list(t.labels) for t in T])
    first=dict(slot),dict(sign); done=[False]*s.n
    key=lambda t: min(tuple(t[i:]+t[:i]) for i in range(3))
    while not all(done):
        for T in range(s.n):
            if done[T]: continue
            lows=[f for f in range(4) if f not in bot[T]]; F=[key(tri(T,lev[T],f)) for f in lows]
            S=[key(t) for t in surf]
            if all(x in S for x in F): break
        else: raise RuntimeError('stuck')
        for x in F: S.remove(x)
        surf=[list(x) for x in S]+[tri(T,lev[T],f) for f in bot[T]]
        a,b=bot[T]; p,q=lows; old,_=edge(T,lev[T],a,b); new,_=edge(T,lev[T],p,q)
        j=slot.pop(old); sign.pop(old); slot[new]=j; flips.append(j); cur=cur.flip_edge(j)
        for g in (1,-1):
            sign[new]=g
            if want()==have(cur): break
        else: raise RuntimeError('flip mismatch')
        done[T]=True; lev[T]+=1
    rel={}
    for (cl,k),j in first[0].items():
        e=(cl,k+1); rel[slot[e]]=j if sign[e]*first[1][(cl,k)]>0 else ~j
    return T0,T0.encode([rel]+flips[::-1])

def find(M,tries=200,maxtet=20,seconds=50):
    import time; t0=time.time(); N=M.copy(); k=0
    while time.time()-t0<seconds and k<tries:
        k+=1
        if N.num_tetrahedra()<=maxtet:
            s=Tri(N); d=s.layered()
            if d: return N.copy(),s,d,k
        N.randomize()
    return None
