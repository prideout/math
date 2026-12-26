#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["snappy>=3.3", "flipper", "regina", "numpy", "sympy", "database-knotinfo"]
# ///
"""List all handlebodies over which the closed monodromy of a fibered knot extends.

usage: uv run list_extensions.py [--new] [8_9] [10_75] [18nh_00000601]      (all three knots by default, a few minutes)

The layered triangulations of the three knots are stored below, and checked on every run. With --new, the script looks for
other ones at random, which gives an independent run.

Supports workbook/fibered-extension-finiteness.md. The knot must satisfy Theorem 1 there, and the invariant foliations of the
closed monodromy must be orientable.

 1. Find the closed monodromy as a sequence of flips (layered_monodromy.py) and its flat structure. If the puncture has only one
    prong, drill another curve from the 0-surgery.
 2. Compute eps and M such that every segment of length eps in one direction meets every segment of length M in the other.
    MARGIN enlarges both, which is not necessary.
 3. List the candidate curves of Lemma 5: simple loops made of two separatrices of equal length < eps, and of two pieces of
    total length < 2M. Every invariant handlebody has a disk bounded by one of them.
 4. For each candidate, test whether the quotient of the surface group by its orbit is free of rank g. This is exact, and then
    the kernel belongs to an invariant handlebody. The other candidates go through the growing step.
 5. For 8_9 and 10_75, compare with the one-band ribbon disks found by a search on the diagram. For 18nh_00000601, certify that
    the extension of check_one_band.py is the one on the list, and apply the meridian test to it.

All comparisons of lengths in steps 2 and 3 are exact, in the number field of the dilatation (see Flat). The group theory is
exact as well. SnapPy says that its answer is rigorous when it finds an isometry, and we only use such answers.
"""
import ast
import functools
import heapq
import itertools
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from multiprocessing import Pool

import flipper
import numpy as np
import regina
import snappy
import sympy
from database_knotinfo import link_list
from spherogram.links.bands import core, search

import check_one_band
from layered_monodromy import Tri, find, monodromy

MARGIN = Fraction(5, 4)
LAYERED = {
    "8_9": "iLLMLQcceddfghhhiisvcnqhp",
    "10_75": "pLLMzwzMMAQbceefhijklnmnooohgatatavctaavtxt",
    "18nh_00000601": "mLLLLzPQQccfhijljjkklllnanntxdueumb",
}
TARGET = "18nh_00000601"
PD = [(0,29,1,30),(28,35,29,0),(30,3,31,4),(19,6,20,7),(9,3,10,2),(5,24,6,25),(22,16,23,15),(14,22,15,21),(20,14,21,13),
      (4,17,5,18),(11,8,12,9),(12,32,13,31),(26,33,27,34),(34,27,35,28),(32,8,33,7),(16,24,17,23),(1,11,2,10),(25,19,26,18)]


# ---- Words -------------------------------------------------------------------------------------
# A path is a word of edge crossings. The letter e+1 crosses the edge e from the triangle that contains the label e to the one
# that contains ~e, and -(e+1) goes back.

def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x: o.pop()
        else: o.append(x)
    return o
def cyc(w):
    w=red(w)
    while len(w)>1 and w[0]==-w[-1]: w=w[1:-1]
    return w


# ---- Flat structure and candidates --------------------------------------------------------------

class Flat:
    """Flat structure of a pseudo-Anosov map with orientable foliations, in exact arithmetic.

    All lengths are combinations of the numbers x_e and y_e (the holonomy of the edge e) with integer coefficients. These lie in
    the field of the dilatation. A length is stored as an integer, in units of 2^-BITS. It is a sum of at most TERMS edges, so
    the norm gives a lower bound for its size if it is not zero (see precision). Hence sgn() and sgn2() are exact.
    All holonomies are multiplied by 4, so that midpoints are combinations of edges as well."""
    BITS,TERMS,STEPS=512,2**24,2**20
    unit=2**BITS
    def __init__(s,h):
        s.c=c=h.canonical(); inv=c.inverse(); lx=c.invariant_lamination(); ly=inv.invariant_lamination(); T=lx.triangulation; mu=c.dilatation()
        assert [t.labels for t in T]==[t.labels for t in ly.triangulation]
        s.tri=[tuple(t.labels) for t in T]; s.where={e:(k,i) for k,t in enumerate(s.tri) for i,e in enumerate(t)}
        s.E=len(s.where)//2; s.lam=float(mu); W=[]
        assert mu>1 and all(m(l)(e)==mu*l(e) and l(e)>0 for m,l in ((c,lx),(inv,ly)) for e in s.where)    # the invariant foliations
        s.precision([[l(e) for e in s.where] for l in (lx,ly)])
        for l in (lx,ly):
            w={e:l(e) for e in s.where}; sg=s.signs(w); W.append({e:4*sg[e]*s.fixed(w[e]) for e in w})
        s.hol={e:(W[0][e],W[1][e]) for e in s.where}
        if s.sgn2(s.cross(s.hol[s.tri[0][0]],s.hol[s.tri[0][1]]))<0: s.hol={e:(x,-y) for e,(x,y) in s.hol.items()}
        assert all(s.sgn2(s.cross(s.hol[t[0]],s.hol[t[1]]))>0 for t in s.tri),'edges are not straight'
        s.P=[((0,0),s.hol[t[0]],s.add(s.hol[t[0]],s.hol[t[1]])) for t in s.tri]
        s.scale=math.isqrt(sum(s.cross(s.hol[t[0]],s.hol[t[1]]) for t in s.tri)//2)   # unit of length for area 1, only for printing
        s.vert={}; s.vloops=[]; n=0                                                   # corners (k,i) around each vertex
        for k in range(len(s.tri)):
            for i in range(3):
                if (k,i) in s.vert: continue
                a,j=k,i; loop=[]
                while (a,j) not in s.vert:
                    s.vert[a,j]=(n,len(loop)); e=s.tri[a][j-1]; loop.append((a,j,e)); a,j=s.where[~e]
                s.vloops.append(loop); n+=1
        s.seps=defaultdict(list)                                                      # (vertex, direction) -> corners
        for d in ((1,0),(-1,0),(0,1),(0,-1)):
            for k,t in enumerate(s.tri):
                for i in range(3):
                    if s.sgn(s.cross(s.hol[t[i]],d))>0 and s.sgn(s.cross(d,s.hol[t[i-1]]))<0: s.seps[s.vert[k,i][0],d].append((k,i))
        s.prongs=[2*len(s.seps[v,(1,0)]) for v in range(n)]
        assert sum(p//2-1 for p in s.prongs)==len(s.tri)//2-n, (s.prongs,len(s.tri),n)
        s.genus=(2-(n-s.E+len(s.tri)))//2
    # ---- numbers
    def precision(s,weights):
        """Set up the field and check that BITS is enough. For an integer polynomial value a = p(mu) != 0 of degree g, the product
        of all conjugates of a is a nonzero integer, and each conjugate is bounded because every root of the minimal polynomial has
        absolute value at most R."""
        F=[x.field for w in weights for x in w]; s.poly=[int(a) for a in F[0].coefficients]; g=len(s.poly)-1
        assert s.poly[-1]==1 and all(list(f.coefficients)==list(F[0].coefficients) for f in F)
        R=1+max(map(abs,s.poly[:-1])); D=1; size=0
        for w in weights:
            for x in w:
                q=[Fraction(a) for a in x.coefficients]; assert len(q)<=g
                D=math.lcm(D,*[a.denominator for a in q]); size=max(size,sum(abs(a)*R**i for i,a in enumerate(q)))
        t=sympy.Symbol('t'); p=sympy.Poly(s.poly[::-1],t); assert p.is_irreducible
        # the root: exact bisection in units of 2^-(BITS+64)
        s.fine=s.BITS+64; lo,hi=(int(Fraction(s.lam+z)*2**s.fine) for z in (-1e-9,1e-9)); ev=lambda m:sum(a*m**i*2**(s.fine*(g-i)) for i,a in enumerate(s.poly))
        assert p.count_roots(sympy.Rational(lo,2**s.fine),sympy.Rational(hi,2**s.fine))==1 and (ev(lo)<0)!=(ev(hi)<0); neg=ev(lo)<0
        while hi-lo>1:
            m=(lo+hi)//2
            if (ev(m)<0)==neg: lo=m
            else: hi=m
        s.root=lo; N=4*s.TERMS; one=D**g*(N*size)**(g-1); two=D**(2*g)*(2*(N*size)**2)**(g-1)   # nonzero values are at least 1/one and 1/two
        # Rounding errors are at most err (lengths) and 2 err^2 (products), in units of 2^-BITS. The threshold is 2^-(3 BITS/4).
        big,small=2**(3*s.BITS//4),2**(s.BITS//4); err=N*(size+1); assert max(one,two)*4<big and 8*err*err<small
        s.T1=small; s.T2=small<<s.BITS
    def fixed(s,x):
        """x in units of 2^-BITS, with an error of less than one unit."""
        v,p=Fraction(0),Fraction(1); r=Fraction(s.root,2**s.fine)
        for a in x.coefficients: v+=Fraction(a)*p; p*=r
        v=round(v*2**s.BITS); assert abs(v/2**s.BITS-float(x))<1e-6; return v
    def sgn(s,a): return 0 if -s.T1<a<s.T1 else 1 if a>0 else -1
    def sgn2(s,a): return 0 if -s.T2<a<s.T2 else 1 if a>0 else -1                      # for products of two lengths
    @staticmethod
    def cross(a,b): return a[0]*b[1]-a[1]*b[0]
    @staticmethod
    def add(a,b): return (a[0]+b[0],a[1]+b[1])
    def signs(s,w):
        val={}; nb=defaultdict(list)
        for t in s.tri:
            b=max(range(3),key=lambda i:w[t[i]])
            assert w[t[b]]==w[t[b-1]]+w[t[b-2]]
            for i in range(3):
                if i!=b: nb[t[b]].append(t[i]); nb[t[i]].append(t[b])
        val[0]=1; todo=[0]
        while todo:
            x=todo.pop()
            for y in nb[x]+[~x]:
                if y not in val: val[y]=-val[x]; todo.append(y)
                elif val[y]!=-val[x]: raise ValueError('foliation is not orientable')
        return val
    # ---- straight paths
    def inside(s,k,x,y):
        """Is the point in the closed triangle k?"""
        for i in range(3):
            a=s.P[k][i]; e=s.hol[s.tri[k][i]]
            if s.sgn2(e[0]*(y-a[1])-e[1]*(x-a[0]))<0: return False
        return True
    def flow(s,k,p,d,length=None):
        """Horizontal or vertical path from the point p of the triangle k. Yields (triangle, fixed coordinate, offset, label crossed at the
        end). The moving coordinate plus the offset is the signed distance from the start. The path goes on at least up to the given length,
        and ends if it runs into a vertex."""
        m=0 if d[0] else 1; z=d[m]; f=p[1-m]; off=-p[m]
        for _ in range(s.STEPS):
            for i in range(3):
                e=s.tri[k][i]; v=s.hol[e]; a=s.P[k][i]
                if s.sgn(s.cross(d,v))>0 and s.sgn(f-a[1-m])*s.sgn(f-a[1-m]-v[1-m])<0: break
            else: yield k,f,off,None; return
            yield k,f,off,e
            if length is not None and all(z*(u+off)>length+s.T1 for u in (a[m],a[m]+v[m])): return
            k,j=s.where[~e]; b=s.P[k][(j+1)%3]; f+=b[1-m]-a[1-m]; off-=b[m]-a[m]
        raise RuntimeError('path too long')
    def sep(s,corner,d,length=None): return s.flow(corner[0],s.P[corner[0]][corner[1]],d,length)
    def hitting(s,vertical=True,edges=None):
        """eps, M: every segment of the short direction with length eps meets every one of the long direction with length M.
        vertical=True: short direction is vertical, long direction is horizontal."""
        sh,lo=(1,0) if vertical else (0,1); up=(0,1) if vertical else (1,0); fw=(1,0) if vertical else (0,1); bw=(-fw[0],-fw[1])
        at=lambda l,h:(l,h) if vertical else (h,l); eps=3*max(abs(v[sh]) for v in s.hol.values()); M=0
        for e in (range(s.E) if edges is None else edges):
            k,i=s.where[e]; a=s.P[k][i]; v=s.hol[e]; mid=(a[0]+v[0]//2,a[1]+v[1]//2); top=abs(v[sh])//2; J=defaultdict(set)
            # cross section J through the midpoint of e, from -top to top, inside the rectangle with diagonal e
            for d in (up,(-up[0],-up[1])):
                k0,q=k,mid
                if s.sgn(s.cross(v,d))<0:                                             # points into the other triangle
                    k0,j=s.where[~e]; b=s.P[k0][(j+1)%3]; q=(mid[0]-a[0]+b[0],mid[1]-a[1]+b[1])
                for kk,f,off,_ in s.flow(k0,q,d,top): J[kk].add((f,off))
            def hit(path,z):
                """First point of J after the start: (distance, coordinate on J). None if the path ends at a vertex."""
                for kk,f,off,_ in path:
                    best=None
                    for x,o in J.get(kk,()):
                        t,c=z*(x+off),f+o
                        if s.sgn(t)>0 and s.sgn(top-abs(c))>=0 and s.inside(kk,*at(x,f)) and (best is None or t<best[0]): best=(t,c)
                    if best: return best
            def start(c):
                return next((kk,at(x,c-o)) for kk in J for x,o in J[kk] if s.inside(kk,*at(x,c-o)))
            cuts=[-top,top]                                                           # the return map is continuous between these
            for (_,d),cs in s.seps.items():
                if d==bw:
                    for c in cs: cuts.append(hit(s.sep(c,bw),bw[lo])[1])
            for c in (-top,top):
                r=hit(s.flow(*start(c),bw),bw[lo])
                if r: cuts.append(r[1])
            cuts.sort()
            for x,y in zip(cuts,cuts[1:]):
                if s.sgn(y-x)>0: M=max(M,hit(s.flow(*start((x+y)//2),fw),fw[lo])[0]+abs(v[lo]))
        return eps,M
    def empty_rectangles(s):
        """No singularity lies inside a rectangle with an edge as its diagonal. The bound M of hitting() relies on this."""
        for e in range(s.E):
            k,i=s.where[e]; a=s.P[k][i]; b=s.add(a,s.hol[e]); box=[sorted(z) for z in zip(a,b)]; corners=[(x,y) for x in box[0] for y in box[1]]
            def meets(p,v):
                """Does the edge from p in the direction v meet the open box? By separating axes."""
                if any(s.sgn(max(u,u+w)-l)<=0 or s.sgn(h-min(u,u+w))<=0 for u,w,(l,h) in zip(p,v,box)): return False
                return {-1,1}<={s.sgn2(s.cross(v,(c[0]-p[0],c[1]-p[1]))) for c in corners}
            seen=set(); todo=[(k,(0,0))]                                              # develop the triangles that meet the box
            while todo:
                t,o=todo.pop(); key=(t,(o[0]+s.T1)>>(s.BITS-64),(o[1]+s.T1)>>(s.BITS-64))
                if key in seen: continue
                seen.add(key); assert len(seen)<5000
                for j in range(3):
                    p=s.add(s.P[t][j],o); f=s.tri[t][j]
                    if all(s.sgn(u-l)>0 and s.sgn(h-u)>0 for u,(l,h) in zip(p,box)): return False
                    if meets(p,s.hol[f]): t2,j2=s.where[~f]; c=s.P[t2][(j2+1)%3]; todo.append((t2,(p[0]-c[0],p[1]-c[1])))
        return True
    def letter(s,e): return e+1 if e>=0 else -(~e+1)
    def turn(s,v,a,b):
        """Crossings while going around the vertex v from corner a to corner b (closed surface: any way round)."""
        L=s.vloops[v]; i,j=s.vert[a][1],s.vert[b][1]; w=[]
        while i!=j: w.append(s.letter(L[i][2])); i=(i+1)%len(L)
        return w
    def around(s,v,a,b,avoid=()):
        """Crossings from the separatrix a=(direction, corner) to b around the vertex v, on a side without the separatrices
        in avoid. None if they are on both sides."""
        axes=[(1,0),(0,1),(-1,0),(0,-1)]
        def pos(x):                                                                   # corner, then quarter turns from its first edge
            k,i=x[1]; e=s.hol[s.tri[k][i]]; q=next(q for q in range(4) if s.sgn(s.cross(axes[q],e))>0 and s.sgn(s.cross(e,axes[(q+1)%4]))>0)
            return s.vert[x[1]][1],(axes.index(x[0])-q-1)%4
        A,B=pos(a),pos(b); inside=lambda p:(A<p<B) if A<B else (p>A or p<B)
        side={inside(pos(x)) for x in avoid}
        if len(side)==2: return None
        return s.turn(v,a[1],b[1]) if side!={True} else [-x for x in reversed(s.turn(v,b[1],a[1]))]
    def candidates(s,vertical,eps,H):
        """Loops: two separatrices of equal length l<=eps in the short direction from one singularity, closed up by two
        separatrices of the long direction, of total length <=H, from one vertex."""
        ds=[(0,1),(0,-1)] if vertical else [(1,0),(-1,0)]; dl=[(1,0),(-1,0)] if vertical else [(0,1),(0,-1)]
        S=defaultdict(list); nsep=[]; lsep=[]; hits=defaultdict(list); s.ncross=0
        def trace(c,d,length):
            path=list(s.sep(c,d,length)); assert path[-1][3] is not None,'saddle connection'; return path
        m0=0 if vertical else 1; shape=[[(p[m0]/s.unit,p[1-m0]/s.unit) for p in q] for q in s.P]
        def span(k,f):
            """An interval that contains, with room to spare, the part of the triangle k on the line where the other coordinate is f.
            Only a quick way to reject most crossings. What is left gets the exact test."""
            q=shape[k]; xs=[]
            for (x0,y0),(x1,y1) in zip(q,q[1:]+q[:1]):
                if min(y0,y1)-1e-6<=f<=max(y0,y1)+1e-6: xs.append(x0+(x1-x0)*min(1.,max(0.,(f-y0)/(y1-y0))))
            return (min(xs)-1e-3,max(xs)+1e-3) if xs else (-math.inf,math.inf)
        for d in ds:
            for v in range(len(s.vloops)):
                cs=s.seps[v,d]
                if len(cs)<2: continue
                for c in cs:
                    path=trace(c,d,eps)
                    for n,(k,f,off,_) in enumerate(path): S[k].append((f,off,sum(d),len(nsep),n,f/s.unit))
                    nsep.append((v,d,c,[s.letter(e) for *_,e in path]))
        for d in dl:
            for v in range(len(s.vloops)):
                for c in s.seps[v,d]:
                    path=trace(c,d,H); z=sum(d)
                    found=[]
                    for n,(k,f,off,_) in enumerate(path):
                        a,b=span(k,f/s.unit)
                        for x,o,zs,si,m,fx in S.get(k,()):
                            if not a<fx<b: continue
                            l,t=zs*(f+o),z*(x+off)
                            if s.sgn(l)>0 and s.sgn(t)>0 and s.sgn(eps-l)>=0 and s.sgn(H-t)>=0 and s.inside(k,*((x,f) if vertical else (f,x))):
                                found.append((si,t,l,m,n))
                    found.sort()
                    for A,B in zip([None]+found,found):                               # a crossing on an edge is met in two triangles
                        if A and A[0]==B[0] and s.sgn(A[1]-B[1])==0: continue
                        si,t,l,m,n=B; s.ncross+=1; hits[nsep[si][0],nsep[si][1],v].append((l,t,si,m,len(lsep),n))
                    lsep.append((v,d,c,[s.letter(e) for *_,e in path]))
        out=[]; bypair=defaultdict(list); s.nonsimple=0; inv=lambda w:[-x for x in reversed(w)]
        for L in hits.values():
            for A in L: bypair[A[2],A[4]].append((A[0],A[1]))
        for L in hits.values():
            L.sort()
            for i,A in enumerate(L):
                for B in itertools.islice(L,i+1,None):
                    if s.sgn(B[0]-A[0]): break
                    if A[2]==B[2] or A[4]==B[4] or s.sgn(A[1]+B[1]-H)>0: continue
                    # the loop must be simple: its long pieces do not cross the interior of its short pieces
                    if any(s.sgn(A[0]-l)>0 and s.sgn(X[1]-t)>0 for X in (A,B) for Y in (A,B) for l,t in bypair[Y[2],X[4]]): s.nonsimple+=1; continue
                    d1,d2=nsep[A[2]],nsep[B[2]]; s1,s2=lsep[A[4]],lsep[B[4]]
                    D,H_=[(d1[1],d1[2]),(d2[1],d2[2])],[(s1[1],s1[2]),(s2[1],s2[2])]; same=d1[0]==s1[0]
                    u1=s.around(s1[0],H_[0],H_[1],D if same else ()); u2=s.around(d1[0],D[1],D[0],H_ if same else ())
                    if u1 is None or u2 is None: s.nonsimple+=1; continue      # the two corners cross at the singularity
                    w=d1[3][:A[3]]+inv(s1[3][:A[5]])+u1+s2[3][:B[5]]+inv(d2[3][:B[3]])+u2
                    out.append((A[0],A[1]+B[1],d1[0],s1[0],'same' if s1[1]==s2[1] else 'opposite',cyc(w)))
        return out


# ---- The action on words, and quotients of the surface group -------------------------------------

def flipmap(item):
    """Images of the letters (label e: cross from the triangle containing e to the one containing ~e)."""
    if isinstance(item,flipper.kernel.EdgeFlip):
        A=[tuple(t.labels) for t in item.source_triangulation]; B=[tuple(t.labels) for t in item.target_triangulation]
        wA={e:t for t in A for e in t}; wB={e:t for t in B for e in t}; e0=item.edge_label
        img={wA[e0]:wB[e0],wA[~e0]:wB[~e0]}; assert len(img)==2 and wB[e0]!=wB[~e0]
        def delta(x):                       # from the image of the old triangle containing x to the new one
            if wA[x] not in img: return []
            a,b=img[wA[x]],wB[x]
            return [] if a==b else [e0] if a==wB[e0] else [~e0]
        inv=lambda w:[~x for x in reversed(w)]
        return {x:([e0] if x==e0 else [~e0] if x==~e0 else delta(x)+[x]+inv(delta(~x))) for x in wA}
    return {x:[item.label_map[x]] for x in item.label_map}
L=lambda e:e+1 if e>=0 else e              # label -> letter: e -> e+1, ~e -> -(e+1)
U=lambda l:l-1 if l>0 else l               # letter -> label
def action(c):
    """Letters -> words, for the action of the mapping class c on paths."""
    items=[x for x in reversed(c.sequence)]; E=c.zeta; cur={e:[e] for e in range(-E,E)}
    for it in items:
        m=flipmap(it); cur={e:labred([y for x in w for y in m[x]]) for e,w in cur.items()}
    return {L(e):[L(x) for x in w] for e,w in cur.items()}
def labred(w):
    o=[]
    for x in w:
        if o and o[-1]==~x: o.pop()
        else: o.append(x)
    return o
def sub(m,w): return red([y for x in w for y in (m[x] if x in m else [x])])
class Quot:
    """A quotient of a free group: current relators, and images of the original letters."""
    def __init__(s,gens,rels,img=None):
        s.gens=set(gens); s.img=img or {g:[g] for g in gens}; s.rels=[cyc(r) for r in rels]; s.clean()
    def copy(s): q=Quot.__new__(Quot); q.gens=set(s.gens); q.img={k:list(v) for k,v in s.img.items()}; q.rels=[list(r) for r in s.rels]; return q
    def value(s,w): return red([y for x in w for y in (s.img[x] if x>0 else [-z for z in reversed(s.img[-x])])])
    def clean(s):
        seen=set(); out=[]
        for r in sorted((cyc(r) for r in s.rels),key=len):
            if not r: continue
            k=min(min(tuple(v[i:]+v[:i]) for i in range(len(v))) for v in (r,[-x for x in reversed(r)])) if len(r)<400 else tuple(r)
            if k not in seen: seen.add(k); out.append(r)
        s.rels=out
    def replace(s,m):
        f={}
        for g,w in m.items(): f[g]=w; f[-g]=[-x for x in reversed(w)]
        s.rels=[cyc(sub(f,r)) for r in s.rels]; s.img={k:sub(f,v) for k,v in s.img.items()}; s.clean()
    def simplify(s,limit=20000,rounds=400):
        for _ in range(rounds):
            for r in s.rels:
                cnt={}
                for x in r: cnt[abs(x)]=cnt.get(abs(x),0)+1
                once=[g for g,c in cnt.items() if c==1]
                if once:
                    tot={g:sum(abs(x)==g for q in s.rels for x in q) for g in once}; g=min(once,key=tot.get)
                    i=next(i for i,x in enumerate(r) if abs(x)==g); w=[-x for x in reversed(r[i+1:]+r[:i])]
                    if r[i]<0: w=[-x for x in reversed(w)]
                    s.gens.discard(g); s.replace({g:w}); break
            else:
                if not s.rels: return True
                if not s.shorten(): return False
            if sum(map(len,s.rels))>limit: return False
        return False
    def shorten(s):
        """One Nielsen move x -> x y^-1 (or y^-1 x) that makes the relators shorter."""
        score={}
        for r in s.rels:
            n=len(r)
            for i in range(n):
                a,b=r[i],r[(i+1)%n]
                if abs(a)!=abs(b): score[a,b]=score.get((a,b),0)+1; score[-b,-a]=score.get((-b,-a),0)+1
        tot={}
        for r in s.rels:
            for x in r: tot[abs(x)]=tot.get(abs(x),0)+1
        # replacing a by a b^-1: pairs (a,b) disappear, other occurrences of a get longer
        old=sum(map(len,s.rels))
        for (a,b) in sorted(score,key=lambda k:-(2*score[k]-tot[abs(k[0])]))[:6]:
            q=s.copy(); q.replace({a:[a,-b]} if a>0 else {-a:[b,-a]})
            if sum(map(len,q.rels))<old: s.rels,s.img=q.rels,q.img; return True
        return False
def surface(F):
    seen={0}; todo=[0]; tree=[]
    while todo:
        k=todo.pop()
        for e in F.tri[k]:
            j=F.where[~e][0]
            if j not in seen: seen.add(j); todo.append(j); tree.append([L(e)])
    q=Quot(range(1,F.E+1),tree+[[L(x[2]) for x in l] for l in F.vloops]); q.simplify(); return q
def reginafree(q):
    """Rank if Regina simplifies the quotient to a free group, else None."""
    ix={x:i for i,x in enumerate(sorted(q.gens))}
    G=regina.GroupPresentation(len(ix),[' '.join('g%d^%d'%(ix[abs(x)],1 if x>0 else -1) for x in r) for r in q.rels])
    if G.abelianisation().countInvariantFactors(): return None      # torsion in homology: not free
    for _ in range(3):
        G.intelligentSimplify()
        if G.countRelations()==0: return G.countGenerators()
        G.proliferateRelators(1)
    return None
class Orbits:
    """The action in both directions, and quotients by centred orbits."""
    def __init__(s,F,S): s.S=S; s.f=action(F.c); s.b=action(F.c.inverse()); s.g=F.genus
    def shortest(s,w):
        w=cyc(w)
        for m in (s.f,s.b):
            while True:
                v=cyc(sub(m,w))
                if len(v)<len(w): w=v
                else: break
        return w
    def canon(s,w):
        """A label that only depends on the orbit of the word (words of minimal length)."""
        w=s.shortest(w); best=[w]
        for m in (s.f,s.b):
            v=cyc(sub(m,w))
            while len(v)==len(w) and len(best)<20: best.append(v); v=cyc(sub(m,v))
        c=lambda v:min(tuple(v[i:]+v[:i]) for i in range(len(v)))
        return min(min(c(v),c([-x for x in reversed(v)])) for v in best)
    def words(s,w):
        """The orbit of w: shortest elements first."""
        w=cyc(w); yield w; a=cyc(sub(s.f,w)); b=cyc(sub(s.b,w))
        while True:
            if len(a)<=len(b): yield a; a=cyc(sub(s.f,a))
            else: yield b; b=cyc(sub(s.b,b))
    def test(s,w,known=(),mmax=None):
        """('free', quotient, n): the orbit of w has a free quotient of rank g, checked to be invariant."""
        q=s.S.copy(); ws=[]; it=s.words(w); mmax=mmax or 2*s.g+1
        for n in range(mmax):
            x=next(it)
            if len(x)>40000: break
            ws.append(x); v=cyc(q.value(x))
            if v: q.rels.append(v); q.clean(); q.simplify()
            if n<s.g-1: continue
            if not q.rels and len(q.gens)==s.g:
                # the next images on both sides must already be trivial
                if all(not q.value(z) for u in ws for z in (cyc(sub(s.f,u)),cyc(sub(s.b,u)))): return 'free',q,n+1
            elif q.rels and any(not p.value(w) for p in known) and reginafree(q)==s.g: return 'free*',q,n+1
        return 'open',q,len(ws)


# ---- The growing step ---------------------------------------------------------------------------

def nexts(F):
    return {t[i]:t[(i+1)%3] for t in F.tri for i in range(3)}
def strands(F,w,v):
    """Transverse crossings of the closed curves w and v (reduced cyclic words of edge crossings, simple), in order along w.
    Lifts to the dual trivalent tree cross if they share a segment and v changes sides there.
    Each is (start on w, length, orientation of v, start on the oriented v)."""
    nxt=nexts(F); n,m=len(w),len(v); ent=lambda l:~U(l); out=[]
    right=lambda a,b:nxt[ent(a)]==U(b)                 # going from the letter a to the letter b is a right turn
    for sg,vv in ((1,list(v)),(-1,[-x for x in reversed(v)])):
        for a in range(n):
            for i in range(m):
                if w[a]!=vv[i] or w[a-1]==vv[i-1]: continue
                k=0
                while w[(a+k)%n]==vv[(i+k)%m]:
                    k+=1
                    if k>n*m: raise ValueError('same curve')
                left_in=right(w[a-1],w[a]); left_out=right(w[(a+k-1)%n],w[(a+k)%n])
                if left_in!=left_out: out.append((a,k,sg,i,left_in,vv))
    def before(x,y):
        if x[:2]!=y[:2]:
            assert (x[0]-y[0])*(x[0]+x[1]-y[0]-y[1])>=0,'strands cross'; return x[:2]<y[:2]
        # same segment of w: follow both strands backwards, away from w, until they separate
        assert x[4]==y[4]; t=1
        while x[5][(x[3]-t)%m]==y[5][(y[3]-t)%m]:
            t+=1
            if t>4*m: raise ValueError('same strand')
        away=-x[5][(x[3]-t+1)%m]                        # letter by which both arrive, going backwards
        xr=right(away,-x[5][(x[3]-t)%m])
        return (not xr) if x[4] else xr                # leaving w to the left, the right turn is further along w
    out.sort(key=functools.cmp_to_key(lambda x,y:-1 if before(x,y) else 1)); return [x[:4] for x in out]
def path(w,p,q):
    """Word of the path along the cyclic word w between two positions (integers, backwards if q<p)."""
    n=len(w); return [w[t%n] for t in range(p,q)] if q>=p else [-w[t%n] for t in range(p-1,q-1,-1)]
def pairs(F,d,c):
    """New curves for each pair of consecutive crossings along d: the arc of d between them, closed up by either arc of c."""
    n,m=len(d),len(c); X=strands(F,d,c); Y=strands(F,c,d); assert len(X)==len(Y); index={}
    for o,(st,k,sg,j) in enumerate(Y): index[st,k,sg,j]=o
    pos=[]
    for a,k,sg,i in X:
        key=(i,k,1,a) if sg>0 else ((-(i+k))%m,k,-1,(-(a+k))%n); pos.append((index[key],key[0]+(0 if sg>0 else k)))
    out=[]
    for r,x in enumerate(X):
        q=(r+1)%len(X); y=X[q]; s=path(d,x[0],y[0]+(n if q<=r else 0)); (ox,bx),(oy,by)=pos[r],pos[q]
        xy=path(c,bx,by+(0 if oy>ox else m)); yx=path(c,by,bx+(0 if ox>oy else m))
        out.append([cyc(s+yx),cyc(s+[-t for t in reversed(xy)])])
    return X,out
def grow(F,O,known,curves,limit=5000,kmax=3):
    """For each curve, all invariant handlebodies in which it bounds a disk (indices into known), or None if undecided.
    If c and its image d both bound disks, an outermost arc joins two consecutive crossings along one of them, and the two
    curves made from that pair bound disks as well. A curve is decided once, for some d, each pair is excluded by homology
    or gives a decided curve. Shortest curves are expanded first."""
    S,g=O.S,O.g; done={}; options={}; heap=[]; seen=set(); stats=Counter()
    # the classes of all curves that bound disks lie in the subspace spanned by the orbit of one of them
    basis=sorted(S.gens); cls=lambda w:(lambda v:[v.count(x)-v.count(-x) for x in basis])(S.value(w))
    c=next(c for c in curves if any(cls(c))); rows=[]
    for _ in range(g): rows.append(cls(c)); c=cyc(sub(O.f,c))
    null=sympy.Matrix(rows).nullspace(); assert len(null)==g
    null=np.array([[int(x) for x in v*sympy.ilcm(*[x.q for x in v])] for v in null],dtype=object)
    def inL(u): return not any(null.dot(np.array(cls(u),dtype=object)))
    assert all(map(inL,curves))
    def add(c):
        k=O.canon(c)
        if k in seen: return k
        seen.add(k); r,q,n=O.test(list(k),known)
        if r!='open':
            j=[i for i,p in enumerate(known) if not p.value(k)]
            if not j: assert r=='free'; known.append(q); j=[len(known)-1]; stats['new handlebody']+=1
            assert len(j)==1; done[k]=frozenset(j); stats['generate']+=1
        else: heapq.heappush(heap,(len(k),k)); stats['do not generate']+=1
        return k
    goal=[add(c) for c in curves]
    while heap and stats['expanded']<limit and any(k not in done for k in goal):
        _,c=heapq.heappop(heap); stats['expanded']+=1; options[c]=[]; c=list(c); d=c
        for _ in range(kmax):
            d=cyc(sub(O.f,d))
            if len(d)>3000: break
            for a,b in ((d,c),(c,d)):
                X,P=pairs(F,a,b); assert len(X)%2==0
                if len(X)<2 or any(not S.value(u) for v in P for u in v): continue
                assert all(selfcross(F,u)==0 for v in P for u in v if len(u)<100) and all(inL(v[0])==inL(v[1]) for v in P)
                options[tuple(c)].append([v for v in P if inL(v[0])]); stats['excluded by homology']+=sum(not inL(v[0]) for v in P)
        best=sorted(options[tuple(c)],key=lambda P:(len(P),sum(min(map(len,v)) for v in P)))[:2]
        options[tuple(c)]=[[tuple(add(u) for u in v if len(u)<200) for v in P] for P in best]
        change=True
        while change:
            change=False
            for k,opt in options.items():
                if k in done: continue
                for P in opt:
                    R=[next((done[u] for u in v if u in done),None) for v in P]
                    if None not in R: done[k]=frozenset().union(*R); change=True; break
    for k in goal: assert k not in done or {i for i,p in enumerate(known) if not p.value(k)}<=done[k],'contradiction'
    return [done.get(k) for k in goal],dict(stats)
def selfcross(F,c):
    """Number of transverse self-crossings of a closed curve (0 for a simple one)."""
    n=len(c); tot=0; nxt={}
    for t in F.tri:
        for i in range(3): nxt[t[i]]=t[(i+1)%3]
    lab=lambda l:U(l); ent=lambda l:~U(l)
    for sg,cc in ((1,c),(-1,[-x for x in reversed(c)])):
        for a in range(n):
            for i in range(n):
                if c[a]!=cc[i] or c[a-1]==cc[i-1]: continue
                k=0
                while c[(a+k)%n]==cc[(i+k)%n]: k+=1
                if (nxt[ent(c[a-1])]==lab(c[a]))!=(nxt[ent(c[(a+k-1)%n])]==lab(c[(a+k)%n])): tot+=1
    return tot//2


# ---- Groups of the disk exteriors ----------------------------------------------------------------

def torus(F,extra=()):
    """pi_1 of the mapping torus of the closed surface, with the given curves killed."""
    act=action(F.c); E=F.E; n=len(F.tri); tau=lambda e:E+1+F.where[e][0]; rel=[]
    seen={0}; todo=[0]
    while todo:
        k=todo.pop()
        for e in F.tri[k]:
            j=F.where[~e][0]
            if j not in seen: seen.add(j); todo.append(j); rel.append([L(e)])
    for e in range(E): rel.append([L(e),tau(~e)]+[-x for x in reversed(act[L(e)])]+[-tau(e)])
    rel+=[[L(x[2]) for x in l] for l in F.vloops]+[list(w) for w in extra]
    q=Quot(range(1,E+n+1),rel); q.simplify(limit=10**6,rounds=E+n); return q.gens,q.rels
def pres(gens,rels):
    ix={x:i for i,x in enumerate(sorted(gens))}; G=regina.GroupPresentation(len(ix),[' '.join('g%d^%d'%(ix[abs(x)],1 if x>0 else -1) for x in r) for r in rels]); G.intelligentSimplify(); return G
def invariant(G,top=5):
    out=[]
    for d in range(2,top+1): out.append(tuple(sorted(Counter(str(c.abelianisation()) for c in G.enumerateCovers(d)).items())))
    return tuple(out)
def fromsnappy(G,extra=()):
    ix={g:i for i,g in enumerate(G.generators())}; w=lambda r:' '.join('g%d^%d'%(ix[c.lower()],1 if c.islower() else -1) for c in r)
    P=regina.GroupPresentation(len(ix),[w(r) for r in list(G.relators())+list(extra)]); P.intelligentSimplify(); return P
def brown(r,chi):
    """Kernel of chi on <a, b | r>: finitely generated (then free) iff the walk of r has a unique maximum and minimum."""
    h=[0]
    for x in r: h.append(h[-1]+(chi[abs(x)] if x>0 else -chi[abs(x)]))
    assert h[-1]==0 and all(chi.values()); h=h[:-1]; hi,lo=max(h),min(h)
    return h.count(hi)==1 and h.count(lo)==1, hi-lo-abs(chi[1])-abs(chi[2])+1


# ---- The knots ---------------------------------------------------------------------------------

def link(name):
    if name == TARGET:
        return snappy.Link(PD)
    row = next(r for r in link_list(proper_links=False) if r["name"] == name)
    return snappy.Link([tuple(x) for x in ast.literal_eval(row["pd_notation"].replace(";", ","))])


def same_closed(A, B, tries=200):
    """Isometry of closed hyperbolic manifolds. SnapPea often fails on a bad triangulation, so try several."""
    for _ in range(tries):
        try:
            if A.is_isometric_to(B):
                return True
        except RuntimeError:
            pass
        A.randomize()
        B.randomize()
    return False


def closed_monodromy(name, new=False):
    """A layered triangulation (as text) whose punctures all have at least two prongs, for the closed monodromy."""
    M = link(name).exterior()
    Z = M.copy()
    Z.dehn_fill((0, 1))
    while Z.solution_type() != "all tetrahedra positively oriented":
        Z.randomize()
    if name in LAYERED and not new:
        hits = [snappy.Manifold(LAYERED[name])]
    else:
        drilled = [Z.drill(c).filled_triangulation([0]) for c in Z.dual_curves(max_segments=8)]
        drilled = sorted((N for N in drilled if N.homology().betti_number() == 1), key=lambda N: float(N.volume()))
        hits = (hit[0] for hit in (find(N, seconds=15, maxtet=18) for N in [M] + drilled) if hit)
    for N in hits:
        s = Tri(N)
        try:
            h = monodromy(s, s.layered())[1]
            assert snappy.Manifold(h.bundle()).is_isometric_to(N)
            if any(p < 2 for x, p in h.stratum().items() if "Puncture" in str(x)):
                continue
        except flipper.AssumptionError:  # flipper gives up when the lamination does not fill
            continue
        closed = N.copy()
        for slope in sorted(((a, b) for a in range(-40, 41) for b in range(41) if math.gcd(a, b) == 1), key=lambda x: abs(x[0]) + x[1]):
            closed.dehn_fill(slope)
            if closed.homology().betti_number() == 1:  # only for the boundary of the fiber
                break
        assert same_closed(closed, Z)
        return N._to_string()
    raise SystemExit(f"{name}: no suitable layered triangulation found; run again")


@functools.lru_cache(None)
def load(text):
    s = Tri(snappy.Manifold(text))
    F = Flat(monodromy(s, s.layered())[1])
    S = surface(F)
    return F, S, Orbits(F, S)


def extensions(args):
    """Generating curves of all invariant handlebodies with candidates in one direction, and a summary."""
    text, vertical = args
    F, S, O = load(text)
    eps, M = (math.ceil(MARGIN * x) for x in F.hitting(vertical))
    C = F.candidates(vertical, eps, 2 * M)
    assert all(selfcross(F, c[-1]) == 0 for c in C if len(c[-1]) < 150)
    orbits = sorted({O.canon(c[-1]) for c in C}, key=lambda w: (len(w), w))
    known, words, rest = [], [], []
    for w in map(list, orbits):
        r, q, _ = O.test(w, known)
        if r == "open":
            rest.append(w)
        elif all(p.value(w) for p in known):
            assert r == "free"
            known.append(q)
            words.append(w)
    decided, stats = grow(F, O, known, rest) if rest else ([], {})
    assert None not in decided, "some candidates are undecided"
    assert "new handlebody" not in stats, "the growing step found a handlebody without a generating candidate"
    return words, (
        f"   short direction {'vertical' if vertical else 'horizontal'}: eps {eps / F.scale:.3f}, 2M {2 * M / F.scale:.1f}, {F.ncross} crossings,"
        f" {len(C)} simple candidates in {len(orbits)} orbits; {len(orbits) - len(rest)} generate a handlebody, {len(rest)} need the"
        f" growing step ({sum(not d for d in decided)} bound in none); handlebodies: {len(known)}"
    )


def compare_with_disks(name, invariants):
    """Every one-band ribbon disk from a search on the diagram must match an extension on the list."""
    K, n = link(name), 0
    core.normalize_crossing_labels(K)
    for b in core.min_len_bands(K, 2, None):
        B = core.add_one_band(K, b)
        if not search.linking_nums_all_zero(B):
            continue
        B.simplify("global")
        if B.link_components and not search.is_unlink_exterior(B.exterior()):
            continue
        core.normalize_crossing_labels(K)
        L2, u = check_one_band.add_dual_circle(K, b.compressed_spec())
        G = L2.exterior().fundamental_group(simplify_presentation=False)
        assert invariant(fromsnappy(G, G.peripheral_curves()[u])) in invariants, "a disk is missing from the list"
        n += 1
    print(f"   {n} one-band disks from the diagram: each has the group of an extension on the list (covers up to degree 5)")


def certify_target(invariants):
    """The relation of check_one_band.py gives a kernel that is free of rank 5, so it is the only handlebody on the list."""
    C = check_one_band
    M, J = snappy.ManifoldHP(C.RBG), snappy.Link(C.TWIN)
    C.normalize_crossing_labels(J)
    M.dehn_fill([(1, 1), (0, 1), (0, 0)])
    maps = M.filled_triangulation().is_isometric_to(link(TARGET).exterior().high_precision(), return_isometries=True)
    assert maps and all(m.extends_to_link() for m in maps)  # the third component is the target, with the same meridian
    M.dehn_fill([(1, 1), (0, 1), (0, 1)])
    L2, u = C.add_dual_circle(J, C.BAND)
    E = snappy.ManifoldHP(L2.exterior())
    E.dehn_fill((1, 0), u)
    E.dehn_fill((0, 1), 1 - u)
    for _ in range(200):  # not every presentation leads to one relator
        G, B = M.fundamental_group(), E.fundamental_group()
        gens, rels, meridian = G.generators(), G.relators(), G.peripheral_curves()[2][0]
        # the band relation of the twin, found with floating point; what follows is exact
        words = [C.substitute(images, B.peripheral_curves()[u][1]) for _, images in C.matchings(C.matrices(B), C.matrices(G))]
        groups = [fromsnappy(G, [w]) for w in words]
        if len(groups) == 2 and all((W.countGenerators(), W.countRelations()) == (2, 1) for W in groups):
            break
        M.randomize()
        E.randomize()
    else:
        raise SystemExit("inconclusive: no good presentation was found; run again")
    for w, W in zip(words, groups):
        terms = map(W.relation(0).term, range(W.relation(0).countTerms()))
        r = cyc([(1 if t.exponent > 0 else -1) * (t.generator + 1) for t in terms for _ in range(abs(t.exponent))])
        a, b = (r.count(x) - r.count(-x) for x in (1, 2))
        d = math.gcd(a, b)
        assert brown(r, {1: b // d, 2: -a // d}) == (True, 5) and invariant(W) in invariants
        assert C.surjections(C.finite_group(), gens, rels + [w, meridian + meridian])
    print("   the extension of check_one_band.py has a kernel that is free of rank 5, so it is the one on the list")
    print("   meridian test: two conjugates of the meridian do not generate its group")


def main():
    names = [x for x in sys.argv[1:] if x != "--new"]
    with Pool(2) as pool:
        for name in names or ["8_9", "10_75", TARGET]:
            start = time.time()
            text = closed_monodromy(name, "--new" in sys.argv)
            F, S, O = load(text)
            print(f"{name}: genus {F.genus}, dilatation {F.lam:.6f}, prongs {sorted(F.prongs)}", flush=True)
            assert F.empty_rectangles()
            curves = []
            for words, summary in pool.imap(extensions, [(text, True), (text, False)]):
                print(summary, flush=True)
                curves += words
            invariants = [invariant(pres(*torus(F, [w]))) for w in curves]
            if name == TARGET:
                assert len(curves) == 1
                certify_target(invariants)
                print("   So the knot has no ribbon disk with one band.")
            else:
                compare_with_disks(name, invariants)
            print(f"   handlebody extensions: {len(curves)}  ({time.time() - start:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
