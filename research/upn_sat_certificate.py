"""Independent SAT encoding and DRAT certificate for the bounded UPN search.

Uses SymPy prime generation/factorization instead of the original Pollard-Rho
implementation, and a binary-adder encoding rather than CP-SAT valuations.
"""
import argparse
from collections import defaultdict, deque
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import json
from upn_closure_search import KNOWN


class CNF:
    def __init__(self, n):
        self.nv=n+1
        self.T=self.nv
        self.clauses=[[self.T]]

    def fresh(self):
        self.nv+=1
        return self.nv

    def add(self,*xs):
        s=set(xs)
        if self.T in s or any(-x in s for x in s):
            return
        s.discard(-self.T)
        self.clauses.append(list(s))

    def equiv(self,a,b):
        self.add(-a,b)
        self.add(a,-b)

    def orgate(self,xs):
        if not xs: return -self.T
        if len(xs)==1: return xs[0]
        z=self.fresh()
        for x in xs: self.add(-x,z)
        self.add(-z,*xs)
        return z

    def xor(self,xs):
        z=self.fresh()
        for vs in product((False,True), repeat=len(xs)):
            self.add(*(x if not v else -x for x,v in zip(xs,vs)),
                     z if sum(vs)%2 else -z)
        return z

    def half(self,a,b):
        s=self.xor([a,b])
        c=self.fresh()
        self.add(-a,-b,c)
        self.add(a,-c)
        self.add(b,-c)
        return s,c

    def full(self,a,b,c):
        s=self.xor([a,b,c])
        m=self.fresh()
        for x,y in [(a,b),(a,c),(b,c)]:
            self.add(-x,-y,m)
            self.add(x,y,-m)
        return s,m

    def sum_bits(self, weighted):
        columns=defaultdict(list)
        for x,w in weighted:
            assert w>0
            for j in range(w.bit_length()):
                if w>>j&1: columns[j].append(x)
        j=0
        out=[]
        while j<=max(columns,default=-1):
            col=columns[j]
            while len(col)>2:
                s,c=self.full(col.pop(),col.pop(),col.pop())
                col.append(s)
                columns[j+1].append(c)
            if len(col)==2:
                s,c=self.half(*col)
                out.append(s)
                columns[j+1].append(c)
            else:
                out.append(col[0] if col else -self.T)
            j+=1
        return out


def independent_closure(B):
    from sympy.ntheory import factorint, primerange
    from sympy import isprime
    comps={2:(2,1)}
    for p0 in primerange(2,isqrt(B)+1):
        p=int(p0)
        q=p*p
        e=2
        while q<=B:
            comps[q]=(p,e)
            q*=p
            e+=1
    todo=deque(comps)
    fac={}
    while todo:
        q=todo.popleft()
        fs={int(p):int(e) for p,e in factorint(q+1).items()}
        assert prod(p**e for p,e in fs.items())==q+1
        assert all(isprime(p) for p in fs)
        fac[q]=fs
        for p in fs:
            if p<=B and p not in comps:
                comps[p]=(p,1)
                todo.append(p)
    return comps,fac


def encode(comps,fac,exclude_known=True):
    qs=sorted(comps)
    ids={q:i+1 for i,q in enumerate(qs)}
    f=CNF(len(qs))
    incoming=defaultdict(list)
    bases=defaultdict(list)
    for q in qs:
        p,e=comps[q]
        bases[p].append((ids[q],e))
        for p2,v in fac[q].items():
            incoming[p2].append((ids[q],v))
    # Any UPN is even: if all components were odd, the 2-adic identity
    # would force exactly one component; q+1=2q has no q>1 solution.
    f.add(*(x for x,e in bases[2]))
    for p in sorted(set(incoming)|set(bases)):
        br=bases[p]
        for (x,_),(y,_) in combinations(br,2):
            f.add(-x,-y)
        left=f.sum_bits(incoming[p])
        # Since at most one component of a given base is selected,
        # each right-side bit is the OR of the relevant components.
        right=[]
        for j in range(max((e+int(p==2) for _,e in br),default=0).bit_length()):
            right.append(f.orgate([x for x,e in br if (e+int(p==2))>>j&1]))
        for j in range(max(len(left),len(right))):
            f.equiv(left[j] if j<len(left) else -f.T,
                    right[j] if j<len(right) else -f.T)
    if exclude_known:
        for known in KNOWN:
            if set(known)<=ids.keys():
                assert prod(q+1 for q in known)==2*prod(known)
                f.add(*(-ids[q] for q in known))
    return f,qs


def validate():
    # Exhaustive gate truth tables: exactly the correct output assignment
    # is accepted for each combination of input bits.
    for n in (2,3):
        f=CNF(n)
        a,b=(f.half(1,2) if n==2 else f.full(1,2,3))
        for vs in product((False,True),repeat=n):
            for o in product((False,True),repeat=2):
                values=dict(zip(range(1,n+1),vs))
                values.update({f.T:True,a:o[0],b:o[1]})
                ok=all(any(values[abs(l)]==(l>0) for l in cl) for cl in f.clauses)
                assert ok==(sum(vs)==int(o[0])+2*int(o[1]))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("B",type=int)
    args=ap.parse_args()
    validate()
    from pysat.solvers import Solver
    comps,fac=independent_closure(args.B)
    # Crosscheck candidate generation and all prime valuations with CP-SAT implementation.
    from upn_closure_search import closure
    old,oldfac=closure(args.B)
    assert old==comps
    assert all(dict(oldfac[q])==fac[q] for q in comps)
    del old,oldfac
    f,qs=encode(comps,fac)
    out=Path("certificate")
    out.mkdir(exist_ok=True)
    with (out/"formula.cnf").open("w",encoding="ascii") as h:
        h.write(f"p cnf {f.nv} {len(f.clauses)}\n")
        for clause in f.clauses:
            h.write(" ".join(map(str,clause))+" 0\n")
    record={"B":args.B,"components":len(qs),"vars":f.nv,"clauses":len(f.clauses)}
    print(json.dumps(record),flush=True)
    with Solver(name="cd195",bootstrap_with=f.clauses,with_proof=True) as s:
        answer=s.solve()
        if answer:
            selected=[qs[i-1] for i in s.get_model() if 1<=i<=len(qs)]
            assert len({comps[q][0] for q in selected})==len(selected)
            assert prod(q+1 for q in selected)==2*prod(selected)
            record.update(status="SAT",witness=selected,integer=str(prod(selected)))
        else:
            proof=s.get_proof()
            assert proof is not None
            with (out/"proof.drat").open("w",encoding="ascii") as h:
                for line in proof: h.write(line+"\n")
            record.update(status="UNSAT",proof_lines=len(proof))
    (out/"result.json").write_text(json.dumps(record,indent=2),encoding="ascii")
    print(json.dumps(record),flush=True)


if __name__=="__main__":
    main()

