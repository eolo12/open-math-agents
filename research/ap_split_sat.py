"""Case-split SAT experiment for extremal progression-free sets.

The shared unary prefix counters encode every selected window bound without
building a separate cardinality circuit per window. Reflection allows us to
keep x[pivot] >= x[n+1-pivot]; the two pivot values exhaust the remaining cases.
"""
import argparse
import json
from pathlib import Path
import time

R4 = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24,24,24,25,25,26,26,26,27,28,28,28,28,29,29,30,30,30,30,31,31,32,32,33,33,34,34,34,34,35,35,35,36,36,37,37,37,38,38,39,39,39,40,40,40,40,41,41,42,42,42,42,43,43,44,44,45,45,45,46,47,47,48,48,48,48,48,49,49,50,50,50,50,50,50,51,51,52,52,52,52,53,53,53,54,54,54,55,55,56,56,56,56,57,57,57,58,58]
R5 = [0,1,2,3,4,4,5,6,7,8,8,9,10,11,12,12,13,14,15,16,16,16,16,16,17,18,18,19,20,21,21,22,22,23,24,24,25,26,27,28,28,29,30,31,32,32,32,32,32,33,33,34,35,35,36,36,37,38,39,40,40,41,42,43,44,44,45,46,47,48,48,48,48,48,48,48,49,50,51,52,52,53,54,55,56,56,57,58,59,60,60,61,62,63,64,64,64,64,64,64,64,64,64,64,64,65,65,65,65,66,66,66,66,67,67,67,68]
# First 69 entries of A003005 and its known large-window bounds.
R6 = [0,1,2,3,4,5,5,6,7,8,9,9,10,11,12,13,13,14,15,16,17,17,18,19,20,21,22,22,22,23,23,23,24,25,25,26,27,28,28,29,30,31,31,31,32,33,34,34,35,36,37,38,38,38,39,39,40,40,41,42,42,43,44,44,45,46,47,47,48,48]
B6 = dict(enumerate(R6)); B6.update({90:61,91:62,92:62,93:63,94:64,95:65,96:66,97:66,98:67,99:68,100:69,101:70,102:70,103:70,104:70,105:71,106:71,107:72,108:73,109:73,110:74,111:75,112:75,113:76,114:77,115:77,116:78,117:78,118:79,119:80,120:81,121:82,122:82,123:83,124:84,125:85,126:86,127:86,128:87,129:88,130:89,131:90,132:90,133:90,134:90,135:90,136:91,137:91,138:92,139:92,140:92,141:92,142:93,143:93,144:93,145:94,146:95,147:95})
assert len(R4)==143 and R4[142]==58 and R4[140]==57
assert len(R5)==117 and R5[115]==67 and R5[116]==68
assert len(R6)==70 and R6[-1]==48
PROBLEMS={4:(143,59,dict(enumerate(R4)),2),5:(117,69,dict(enumerate(R5)),3),6:(148,96,B6,2)}

def aps(n,k):
    return [[a+i*d for i in range(k)] for d in range(1,(n-1)//(k-1)+1) for a in range(1,n-(k-1)*d+1)]

class Formula:
    def __init__(self,n):
        self.nv=n+1;self.true=n+1;self.clauses=[[self.true]]
        self.counters=[]
    def fresh(self):
        self.nv+=1;return self.nv
    def add(self,*lits):
        s=set(lits)
        if self.true in s or any(-x in s for x in s):return
        s.discard(-self.true); self.clauses.append(sorted(s,key=lambda x:(abs(x),x)))
    def counter(self,xs,target):
        tab=[[self.true]]
        for i,x in enumerate(xs,1):
            prev=tab[-1]; row=[self.true]
            for j in range(1,min(i,target+1)+1):
                a=prev[j] if j<len(prev) else -self.true
                b=prev[j-1]
                z=self.fresh();row.append(z)
                # z <-> a OR (b AND x).
                self.add(-a,z);self.add(-b,-x,z)
                self.add(-z,a,b);self.add(-z,a,x)
            tab.append(row)
        self.counters.append((xs,tab))
        def p(i,j):
            if j<=0:return self.true
            return tab[i][j] if j<len(tab[i]) else -self.true
        return p

def encode(n,k,target,bounds,pivot,case):
    f=Formula(n); edges=aps(n,k)
    for edge in edges:f.add(*(-x for x in edge))
    # All admissible sets have an orientation satisfying this clause.
    f.add(pivot,-(n+1-pivot)); f.add(pivot if case else -pivot)
    for d in (1,2,3):
        for res in range(1,d+1):
            xs=list(range(res,n+1,d)); m=len(xs)
            p=f.counter(xs,target)
            if d==1:f.add(p(m,target));f.add(-p(m,target+1))
            # For every window, its affine image is itself k-AP-free.
            # Only retain the longest known window for each cardinality bound.
            best={}
            for L,R in bounds.items():
                if k<=L<=m and R<min(L,target):best[R]=max(best.get(R,0),L)
            for R,L in sorted(best.items()):
                for a in range(m-L+1):
                    end=a+L
                    for t in range(min(a,target-R)+1):
                        # If a prefix through end has >=t+R+1 selected, the
                        # prefix before this window has >=t+1 selected.
                        f.add(-p(end,t+R+1),p(a,t+1))
    return f,edges

def validate_encoding():
    # Enumerate every Boolean assignment of a miniature instance and evaluate
    # the auxiliary counters directly, not with the SAT solver.
    n,k,target=8,3,4; bounds={3:2,4:3,5:4}; pivot=2
    for case in (0,1):
        f,edges=encode(n,k,target,bounds,pivot,case)
        for mask in range(1<<n):
            val={i:bool(mask>>(i-1)&1) for i in range(1,n+1)};val[f.true]=True
            for xs,tab in f.counters:
                total=0
                for x,row in zip(xs,tab[1:]):
                    total+=val[x]
                    for j,z in enumerate(row[1:],1):val[z]=total>=j
            good=all(any(val[abs(l)]==(l>0) for l in cl) for cl in f.clauses)
            expected=(mask.bit_count()==target and val[pivot]==bool(case) and
                      (val[pivot] or not val[n+1-pivot]) and
                      all(not all(val[x] for x in e) for e in edges))
            for d in (1,2,3):
                for res in range(1,d+1):
                    xs=list(range(res,n+1,d))
                    for L,R in bounds.items():
                        for a in range(len(xs)-L+1):
                            expected=expected and sum(val[x] for x in xs[a:a+L])<=R
            assert good==expected,(case,mask,good,expected)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--k',type=int,choices=PROBLEMS,required=True)
    parser.add_argument('--case',type=int,choices=[0,1],required=True);parser.add_argument('--encode-only',action='store_true')
    a=parser.parse_args();validate_encoding()
    n,target,b,pivot=PROBLEMS[a.k];f,edges=encode(n,a.k,target,b,pivot,a.case)
    out=Path('result')/f'case-{a.case}';out.mkdir(parents=True,exist_ok=True)
    cnf=out/'frontier.cnf'
    with cnf.open('w') as file:
        file.write(f'p cnf {f.nv} {len(f.clauses)}\n')
        for cl in f.clauses:file.write(' '.join(map(str,cl))+' 0\n')
    record=dict(k=a.k,n=n,target=target,case=a.case,pivot=pivot,variables=f.nv,clauses=len(f.clauses),status='UNKNOWN',solver='Cadical195')
    def save():
        (out/'result.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record),flush=True)
    save()
    if a.encode_only:return
    from pysat.solvers import Solver
    started=time.monotonic()
    with Solver(name='cd195',bootstrap_with=f.clauses,with_proof=True) as solver:
        answer=solver.solve()
        record['seconds']=time.monotonic()-started;record['statistics']=solver.accum_stats()
        if answer:
            S={v for v in solver.get_model() if 1<=v<=n}
            assert len(S)==target and all(not set(edge)<=S for edge in edges)
            record.update(status='SAT',witness=sorted(S))
        else:
            record['status']='UNSAT';proof=solver.get_proof()
            if proof is None:record['proof']='not available'
            else:(out/'frontier.drat').write_text('\n'.join(proof)+'\n',encoding='ascii')
        save()
if __name__=='__main__':main()

