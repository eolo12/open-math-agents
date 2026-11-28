"""Finite, reproducible SAT frontier experiment for Erdős 142.
Each run resolves one fixed target, with an explicit witness or a DRAT proof
of unsatisfiability. Bounds added to the SAT instance are from published OEIS
tables (and, for r_5(116), the explicitly verified witness plus r_5(115)=67).
"""
import argparse, json, pathlib, threading, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Latest relevant exact window bounds from the OEIS b-files consulted 2026-11-28.
# https://oeis.org/A003003/b003003.txt
# https://oeis.org/A003004/b003004.txt
# https://oeis.org/A003005/b003005.txt
# Our independent extension r_5(116)=68 is documented in research/oeis-a003004-116.
PROBLEMS = {
    4: (143, 59, [(142,58),(140,57),(137,56),(133,55),(131,54),(128,53),
                 (125,52),(121,51),(119,50),(113,49),(111,48)]),
    5: (117, 69, [(116,68),(115,67),(112,66),(108,65),(104,64),(93,63),
                 (92,62),(91,61),(90,60),(88,59),(87,58),(86,57),(85,56)]),
    6: (148, 96, [(147,95),(145,94),(144,93),(141,92),(137,91),(135,90),
                 (130,89),(129,88),(128,87),(127,86),(125,85),(124,84),
                 (123,83),(122,82),(120,81),(119,80),(118,79),(117,78),(115,77)]),
}

def progressions(n,k):
    return [(a,d, [a+i*d for i in range(k)])
            for d in range(1,(n-1)//(k-1)+1)
            for a in range(1,n-(k-1)*d+1)]

def encode(n,k,target,bounds):
    cnf=CNF(); pool=IDPool(start_from=n+1)
    vars=list(range(1,n+1))
    aps=progressions(n,k)
    for a,d,edge in aps: cnf.append([-x for x in edge])
    cnf.extend(CardEnc.equals(lits=vars,bound=target,vpool=pool,
                              encoding=EncType.totalizer).clauses)
    # Since the total is target, a window of size L with upper bound R
    # forces at least target-R chosen elements in the window complement.
    # This records the published extremal bounds and makes the endpoint
    # choices a consequence, rather than a heuristic restriction.
    for L,R in bounds:
        t=target-R
        if t<=0:continue
        for start in range(1,n-L+2):
            outside=list(range(1,start))+list(range(start+L,n+1))
            assert t<=len(outside),(L,R,target)
            cnf.extend(CardEnc.atleast(lits=outside,bound=t,vpool=pool,
                                       encoding=EncType.totalizer).clauses)
    return cnf,aps

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--k',type=int,choices=PROBLEMS,required=True)
    p.add_argument('--seconds',type=int,default=1380)
    args=p.parse_args();k=args.k;n,target,bounds=PROBLEMS[k]
    out=pathlib.Path('result');out.mkdir(exist_ok=True)
    cnf,aps=encode(n,k,target,bounds)
    cnf.to_file(str(out/'frontier.cnf'))
    record={'k':k,'n':n,'target':target,'published_window_bounds':bounds,
            'clauses':len(cnf.clauses),'variables':cnf.nv,
            'progressions':len(aps),'solver':'Glucose4','status':'UNKNOWN'}
    print(json.dumps(record),flush=True)
    started=time.monotonic()
    with Solver(name='g4',bootstrap_with=cnf.clauses,with_proof=True) as solver:
        timer=threading.Timer(args.seconds,solver.interrupt);timer.daemon=True;timer.start()
        try:answer=solver.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
        record['seconds']=time.monotonic()-started
        record['statistics']=solver.accum_stats()
        if answer is True:
            model=solver.get_model()
            S={v for v in model if 1<=v<=n}
            assert len(S)==target
            assert all(not set(edge)<=S for _,_,edge in aps)
            record.update(status='SAT',witness=sorted(S))
        elif answer is False:
            record['status']='UNSAT'
            proof=solver.get_proof()
            if proof is not None:
                (out/'frontier.drat').write_text('\n'.join(proof)+'\n',encoding='ascii')
            else: record['proof']='not available'
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
if __name__=='__main__':main()
