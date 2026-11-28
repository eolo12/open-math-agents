"""Alternative exact pseudo-Boolean model for Erdos 142 frontier values."""
import argparse, json, os, pathlib
from ap_split_sat import PROBLEMS, aps

def interval_constraints(n,k,bounds):
    # Any affine copy of [1,L] contains at most r_k(L) chosen points.
    # Retain only the longest available window for each bound whenever it fits.
    # Also retain minimal forbidden k-term progressions individually.
    cuts={tuple(edge):k-1 for edge in aps(n,k)}
    for d in range(1,(n-1)//(k-1)+1):
        maxL=(n-1)//d+1
        longest={}
        for L,R in bounds.items():
            if k<=L<=maxL and R<L:longest[R]=max(L,longest.get(R,0))
        for R,L in longest.items():
            for a in range(1,n-(L-1)*d+1):
                window=tuple(range(a,a+L*d,d))
                cuts[window]=min(R,cuts.get(window,R))
    return cuts

def validate_cuts(k,bounds):
    # Check exact small-window constants independently by exhaustive subsets.
    for n in range(1, min(15,max(bounds))+1):
        if n not in bounds:continue
        edges=[sum(1<<(x-1) for x in edge) for edge in aps(n,k)]
        best=max(mask.bit_count() for mask in range(1<<n)
                 if not any(mask&e==e for e in edges))
        assert best==bounds[n],(k,n,best,bounds[n])

def main():
    p=argparse.ArgumentParser();p.add_argument('--k',type=int,choices=PROBLEMS,required=True)
    p.add_argument('--seconds',type=int,default=1450)
    p.add_argument('--encode-only',action='store_true'); a=p.parse_args()
    n,target,bounds,pivot=PROBLEMS[a.k]
    validate_cuts(a.k,bounds)
    cuts=interval_constraints(n,a.k,bounds)
    print('CHECKED',a.k,len(cuts),'distinct cardinality constraints',flush=True)
    if a.encode_only:return
    from ortools.sat.python import cp_model
    out=pathlib.Path('result');out.mkdir(exist_ok=True)
    m=cp_model.CpModel();x={i:m.new_bool_var(f'x{i}') for i in range(1,n+1)}
    m.add(sum(x.values())==target)
    for window,R in cuts.items():m.add(sum(x[i] for i in window)<=R)
    # Reflection of an AP-free set is AP-free. At least one orientation
    # satisfies this inequality, so it does not change existence.
    m.add(x[pivot]>=x[n+1-pivot])
    # From r_k(n-1)=target-1, both endpoints must be selected.
    assert bounds[n-1]==target-1
    m.add(x[1]==1);m.add(x[n]==1)
    if a.k==5:
        assert bounds[n-2]==target-2
        m.add(x[2]==1);m.add(x[n-1]==1)
    if a.k==6:
        # If neither penultimate point is selected, the interior of length
        # n-4 has at most 93 points and the endpoints contribute at most two.
        assert bounds[n-4]+2<target
        m.add(x[pivot]==1)
    (out/'model.pbtxt').write_text(str(m.proto))
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=a.seconds
    solver.parameters.num_search_workers=min(4,os.cpu_count() or 1)
    solver.parameters.log_search_progress=True
    solver.parameters.random_seed=20261128
    rec=dict(k=a.k,n=n,target=target,constraints=len(cuts),status='UNKNOWN')
    def save():
        (out/'result.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
    save();status=solver.solve(m)
    rec['status']=solver.status_name(status);rec['statistics']=solver.response_stats()
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        S={i for i in x if solver.value(x[i])}
        assert len(S)==target and all(not set(edge)<=S for edge in aps(n,a.k))
        rec['witness']=sorted(S)
    if status==cp_model.INFEASIBLE:
        rec['caveat']='Solver infeasibility result; requires independent certificate before claiming an exact value.'
    save()
if __name__=='__main__':main()

