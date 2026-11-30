"""Dyadic tail tree at exact v2=20 restricted to 17**e with e >= 18.

Adds a 17-adic balance test at the leaves; see erdos1052-a20-17adic.md.
"""
from math import gcd, prod
from collections import Counter
from dyadic18 import split, disjoint_count, TRIAL, refine, SECOND_TRIAL
from upn_support import possible
from upn_tail_support import missing_tails, enough_bases
from upn_fixed_v2 import factors, is_prime_power
from upn_adic import best_ratio, vp

BITS = 65536


def emin(d):
    """Least e >= 18 with 2-adic class d (d<0: class at least -d)."""
    if d < 0:
        return max(18, -d)
    e = d
    while e < 18:
        e += 2*d
    return e


def primitive_order(p, d):
    """Is ord_p(17) = 2*d*t for an odd t > 1?"""
    if p in (2, 17):
        return False
    from sympy import n_order
    o = n_order(17, p)
    return o % (2*d) == 0 and (o//(2*d)) % 2 == 1 and o > 2*d


def extra_capacity(q, d):
    """Max of v17(q**f+1)-v17(q**d+1) over f = d*m, m odd, q**f < 2**BITS."""
    if d < 0 or q == 17 or (q**d+1) % 17:
        return 0
    limit = (BITS-1)//(d*(q.bit_length()-1))  # m*d*log2(q) < BITS
    k = 0
    while 17**(k+1) <= limit:
        k += 1
    return k



def verify(prefix, cutoff=32, debug=False, adic=True):
    if cutoff<2 or cutoff & (cutoff-1):
        raise ValueError("cutoff must be a power of two")
    n = 2**20 * prod(prefix)
    s = (2**20+1) * prod(q+1 for q in prefix)
    if s > 2*n:
        return 0, 0, {}
    if s == 2*n:
        return 0, 1, {}
    fixed = set(factors(n))
    gap=2*n-s
    low = max(prefix[-1]+2, ((s+gap-1)//gap)|1)
    allowance = 2*n//gcd(2*n,s)
    missing = s//gcd(2*n,s)
    if gcd(missing,n)>1:
        return 0,0,{}
    parity = int(allowance%3 != missing%3)
    if n%3 or not allowance%3 or not missing%3:
        raise ValueError("valuation at 3 must be exhausted")
    nodes = holes = 0
    counts=Counter()
    adic_cut=[0]
    zsig_cut=[0]

    def walk(todo, selected, rough, numerator, slots, refined=False):
        nonlocal nodes, holes
        nodes += 1
        debt = numerator//gcd(numerator,2*n)
        if gcd(debt,n)>1 or len(todo)>slots:
            return
        bases = set(selected)|todo
        anonymous = disjoint_count(rough,n*prod(bases))
        free = slots-len(todo)-anonymous
        if (len(bases)+anonymous+free)%2 != parity:
            free -= 1
        if free<0:
            return
        top,bottom=s,n
        for p in bases:
            v,e=debt,0
            while v%p==0:
                v//=p
                e+=1
            step=selected.get(p)
            e=max(e,1)
            if step and step<0:
                e+=-e%(-step)
                stride=-step
            elif step:
                e+=(step-e)%(2*step)
                stride=2*step
            else:
                stride=1
            q=p**e
            while q<low or gcd((q+1)//gcd(q+1,allowance),n)>1:
                if q.bit_length()>65536:
                    return
                q*=p**stride
            if q.bit_length()>65536:
                return
            top*=q+1
            bottom*=q
        floor=max((SECOND_TRIAL if refined else TRIAL)+1,low)
        top*=(floor+1)**anonymous
        bottom*=floor**anonymous
        mandatory_top,mandatory_bottom=top,bottom
        q=low
        forbidden=n*prod(bases)
        for i in range(free):
            if top*(q+1)**(free-i)<2*bottom*q**(free-i):
                return
            while gcd(q,forbidden)>1 or gcd((q+1)//gcd(q+1,allowance),n)>1 or not is_prime_power(q):
                q+=2
                if top*(q+1)**(free-i)<2*bottom*q**(free-i):
                    return
            top*=q+1
            bottom*=q
            q+=2
        if top<2*bottom:
            return
        if not todo:
            if not refined and rough:
                fresh=set()
                residues=[]
                for r in rough:
                    k,v=refine(r,SECOND_TRIAL)
                    fresh.update(k)
                    if v>1:
                        residues.append(v)
                walk(fresh-set(selected)-fixed,selected,tuple(residues),numerator,slots,True)
                return
            if adic and 17 in selected and 0 < selected[17] < 18 and not rough:
                # e = d*m with m odd and m >= 3 (e >= 18). For an odd prime
                # r | m, a primitive prime divisor of 17**(2*d*r)-1 divides
                # 17**e+1 (Zsigmondy) and has multiplicative order 2*d*r.
                # Unless a represented base has such an order, it is one more
                # base, consuming one free slot (all bases cost >= 1 slot).
                d17 = selected[17]
                if not any(primitive_order(p, d17) for p in bases|fixed):
                    if free < 1:
                        zsig_cut[0] += 1
                        return
            if adic and 17 in selected:
                carried = vp(numerator, 17)
                carried += sum(extra_capacity(q, d) for q, d in selected.items())
                need = emin(selected[17]) - carried
                if need > 0:
                    # Unknown components: free outside bases at >= low and
                    # anonymous rough bases at >= floor; each carrying j
                    # units of 17 is at least 2*17**j-1 (upn_adic.best_ratio).
                    slots_b = [low]*free + [floor]*anonymous
                    best = best_ratio(slots_b, need, 17) if slots_b else None
                    # mandatory_* already contain the anonymous blocks at floor;
                    # the dynamic program replaces those factors.
                    base_top = mandatory_top//(floor+1)**anonymous
                    base_bottom = mandatory_bottom//floor**anonymous
                    if best is None or base_top*best.numerator < 2*base_bottom*best.denominator:
                        adic_cut[0] += 1
                        return
            support=n*prod(bases)*prod(rough)
            tails=missing_tails(selected,support,65536)
            if not enough_bases(tails,free,65536):
                return
            if free in (1,2):
                if not possible(n,s,low,mandatory_top,mandatory_bottom,support,numerator,
                                free,floor,slots-anonymous,65536,tails,inside=bool(rough)):
                    return
            holes+=1
            counts[free]+=1
            if debug:
                print("LEAF",sorted(selected.items()),rough,free,slots,low,
                      "mandatory gap",(2*mandatory_bottom-mandatory_top)>0,
                      "tails",tails,"pole",mandatory_top//max(1,2*mandatory_bottom-mandatory_top),
                      "min components",[(p,selected[p]) for p in sorted(selected)],flush=True)
            return
        p=max(todo)
        d,q=1,p
        while q.bit_length()<=65536:
            if d==cutoff:
                walk(todo-{p},selected|{p:-d},rough,numerator,slots-1,refined)
                break
            f=q+1
            if gcd(f//gcd(f,allowance),n)==1:
                known,r=split(f)
                need=(todo|known)-set(selected)-fixed-{p}
                cost=(f & -f).bit_length()-1
                # Newly added blocks only have the original trial floor.
                walk(need,selected|{p:d},rough+((r,) if r>1 else ()),numerator*f,slots-cost,False)
            d*=2
            q*=q

    walk(set(factors(missing)),{},(),s,21-((s&-s).bit_length()-1))
    if debug:
        print('adic cuts',adic_cut[0],'zsigmondy cuts',zsig_cut[0])
    return nodes,holes,dict(counts)
