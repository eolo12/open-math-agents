"""Reserve one odd prime power in an exact fixed-exponent search."""
from math import gcd, prod
from itertools import chain
from functools import lru_cache
from sympy import isprime, perfect_power, primerange
from upn_fixed_v2 import factors, is_prime_power

# Only divisibility matters. The verifier checks every supplied divisor.
P = 65537
SEEDS = {1: P+1, 2: P**2+1, 8: P**8+1,
         44: 201436673976566347860368119798882,
         48: 2468249416077248141043778,
         60: 59656831137536766799784155589917358671526078066,
         84: 4064739217718660494910781157908419506,
         100: 26839450452425832474211216442785669194808252882}


def search(a, p, step, first, source=None, fixed_components=(), known_sigma=None):
    # The reserved exponent is step times an odd positive integer >= first/step.
    assert a>0 and step>0 and first>0 and first % (2*step) == step
    assert factors(p) == {p: 1}
    initial_n, initial_s, slots = 2**a, 2**a+1, a
    for q in fixed_components:
        assert q>1 and len(factors(q))==1 and gcd(initial_n*p,q)==1
        initial_n *= q
        initial_s *= q+1
        slots -= ((q+1)&-(q+1)).bit_length()-1
    assert initial_s % p == 0 and p%4 == 1 and slots>=0
    if known_sigma is None: known_sigma = initial_s
    assert known_sigma>0 and initial_s % known_sigma==0
    forgotten = initial_s//known_sigma
    if source is None: source = p**step+1
    assert source > 0 and (p**step+1) % source == 0
    hidden = forgotten * ((p**step+1)//source)
    if hidden>1:
        for small in primerange(2,10001):
            while hidden % small == 0: hidden //= small

    @lru_cache(maxsize=4096)
    def extra_bases(value):
        if value==1:return 0
        if isprime(value) or perfect_power(value):return 1
        return 2

    stride = p**(2*step)
    found, nodes = set(), 0

    def visit(n, s, low, slots, minimum):
        nonlocal nodes
        nodes += 1
        gap = 2*n-s
        if gap<=0:return
        # S/N times (1+1/Q) must be <=2.
        while minimum*gap < s:
            minimum *= stride
        if minimum*gap == s:
            if slots == 0:
                candidate = n*minimum
                if prod(r**e+1 for r,e in factors(candidate).items())==2*candidate:
                    found.add(candidate)
            minimum *= stride
        if slots==0:return
        upper_gap = gap*minimum-s
        high=2*n*minimum*slots//upper_gap
        if low>high:return
        available=2*n
        required=(s//forgotten)*source
        g=gcd(available,required)
        required//=g
        while required%p==0:required//=p
        if gcd(required,n)>1:return
        demands=factors(required)
        if len(demands)>slots:return
        # Strip every prime that could already be paid by known bases.
        # The remaining divisor needs independently represented prime bases.
        rest = hidden
        shared = gcd(rest, n*p*required)
        while shared>1:
            rest //= shared
            shared = gcd(rest,shared)
        extra = extra_bases(rest)
        if extra:
            free = slots-len(demands)-extra
            if free<0:return
            floor = max(10001,low)
            top = s*(minimum+1)*(floor+1)**extra
            bottom = n*minimum*floor**extra
            for base,exponent in demands.items():
                power = base**exponent
                while power<low:power*=base
                top *= power+1
                bottom *= power
            if top*(low+1)**free < 2*bottom*low**free:return
        if slots==1:
            # The last r contributes exactly one factor 2. Every odd prime
            # in r+1 divides the unspent part of 2*n or is p.
            odd=available//g
            while odd%2==0:odd//=2
            vals=[1]
            for r,e in factors(odd).items():
                initial=vals[:]
                for j in range(1,e+1):
                    vals.extend(x*r**j for x in initial if 2*x*r**j <= high+1)
            options=[]
            for x in vals:
                while 2*x<=high+1:
                    if 2*x-1>=low:options.append(2*x-1)
                    x*=p
        elif len(demands)==slots:
            options=[]
            for r,e in demands.items():
                q=r**e
                while q<=high:
                    if q>=low:options.append(q)
                    q*=r
        else:
            # Bound a non-mandatory next component by reserving one
            # slot for each still-unrepresented required base.
            A, B = s*(minimum+1), n*minimum
            mandatory=[]
            for r,e in demands.items():
                q=r**e
                while q<low:q*=r
                A*=q+1
                B*=q
                while q<=high:
                    mandatory.append(q)
                    q*=r
            free=slots-len(demands)
            cap=high if 2*B<=A else min(high,2*B*free//(2*B-A))
            if free==1 and cap-low>200:
                # All other slots must go to the required bases.
                vals=[1]
                for r,e in list(factors(available//g).items())+[(p,None)]+[(r,None) for r in demands]:
                    if r==2:continue
                    old=vals[:]
                    power,j=r,1
                    while 2*power<=cap+1 and (e is None or j<=e):
                        vals.extend(x*power for x in old if 2*x*power<=cap+1)
                        power*=r;j+=1
                options=set(mandatory)|{2*x-1 for x in vals if 2*x-1>=low}
            else:
                options=chain(range(low,cap+1,2),(q for q in mandatory if q>cap))
        # If Q needs additional p factors, at least one remaining
        # numerator must supply a share of that valuation.
        debt=0
        ratio=minimum//gcd(minimum,s)
        while ratio>1:
            ratio//=p
            debt+=1
        divisor=p**((debt+slots-1)//slots)
        if divisor>1 and slots>1:
            donor_floor=2*divisor-1
            top=s*(minimum+1)*(donor_floor+1)
            bottom=n*minimum*donor_floor
            if top<2*bottom:
                non_donor_cap=2*bottom*(slots-1)//(2*bottom-top)
                options=(x for x in options if x<=non_donor_cap or (x+1)%divisor==0)
        for q in options:
            cost=((q+1)&-(q+1)).bit_length()-1
            if cost<=slots and q%p and gcd(n,q)==1 and is_prime_power(q):
                visit(n*q,s*(q+1),q+2,slots-cost,minimum)
    visit(initial_n,initial_s,3,slots,p**first)
    return nodes,sorted(found)


if __name__=="__main__":
    import sys
    assert search(2,5,1,1)[1] == [60]
    assert search(6,13,1,1)[1] == [87360]
    for step in map(int,sys.argv[1:] or SEEDS):
        print(step,search(16,P,step,step,SEEDS[step]),flush=True)
