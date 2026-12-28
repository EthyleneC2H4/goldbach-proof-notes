"""An exact-integer jump check for the initial BMOR AP psi range.

Usage: python3 check_ap.py > result.json. Only the Python standard library
is needed. Bounds are proved/checked with integers. Human-readable decimal
output is obtained with an integer square root rounded upwards.
"""
from math import gcd, isqrt
import json

X = 10**6
S = 1 << 44
TERMS = 15
QLO, QHI = 3, 105


def log_ratio(a, b):
    """Enclose S * log((b+a)/(b-a)), for 0 <= 3a <= b."""
    assert 0 <= 3*a <= b and b > 0
    if a == 0:
        return 0, 0
    u, v = a, b
    low = 0
    for k in range(TERMS):
        low += (2*S*u) // ((2*k+1)*v)
        u *= a*a
        v *= b*b
    # Each omitted fractional part is in [0,1), and the remaining
    # power series is <= (9/4) * (1/3)^(2 TERMS + 1) / (2 TERMS + 1).
    assert 9*S <= 4 * 3**(2*TERMS+1) * (2*TERMS+1)
    return low, low + TERMS + 1


def prime_powers():
    is_prime = bytearray([1]) * (X+1)
    is_prime[0:2] = bytes(2)
    for j in range(2,isqrt(X)+1):
        if is_prime[j]:
            is_prime[j*j::j] = bytes((X-j*j)//j+1)
    l2, u2 = log_ratio(1, 3)
    jumps = []
    for p in range(2,X+1):
        if not is_prime[p]:
            continue
        k = p.bit_length()-1
        z = 1 << k
        lo, hi = log_ratio(p-z,p+z)
        lo += k*l2
        hi += k*u2
        n = p
        while n <= X:
            jumps.append((n,lo,hi))
            n *= p
    jumps.sort()
    assert all(a[0] < b[0] for a,b in zip(jumps,jumps[1:]))
    return sum(is_prime), jumps


def rounded_sqrt(num,den,scale=10**9):
    floor = isqrt((num*scale*scale)//den)
    val = floor + int(floor*floor*den < num*scale*scale)
    return f'{val // scale}.{val % scale:09d}'


def check_modulus(q, jumps):
    cop = [gcd(a,q) == 1 for a in range(q)]
    phi = sum(cop)
    lo, hi = [0]*q, [0]*q
    checked = 0
    worst = (0,1)
    where = None
    def compare(n,a,delta,side):
        nonlocal checked, worst, where
        checked += 1
        # The absolute upper bound is the larger of two one-sided bounds.
        if delta <= 0:
            return
        num, den = delta*delta, (S*phi)**2 * n
        if 4*num > 7*den:
            raise ArithmeticError((q,n,a,side,delta))
        if num*worst[1] > den*worst[0]:
            worst = num,den
            where = dict(n=n,a=a,side=side,signed_scaled_delta=delta)
    for a in range(q):
        if cop[a]:
            compare(1,a,S,'start')
    used = 0
    for n,low,high in jumps:
        a = n % q
        if cop[a]:
            compare(n,a,n*S-phi*lo[a],'left')
            lo[a] += low
            hi[a] += high
            compare(n,a,phi*hi[a]-n*S,'right')
            used += 1
    for a in range(q):
        if cop[a]:
            compare(X,a,X*S-phi*lo[a],'end')
    assert checked == 2*(used+phi)
    return dict(q=q,phi=phi,used=used,checks=checked,
                ceiling=rounded_sqrt(*worst),worst=where,square_bound=worst)


def main():
    pi,jumps = prime_powers()
    rows = [check_modulus(q,jumps) for q in range(QLO,QHI+1)]
    best = rows[0]
    for r in rows[1:]:
        a,b = r['square_bound']
        v,w = best['square_bound']
        if a*w > b*v:
            best = r
    assert 4*best['square_bound'][0] == 7*best['square_bound'][1]
    assert (best['q'],best['worst']['n'],best['worst']['a'],best['worst']['side']) == (6,7,1,'left')
    res = dict(status="PASS",coefficient_square="7/4",X=X,scale=S,terms=TERMS,prime_count=pi,prime_power_count=len(jumps),
               scanned=(QHI-QLO+1)*len(jumps),retained=sum(r['used'] for r in rows),
               residues=sum(r['phi'] for r in rows),checks=sum(r['checks'] for r in rows),
               peak=best,all_moduli=rows)
    print(json.dumps(res,indent=2))


if __name__ == '__main__':
    main()
