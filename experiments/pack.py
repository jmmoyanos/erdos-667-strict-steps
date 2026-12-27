"""Generate disjoint intervals witnessing strict steps in Erdos 667."""
from math import isqrt

SAMPLES = 4096
UNIT = 10**20
DEN = SAMPLES * UNIT
OFFSET = isqrt(2 * UNIT**2) - UNIT


def cost_bound(p, left, right):
    """Upper bound for D(p,beta) * DEN throughout an open slope interval."""
    product = 1
    total = 5 * DEN
    while True:
        # Irrational slopes. If the next digit is uncertain, skip the sample.
        u = DEN // right + 1
        if product * u > p:
            return total
        if u != (DEN - 1) // left + 1:
            return None
        left, right = u * left - DEN, u * right - DEN
        if left <= 0:
            return None
        total += 2 * DEN + right
        product *= u


def pack(p):
    candidates = []
    for i in range(SAMPLES):
        lo = i * UNIT + OFFSET
        hi = lo + 1
        cost = cost_bound(p, lo, hi)
        if cost is None:
            continue
        for h in range(11):
            clique = h * (p - h) + h * (h - 1) // 2
            lower = ((p - h) * (DEN + lo) - cost - 1) // DEN + clique
            upper = (p - 1) * ((h + 1) * DEN + hi) // DEN
            if p - 2 <= lower < upper < p * (p - 1) // 2:
                candidates.append((upper, lower, i, h))
    stop = p - 2
    for upper, lower, i, h in sorted(candidates):
        if lower >= stop:
            yield p, i, h, lower, upper
            stop = upper


if __name__ == "__main__":
    print("p,sample,h,r0,r1")
    for p in (100, 1000, 4096, 20000):
        for row in pack(p):
            print(*row, sep=",")
