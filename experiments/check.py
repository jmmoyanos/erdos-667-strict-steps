"""Check a certificate with exact rational arithmetic, independently of pack.py."""
import csv
import sys
from fractions import Fraction as Q


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(path):
    sizes = (100, 1000, 4096, 20000)
    counts = dict.fromkeys(sizes, 0)
    ends = {p: p - 2 for p in sizes}
    with open(path, newline="", encoding="utf-8") as source:
        data = csv.reader(source)
        require(next(data) == ["p", "sample", "h", "r0", "r1"], "header")
        for line, row in enumerate(data, 2):
            p, i, h, a, b = map(int, row)
            require(p in sizes and 0 <= i < 4096 and 0 <= h < p, line)
            require(ends[p] <= a < b < p*(p-1)//2, line)
            # A strictly smaller open interval. Any irrational beta in it works.
            L = (i + Q("0.414213562373095048801")) / 4096
            R = (i + Q("0.414213562373095048802")) / 4096
            small, large = L, R
            # Direct recursion on the remaining target size, without J or K.
            size = p - h
            penalty = 5
            while True:
                digit = 1 // large + 1
                if digit > size - 1:
                    break
                require((digit-1)*large <= 1 <= digit*small, line)
                remainder = size - digit*((size - 1)//digit)
                penalty += 1 + large * remainder
                size = (size - 1)//digit
                small, large = digit*small - 1, digit*large - 1
            edge_floor = (p-h)*(1+L) - penalty + sum(range(p-h, p))
            require(edge_floor > a, line)
            require((p-1)*(1+h+R) < b+1, line)
            ends[p] = b
            counts[p] += 1
    for p, count in counts.items():
        require(count > 0, p)
        print(f"p={p}  disjoint windows={count}")


if __name__ == "__main__":
    verify(sys.argv[1])
