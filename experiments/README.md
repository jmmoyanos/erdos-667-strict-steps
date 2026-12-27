# Finite checks for Erdős 667

Run these commands from the directory containing this file. Only the Python
standard library is used. The recorded run used Python 3.14.7, macOS arm64,
27 December 2026. Both programs are deterministic. They require no network,
external inputs or random seed. The second command compares the full output
with the archived CSV.

```sh
python3 -B pack.py > replay.csv
cmp windows.csv replay.csv
python3 -B check.py replay.csv
```

| p | Disjoint intervals certified |
| ---: | ---: |
| 100 | 56 |
| 1000 | 520 |
| 4096 | 1983 |
| 20000 | 8273 |

Each row of the CSV gives $p$, sample index $i$, neighbourhood depth $h$
and two complementary edge budgets $r_0,r_1$. It witnesses at least one
strict step indexed by $s$ in $[r_0,r_1)$, hence at $q=\binom p2-s-1$.
The intervals for a given $p$ do not overlap. These are lower bounds on the
number of strict steps. The experiment neither identifies their exact
locations nor proves the asymptotic theorem.

## Two separate calculations

1. The generator uses 4096 slopes with $0\le i<4096$, enclosing
   $(i+\sqrt2-1)/4096$ by rounding the numerator to 20 decimal places
   outwards. It propagates both endpoints with integer arithmetic, ignoring
   ambiguous samples, and bounds $D(p,\beta)$ from above. For each
   $h=0,\ldots,10$ it uses the clique contribution and the random graph
   bound of the note. It packs the resulting intervals in earliest-finish
   order.
2. The checker reads only the CSV. It uses rational endpoints inside each
   sampled interval. Any irrational slope between those endpoints suffices.
   It applies the induction in Lemma 1 directly starting with $P=p-h$.
   At each nonterminal stage it adds the actual upper bound
   $1+\beta(P-u\lfloor(P-1)/u\rfloor)$ on the loss and updates the target
   to $\lfloor(P-1)/u\rfloor$. The terminal case costs at most 5, as does
   any earlier collision (all additional penalties are positive).
   The checker tests the lower edge guarantee strictly above $r_0$,
   $(p-1)(1+h+\beta)<r_1+1$, the admissible range and disjointness.
   It raises an exception on failure.

These computations depend on the mathematical lemmas in the note. No graph
exponent is estimated from small graphs. A reader can discard this entire
directory without affecting the proof.
