"""Standalone exact checks for the fixed-fraction theorem.

The existence argument and the integral estimates are in the proof. Here
we check their arithmetic, exercise the character construction on a small
inconsistent system, test the Fourier identity by exact finite sums, and
exhaust the two-bit ranking gadget. No data files or imports outside the
standard library are needed. Run with Python 3.10 or later.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt


def check(truth, where):
    if not truth:
        raise ArithmeticError(where)


def constants():
    a, beta, gamma = 10**9, F(1, 10**8), F(1, 10**7)
    # r >= 9N/10^6 for N >= 10^6. M=5N.
    ratio = F(4 * 4**(6 - 4) * 3**5, 50000)
    check(ratio < F(1, 3) and ratio / (1-ratio) < 1, "row union bound")
    check(6 * (beta + gamma) * 5 <= F(9, 10**6), "truncation degree")
    check(2**4 < (64*9)**2, "right sides")
    check(F(1, 64) + F(4, 64) < F(1, 8), "grid hit probability")
    check(2*(F(1, 2)-F(1, 8))**2 >= F(1, 4), "grid exponent")
    check(F(1, 2)+F(1, 32) < 1 and 1-F(1, 32) > F(1, 2),
          "net rounding")
    check(4-F(1) - 2*F(1, 2) >= 1, "common good groups")
    check(F(2*8**2, 16) == 8, "bad frequency constant")
    # P=X^(100s). X=1000asBCq dominates 2, s, a, B, C, q and
    # 1/beta. For each inequality the left is bounded by X^(i*s+j).
    # Check that i*s+j <= 100s for EVERY s >= 9.
    powers = {
        "64BC": (0, 3),
        "16s^4(a+1)^2": (0, 1+4+2),
        "2^(2s) * 8B^2 s": (2, 1+2+1),
        "2s(2a+200)": (0, 3),
        "7q": (0, 2),
        "2C^2(2a+11)": (0, 4),
        "2Bq": (0, 3),
        "2C/beta": (0, 3),
        "s(2a+5)": (0, 2),
    }
    for name, (i, j) in powers.items():
        check(i <= 100 and (100-i)*9 >= j, name)
    # Exponents after taking the product of the bounds in (8)-(12).
    volume = (a-1)*(1-beta)-1
    trunc = (a-2)*gamma-1
    check(volume >= a-12 and trunc >= 90, "Fourier powers")
    # Lose one power to q^N and one to the sum of coefficients 3+2+1.
    check(min(a-12+90, (2*a+200)//2, 2*a+200)-2 >= a+70,
          "conditional signed error")
    check(a+5+1 < a+70 and 2*a+4+1 < 2*a+10, "correction margins")
    # n/(JL) <= (1+1/s)(1+1/(2s))+1/s for s >= 9.
    check(1 + F(1, 2) + F(1, 18) + 1 <= 3 and 8-3 >= 4, "padding")
    check(F(1, 4) + F(1, 4) == F(1, 2), "score after uniform mixing")
    # Illustrate the multiplier separation and the prime choice exactly.
    for s in (9, 16, 32):
        k = 64*s
        b = factorial(k)
        q = k+1
        while any(q % i == 0 for i in range(2, isqrt(q)+1)):
            q += 1
        check(all(b % i == 0 for i in range(1, k+1)), "divisibility")
        check(b % q != 0 and (b * pow(b, -1, q)) % q == 1, "unit")
        d = 128*s / beta
        check(d.denominator == 1 and d*beta/2 == 64*s, "miss exponent")
    print("Parameter and exponent inequalities passed.")


def characters():
    # Toy system on the 21 edges of K7. Row i is the six edges
    # incident at vertex i. Odd total right side, alphabet 2, r=2.
    # Every edge assignment gives an even syndrome. Conversely any even
    # syndrome is realized using the edges of a star. All fibers have
    # equal size. Thus expectations can be enumerated on just 64 points.
    edges = list(combinations(range(7), 2))
    rows = [sum(1 << j for j, edge in enumerate(edges) if i in edge)
            for i in range(7)]
    def image(mask):
        v = 0
        for i, row in enumerate(rows):
            if mask >> i & 1:
                v ^= row
        return v
    def sign(mask):
        return (-1)**mask.bit_count()
    for m in range(1, 128):
        if m.bit_count() <= 4:
            check(image(m).bit_count() > 2*m.bit_count(), "boundary")
    short = [m for m in range(128) if m.bit_count() <= 2]
    moments = {image(m): sign(m & 1) for m in short}
    check(len(moments) == len(short), "uniqueness")
    # Exact Gram test by partitioning character indices into classes.
    low = [sum(1 << j for j in idx)
           for t in range(3) for idx in combinations(range(len(edges)), t)]
    remaining = set(low)
    while remaining:
        root = min(remaining)
        block = {i for i in remaining if (i ^ root) in moments}
        for i in block:
            for j in low:
                check(moments.get(i ^ j, 0) ==
                      moments[i ^ root]*moments.get(j ^ root, 0), "Gram block")
        remaining -= block
    mass = {y: F(sum(sign(m & (y ^ 1)) for m in short), 64)
            for y in range(128) if y.bit_count() % 2 == 0}
    check(sum(mass.values()) == 1 and min(mass.values()) < 0, "signed law")
    for m in range(128):
        check(sum(p*sign(m & y) for y, p in mass.items()) ==
              moments.get(image(m), 0), "character inversion")
    cost = {y: (y ^ 1).bit_count() for y in mass}
    check(min(cost.values()) == 1 and sum(mass[y]*cost[y] for y in mass) == 0,
          "integer cost gap in toy system")
    print("Finite character moments, Gram blocks and signed cost passed.")


def binomials():
    for ell in range(129):
        p = [0] + [comb(ell, i) for i in range(ell+1)] + [0]
        diff = sum(F((x-y)**2, x+y) for x, y in zip(p, p[1:]))
        check(diff == F(2 << ell, ell+1), "binomial gradient identity")
    # Exact finite Fourier test for (7). Use 4th roots of unity for
    # the two theta coordinates, 2nd roots for omega. For two hidden
    # fair bits and A=[[1,1],[1,2]], both grids avoid aliasing.
    # The unnormalized amplitude of each assignment is 1.
    A = ((1, 1), (1, 2))
    bits = list(product(range(2), repeat=2))
    def dot(x, y):
        return sum(i*j for i, j in zip(x, y))
    def ay(y):
        return tuple(dot(row, y) for row in A)
    counts = Counter(map(ay, bits))
    grid = list(product(range(4), repeat=2))
    for target in grid:
        total = 0
        for omega in bits:
            terms = Counter()
            for theta in grid:
                for y in bits:
                    power = dot(theta, target)-dot(theta, ay(y))-2*dot(omega, y)
                    terms[power % 4] += 1
            total += (terms[0]-terms[2])**2 + (terms[1]-terms[3])**2
        prob = F(total, len(grid)**2 * len(bits) * len(bits))
        check(prob == F(counts[target], len(bits)), "Fourier square")
    # Exact expansion into retained and omitted terms for a toy phase.
    for deltas in product((F(-1, 100), F(1, 100), F(0)), repeat=6):
        coeffs = [F(1)]
        value = F(1)
        for d in deltas:
            value *= 1+d
            coeffs = [x+d*y for x, y in zip(coeffs+[0], [0]+coeffs)]
        check(value == sum(coeffs), "product expansion")
        for t in range(7):
            check(abs(value-sum(coeffs[:t+1])) <= 2**6 * F(1, 100)**(t+1),
                  "uniform tail")
    print("Binomial gradients, Fourier amplitude and truncation passed.")


def rankings():
    # Five anchors 0..4 and bits 5,6 of colors 1,2. Check all rankings.
    seen = set()
    count = 0
    for order in permutations(range(7)):
        pos = {name: j for j, name in enumerate(order)}
        def before(i, j):
            return int(pos[i] < pos[j])
        def misplaced(i, j):
            return 1-before(j-1, i)+before(j, i)-before(1+j, i)+before(2+j, i)
        inv = sum(before(j, j-1) for j in range(1, 5))
        x, y = before(2, 5), before(2, 6)
        prod = x-before(6, 5)
        d1, d2 = misplaced(5, 1), misplaced(6, 2)
        if not inv:
            check(d1 in (0, 1) and d2 in (0, 1), "gap flags")
            check(abs(prod-x*y) <= d1+d2, "local penalty")
            if not (d1+d2):
                seen.add((x, y))
                check(prod == x*y, "intended product")
        for h in (-1, 1):
            # Q=2+h*x*y, norm bound on replaced score 2+2+2*5.
            z = 14
            score = 2+h*prod+d1+d2
            check(abs(score) <= z and score+(z+1)*inv >= 1, "anchor penalty")
        count += 1
    check(len(seen) == 4 and count == factorial(7), "coverage")
    print("Ranking identities and penalties passed for all 5040 orders.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def rays(rows):
    """All extreme rays of the full-dimensional pointed cone rows*x >= 0."""
    dim = len(rows[0])
    basis = [tuple(F(i == j) for j in range(dim)) for i in range(dim)]
    rank = 0
    remaining = []
    for row in rows:
        pivot = next((j for j in range(rank, dim) if dot(row, basis[j])), None)
        if pivot is None:
            remaining.append(row)
            continue
        basis[rank], basis[pivot] = basis[pivot], basis[rank]
        t = dot(row, basis[rank])
        basis[rank] = tuple(a/t for a in basis[rank])
        for j, w in enumerate(basis):
            if j == rank:
                continue
            scale = dot(row, w)
            if scale:
                basis[j] = tuple(a-scale*b for a, b in zip(w, basis[rank]))
        rank += 1
    check(rank == dim, "pointed cone")
    # Start with the dual basis to the selected independent inequalities.
    # Each bit mask gives the set of tight inequalities on a ray.
    active = {w: (1 << dim)-1-(1 << i) for i, w in enumerate(basis)}
    for step, row in enumerate(remaining, dim):
        new, plus, minus = {}, [], []
        for x, f in active.items():
            v = dot(row, x)
            if v == 0:
                new[x] = f + (1 << step)
            elif v > 0:
                plus.append((x, f, v))
                new[x] = f
            else:
                minus.append((x, f, v))
        for x, f, v in plus:
            for y, g, w in minus:
                common = f & g
                if common.bit_count() < dim-2:
                    continue
                if any(l != f and l != g and l & common == common
                       for l in active.values()):
                    continue
                raw = tuple(v*b-w*a for a, b in zip(x, y))
                new[raw] = common + (1 << step)
        active = new
    return list(active)


def ordering_cones():
    census = Counter()
    for n in range(3, 7):
        pairs = list(combinations(range(n), 2))
        masks = {sum(1 << i for i, (a, b) in enumerate(pairs) if p[a] > p[b])
                 for p in permutations(range(n))} - {0}
        # A disjoint union is the sum of its two smaller inequalities.
        minimal = sorted((m for m in masks
                          if not any(a & m == a and m-a in masks for a in masks)),
                         key=lambda m: (m.bit_count(), m))
        normals = rays([tuple((m >> i) & 1 for i in range(len(pairs)))
                        for m in minimal])
        for w in normals:
            support = {p for p, a in zip(pairs, w) if a}
            norm = sum(abs(a) for a in w)
            w = tuple(x/max(map(abs, w)) for x in w)
            check(norm and set(w) <= {-1, 0, 1}, "primitive normal")
            neg = sum(x < 0 for x in w)
            census[n, len(support), neg] += 1
            check(len(support) >= 3*neg, "cube clipping")
            if len(support) <= 3:
                check(len(set().union(*support)) <= 3, "triangle support")
            else:
                check(n == 6 and any(support.isdisjoint(combinations(t, 2))
                                     for t in combinations(range(n), 3)),
                      "three independent names")
    expected = {(n, 1, 0): comb(n, 2) for n in range(3, 7)}
    expected.update({(n, 3, 1): comb(n, 3) for n in range(3, 7)})
    expected.update({(6, 9, 2): 3, (6, 11, 3): 18})
    check(census == expected, "normal counts")
    print("Exact ordering cones for n=3 through 6 passed.")


def triangle_lp():
    pairs = list(combinations(range(6), 2))
    rows = [tuple(int(p == b) for p in pairs) for b in pairs]
    rows += [tuple(int(p in ((i, j), (j, k)))-int(p == (i, k)) for p in pairs)
             for i, j, k in combinations(range(6), 3)]
    perms = list(permutations(range(6)))
    maps = [[(pairs.index((i, j)), False) if i < j else (pairs.index((j, i)), True)
             for i, j in combinations(p, 2)] for p in perms]
    # Doubled coordinates and integer mixtures of rankings. A permutation
    # is the vector of positions. Indices in lexicographic order start at 0.
    certs = {
        "000000000000000": {0: 1},
        "102110110211000": {0:1, 150:3, 180:2, 186:1, 198:1, 246:3, 300:1,
                            375:1, 450:1, 498:3, 524:1, 546:3, 606:1},
        "010111121010110": {0:1, 34:1, 60:1, 72:1, 152:3, 216:3, 304:1,
                            339:1, 436:3, 466:1, 514:1, 576:1},
        "001101211110000": {0:1, 30:3, 48:3, 73:1, 96:3, 156:1, 224:1,
                            300:3, 348:3, 396:1, 450:1, 456:1}
    }
    seen, reps = set(), []
    for digits, weights in certs.items():
        x = tuple(F(int(i), 2) for i in digits)
        check(len(x) == 15 and all(0 <= dot(row, x) <= 1 for row in rows),
              "triangle feasibility")
        check(all(w > 0 for w in weights.values()), "mixture weights")
        for a, (i, j) in zip(x, pairs):
            val = F(sum(w for idx, w in weights.items() if perms[idx][i] > perms[idx][j]),
                    sum(weights.values()))
            bound = (F(0), F(1, 22), F(1, 18), F(1, 22))[len(reps)]
            check(abs(val-a) <= bound, "LP upper certificate")
        check(x not in seen, "distinct representatives")
        seen.update(tuple(1-x[i] if flip else x[i] for i, flip in pm) for pm in maps)
        reps.append(x)
    check(len(seen) == 1560, "triangle orbit sizes")
    for x in reps:
        active = []
        for row in rows:
            value = dot(row, x)
            if value == 0:
                active.append(row)
            elif value == 1:
                active.append(tuple(-i for i in row))
        for direction in rays(active):
            bounds = [(dot(row, x), dot(row, direction)) for row in rows]
            step = min((1-t)/v if v > 0 else -t/v for t, v in bounds if v)
            check(step > 0 and tuple(a+step*b for a, b in zip(x, direction)) in seen,
                  "vertex adjacency closed")
    # Lower certificate. Names a_i have indices 0..2, b_i indices 3..5.
    def price(i, j):
        return F(1, 2) if i//3 == j//3 or i % 3 == j % 3 else F(i >= 3)
    x = tuple(price(j, i) for i, j in pairs)
    check(x in seen, "fence feasibility")
    def cost(p):
        return sum((1 if i != j else -1) * p(i, 3+j)
                   for i in range(3) for j in range(3))
    low = min(cost(lambda i, j: int(p[i] < p[j])) for p in perms)
    check((low - cost(price))/9 == F(1, 18), "fence gap")
    print("All 1560 triangle vertices and exact LP certificates passed.")


if __name__ == "__main__":
    constants()
    characters()
    binomials()
    rankings()
    ordering_cones()
    triangle_lp()
    print("All checks passed.")
