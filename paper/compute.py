"""Enumerate all orders of the six names in the fence."""
from fractions import Fraction
from itertools import product
from ouropen_emit import Emitter



from itertools import permutations
def score(p):
    return sum(1 if i != j else -1
               for i in range(3) for j in range(3)
               if p[i] < p[3+j])
assert min(map(score, permutations(range(6)))) == -1


def main():
    out = Emitter()
    sides = range(3)
    weights = {(i, j+3): 1 if i != j else -1
               for i, j in product(sides, repeat=2)}
    local = sum(w * (Fraction(1, 2) if i == j-3 else 0)
                for (i, j), w in weights.items())
    scores = [sum(w for (i, j), w in weights.items() if p[i] < p[j])
              for p in permutations(range(6))]
    gap = (min(scores) - local) / sum(map(abs, weights.values()))
    out.check('strict_gap', gap > 0)
    out.check('fence_minimum', min(scores) == -1)
    out.emit('orders', len(scores), note='Position permutations')
    out.emit('minimizers', scores.count(min(scores)),
             note='Orders attaining the least fence score')
    out.save()


if __name__ == '__main__':
    main()
