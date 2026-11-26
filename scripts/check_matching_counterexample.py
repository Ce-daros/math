"""Verify the chord antipodalisation counterexample using integer arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import isqrt

SCALE = 10**10


class Interval:
    """The closed interval [lo / SCALE, hi / SCALE]."""

    def __init__(self, lo: int, hi: int):
        if lo > hi:
            raise ValueError("reversed interval")
        self.lo, self.hi = lo, hi

    @classmethod
    def rational(cls, a: Fraction):
        n, d = (a * SCALE).as_integer_ratio()
        return cls(n // d, -(-n // d))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, -(-max(products) // SCALE))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("division requires a positive lower bound")
        inv = Interval(SCALE**2 // other.hi, -(-SCALE**2 // other.lo))
        return self * inv

    def sqrt(self):
        return Interval(isqrt(max(0, self.lo * SCALE)), isqrt(max(0, self.hi * SCALE)) + 1)

    def __repr__(self):
        return f'[{self.lo}/{SCALE}, {self.hi}/{SCALE}]'


def point(a, b, q):
    """Lift (a / q, b / q) to the unit sphere by inverse stereographic projection."""
    d = q * q + a * a + b * b
    numerators = (2 * q * a, 2 * q * b, q * q - a * a - b * b)
    if sum(n**2 for n in numerators) != d**2:
        raise ValueError("point is off the unit sphere")
    return tuple(Interval.rational(Fraction(n, d)) for n in numerators)


def sub(a, b):
    return tuple(ai - bi for ai, bi in zip(a, b))


def cross(a, b):
    ax, ay, az = a
    bx, by, bz = b
    return ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx


def fold_sum(values):
    return sum(values, Interval(0, 0))


def dot(a, b):
    return fold_sum(ai * bi for ai, bi in zip(a, b))


def norm(a):
    return dot(a, a).sqrt()


def unit(a):
    length = norm(a)
    return tuple(x / length for x in a)


def score(points):
    """Enclose the sum of determinant squares divided by double-area cubes."""
    terms = []
    for vertices in combinations(points, 4):
        a, b, c, d = vertices
        det = dot(sub(b, a), cross(sub(c, a), sub(d, a)))
        area2 = fold_sum(
            norm(cross(sub(q, p), sub(r, p))) for p, q, r in combinations(vertices, 3)
        )
        terms.append(det * det / (area2 * area2 * area2))
    return fold_sum(terms)


def matchings(labels):
    if not labels:
        yield ()
        return
    for i in range(1, len(labels)):
        for remainder in matchings(labels[1:i] + labels[i + 1 :]):
            yield ((labels[0], labels[i]),) + remainder


def antipodalised(points, matching):
    axes = [unit(sub(points[i], points[j])) for i, j in matching]
    return [v for a in axes for v in (a, tuple(-x for x in a))]


if __name__ == "__main__":
    inputs = ((-33, -2), (-29, 1), (-3, -2), (-6, -2), (9, 1), (12, 0))
    points = [point(a, b, 40) for a, b in inputs]
    original = score(points)
    print("original:", original)
    if 100 * original.lo <= SCALE:
        raise ValueError("original score did not exceed 1/100")

    pairs = list(matchings(tuple(range(6))))
    if len(pairs) != 15 or len(set(pairs)) != 15:
        raise ValueError("the enumeration did not yield 15 distinct matchings")
    for matching in pairs:
        result = score(antipodalised(points, matching))
        print(matching, result)
        if 2000 * result.hi >= 19 * SCALE:
            raise ValueError("antipodalised score did not stay below 19/2000")
