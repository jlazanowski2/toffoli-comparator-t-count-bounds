"""Independent finite checks for the two preprints. Python 3.11+, standard library."""
from fractions import Fraction
from functools import cache
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("A numerical comparison failed")


@cache
def capacity(r, t, h):
    if t < 0:
        return Fraction(0)
    if r == 0:
        return Fraction(1, 2**h)
    stay = capacity(r - 1, t, h)
    return max(stay + capacity(r - 1, t - 1, h + 1),
               capacity(r - 1, t - 1, h), stay,
               capacity(r - 1, t, max(0, h - 1)))


def spectrum(k):
    """Enumerate all derivatives of z times the carry, then take Walsh transforms."""
    w = 1 << k
    n = 2*w*w
    phase = [-1 if i >= w*w and i % w + (i//w) % w >= w else 1 for i in range(n)]
    count = 0
    for a in range(n):
        values = [x*phase[i ^ a] for i, x in enumerate(phase)]
        stride = 1
        while stride < n:
            for base in range(0, n, 2*stride):
                for i in range(base, base + stride):
                    j = i + stride
                    values[i], values[j] = values[i]+values[j], values[i]-values[j]
            stride *= 2
        count += sum(x % (4*w) == 2*w for x in values)
    return count


def main():
    check(9**100 < 2**317 and 11**4419 < 200**2000)
    for k in range(2, 5):
        count = spectrum(k)
        check(count == (2**(k+2)-1)*2**(2*k))
        print("Comparator", k, "selected Pauli labels", count)
    for family, entries in (("Toffoli", (15, 33, 68, 139)), ("Comparator", (19, 37, 73, 144))):
        for size, floor in zip((8, 16, 32, 64), entries):
            d = size-2 if family == "Toffoli" else size
            threshold = Fraction(2**(d+2)-1, 2)
            for s in range(2*d, floor):
                check(capacity(s, s-2*d, 0) < threshold)
            check(capacity(floor, floor-2*d, 0) >= threshold)
            print(f"{family} {size} measurement-free lower bound {floor}")
    for s in range(140):
        total = sum(comb(s, j) for j in range(124, s+1))
        check((2*total < 2**64 - 1) == (s < 139))
        if s == 138:
            check(total == 5_925_821_906_260_232_192)
    print("64-qubit fair path lower bound 139. All finite checks passed.")


if __name__ == "__main__":
    main()
