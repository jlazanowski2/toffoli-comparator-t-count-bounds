"""Check the numerical comparisons in the fair-measurement draft, using integers."""
from math import comb


def eligible(s, d):
    """Count all schedules with at least 2*d anticommuting choices."""
    return sum(comb(s, j) for j in range(2 * d, s + 1))


def check():
    n = 64
    d = n - 2
    twice_required = 2 ** (d + 2) - 1
    linear = (4419 * d) // 2000 + 1
    # Cross-check each binomial sum with a Pascal recurrence on counts.
    row = [1]
    for s in range(140):
        count = eligible(s, d)
        if count != sum(row[2 * d:]) or (2 * count < twice_required) != (s < 139):
            raise ArithmeticError(f"Unexpected count at s={s}")
        row = [x + y for x, y in zip([0] + row, row + [0])]
    if eligible(138, d) != 5_925_821_906_260_232_192:
        raise ArithmeticError("The count in the paper differs")
    if 11**4419 >= 200**2000 or linear != 137:
        raise ArithmeticError("The linear comparison failed")
    print("n=64, d=62. Single denominator 124. Linear bound 137.")
    print("Eligible schedules at s=138, both parities:", eligible(138, d))
    print("Direct counting excludes all budgets below 139. Attainability is open here.")


if __name__ == "__main__":
    check()
