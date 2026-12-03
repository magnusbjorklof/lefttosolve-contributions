"""Reproduce the counts and independent matrix checks in PrimeToeplitzMod8.md."""
from collections import Counter
from math import isqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [i for i, prime in enumerate(sieve) if prime]


def determinant_mod_eight(matrix):
    # All matrices tested are invertible modulo 2, so odd pivots suffice.
    n = len(matrix)
    determinant = 1
    for j in range(n):
        pivot_row = next(i for i in range(j, n) if matrix[i][j] % 2)
        if pivot_row != j:
            matrix[pivot_row], matrix[j] = matrix[j], matrix[pivot_row]
            determinant = -determinant
        pivot = matrix[j][j] % 8
        determinant = determinant * pivot % 8
        for i in range(j + 1, n):
            multiple = matrix[i][j] * pow(pivot, -1, 8) % 8
            for col in range(j + 1, n):
                matrix[i][col] = (matrix[i][col] - multiple * matrix[j][col]) % 8
    return determinant


def main():
    primes = primes_through(1_400_000)
    assert len(primes) >= 100_001
    counts = Counter()
    h = 0
    first = None
    direct_checks = 0
    for k in range(1, 50_001):
        h += primes[2 * k] % 4 == 1
        if k % 2:
            continue
        sign = -1 if (k - h) % 2 else 1
        residue = sign * (1 + 2 * h - k) % 8
        counts[residue] += 1
        if first is None and residue in (3, 5):
            first = 2 * k + 1
        if k <= 88:
            matrix = [
                [primes[abs(i - j)] + primes[2 * k - i - j]
                 - primes[k - i] * primes[k - j] for j in range(k)]
                for i in range(k)
            ]
            assert determinant_mod_eight(matrix) == residue
            direct_checks += 1
    assert (sum(counts.values()), counts[3] + counts[5], first, direct_checks) == (
        25_000, 12_642, 49, 44
    )
    print(f"{sum(counts.values()):,} orders tested; {counts[3] + counts[5]:,} excluded.")
    print(f"First excluded order {first}; {direct_checks} independent matrix checks.")


if __name__ == "__main__":
    main()
