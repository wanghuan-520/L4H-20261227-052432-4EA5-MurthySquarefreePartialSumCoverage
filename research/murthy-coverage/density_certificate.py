"""An exact rational certificate for the strengthened coverage density."""
from fractions import Fraction
from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


limit = 5000
primes = [p for p in range(2, limit + 1) if prime(p)]
partial_c2 = prod(Fraction(p*p - 2, p*p) for p in primes)
# The finite product is an upper bound for c2. The c3 tail is at least 1 - 3/limit.
partial_c3 = prod(Fraction(p*p - 3, p*p) for p in primes)
all_layer_lower = (15 * Fraction(113, 355)**2 - 2 * partial_c2
                   + Fraction(1, 2) * (1 - Fraction(3, limit)) * partial_c3)
assert all_layer_lower > Fraction(2343, 2500)
print(f"primes={len(primes)} largest_prime={primes[-1]} cutoff={limit}")
print(f"certified lower bound rounded to six decimals: {float(all_layer_lower):.6f}")
print("exact rational certificate: lower > 2343/2500")
