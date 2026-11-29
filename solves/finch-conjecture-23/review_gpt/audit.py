"""Exact orbit check for the residue classes in Finch's Conjecture 23.
Written by the second referee (OpenAI GPT model, via the user), 2026-11-29. Saved verbatim."""
def audit(k):
    # Brent cycle detection. Base-three digits store the full k-term state.
    modulus = 3**(k-1)
    def step(state):
        rest = state % modulus
        return 3*rest + (state % 3 + (state // modulus)**2) % 3

    anchor, state = 1, step(1)
    power = period = 1
    while anchor != state:
        if power == period:
            anchor, power, period = state, 2*power, 0
        state = step(state)
        period += 1
    if period != 4:
        return period, None, None
    a = b = 1
    for _ in range(period):
        b = step(b)
    mu = 0
    while a != b:
        a, b = step(a), step(b)
        mu += 1

    state = 1
    previous_zero = None
    gaps = 0
    n = k
    while True:
        state = step(state)
        n += 1
        if state % 3 == 0:
            gaps = gaps + 1 if previous_zero == n-4 else 0
            previous_zero = n
            if gaps == (k+2)//4:
                return period, n, mu

if __name__ == "__main__":
    print("k,period,z,mu")
    for k in range(2, 101):
        if k % 4 in (2, 3):
            period, z, mu = audit(k)
            print(k, period, z, mu, sep=",", flush=True)
            if z is not None:
                assert z-mu == (9 if k == 2 else 6)
