"""Finite construction checks. Python 3, standard library only. Run without -O."""
from itertools import combinations
from math import comb, isqrt


def check(R, modulus=None):
    even = modulus is not None
    if even:
        q = isqrt(R) - 1
        def add(x, y):
            return x ^ y

        def mul(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                x <<= 1
                if x >= R:
                    x ^= modulus
                y >>= 1
            return z
    else:
        p = isqrt(R)
        assert p*p == R and all(p % m for m in range(2,isqrt(p)+1))
        q = p-1
        # F_p[x] / (x^2 - d) with d a nonsquare. Encode a+bx as a+pb.
        squares = {m*m % p for m in range(p)}
        d = next(m for m in range(1,p) if m not in squares)

        def add(x, y):
            return (x+y)%p + p*((x//p+y//p)%p)

        def mul(x, y):
            b,a = divmod(x,p)
            f,c = divmod(y,p)
            return (a*c+d*b*f)%p + p*((a*f+b*c)%p)

    T = range(R)
    times = [[mul(a, t) for t in T] for a in T]
    assert all(sorted(row) == list(T) for row in times[1:])
    N = R**2 - 1
    assert (R-1) % q == 0
    s = N // q
    group = [i//q for i in range(N)]
    v = q*s
    assert s >= 2*q*q and N-q < v <= N and group.count(-1) == N-v
    assert all(group.count(i) == q for i in range(s))
    m = comb(v, 2) + v
    base = s + comb(s, 2)*q*q
    costs = []
    for quadratic in (False, True):
        used = bytearray(N*N)
        degree = [0]*N
        k = R + int(quadratic)
        raw = good = 0
        for a in T:
            for b in T:
                if not quadratic and a == b == 0:
                    continue
                finite = [add(times[a][t], b) for t in T]
                if quadratic:
                    finite = [add(z, times[t][t]) for t,z in enumerate(finite)]
                    if 0 in finite:
                        continue
                raw += 1
                if quadratic and not a:
                    continue
                block = [t*(R-1)+y-1 for t,y in enumerate(finite+[a]) if y]
                assert len(block) == k
                labels = {group[x] for x in block}
                assert len(labels) == k
                good += 1
                for x in block:
                    degree[x] += 1
                for x,y in combinations(block, 2):
                    assert group[x] != group[y] and x < y and not used[x*N+y]
                    used[x*N+y] = 1
        assert raw == (comb(R,2) if quadratic else N)
        covered = used.count(1)
        assert covered == good*comb(k,2)
        cost = s + good + q*q*comb(s,2) - covered
        assert cost == base - good*(comb(k,2)-1)
        if quadratic:
            assert s + k - 1 < comb(k,2)-1 and v <= k*(k-2)
            if even:
                assert set(degree) == {R//2}
                assert sum(comb(d,2) for d in degree) == comb(good,2)
        elif even:
            assert covered == comb(R+1,2)*(R-1)**2
        if quadratic and not even:
            assert 2*good == (R-1)**2
        else:
            assert good == raw
        costs.append((good,cost))
    if even:
        row = f"| {R} | {v+s:,} | {m:,} | {costs[0][1]:,} | {costs[1][1]:,} |"
        from pathlib import Path
        for lang in ('en','es'):
            assert row in (Path(__file__).resolve().parents[1]/f'01_manuscript/support-{lang}.md').read_text(encoding="utf8")
    print(f"PASS R={R}, q={q}, s={s}, v={v}, n0={v+s}, m0={m}")
    print(f"  linear blocks={costs[0][0]}, p_R <= {costs[0][1]}")
    print(f"  quadratic blocks={costs[1][0]}, p_(R+1) {'=' if even else '<='} {costs[1][1]}")
    print(f"  mixed bound gives p_(R+1) >= {base-comb(R,2)*(comb(R+1,2)-1)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check(16, 0x13)
    check(64, 0x43)
    for prime in (5, 7):
        check(prime**2)
