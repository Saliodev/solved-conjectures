# Referee's independent check of Finch Conj. 23 (recurrence A). Written from the paper's definitions only.
# x_1..x_{k-1}=0, x_k=1, x_n = x_{n-1} + x_{n-k}^2 mod 3 (computed literally via squares, not via the b-trick
# for the direct small-k reference; the fast path uses x^2 = [x!=0], which is Lemma 1 and checked below).
import sys, time
import numpy as np
from math import ceil

def naive(k, L):
    x = [None] + [0]*(k-1) + [1]
    for n in range(k+1, L+1):
        x.append((x[n-1] + x[n-k]**2) % 3)
    return x

def naive_z_mu(k, L):
    x = naive(k, L); G = ceil((k-1)/4)
    z = None
    for end in range(k+1+4*G, L+1):          # Def 15/21 literally: run r=end-4G >= k+1
        r = end - 4*G
        if all(x[r+4*i] == 0 for i in range(G+1)) and all(x[n] != 0 for n in range(r+1, end) if (n-r) % 4):
            z = end; break
    # Def 22 literally: least mu>=0 with x_{n+4}=x_n for all n>mu (n+4<=L)
    bad = [n for n in range(1, L-3) if x[n+4] != x[n]]
    mu = 0 if not bad else max(bad)
    return x, z, mu

def fast(k, tmax, Lmax, extra=200_000):
    """Returns dict with z, mu, and local data; or status if no capture/cycle."""
    G = ceil((k-1)/4); W = 4*G + 8 + 2*k
    CAP = 1 << 20
    X = np.zeros(CAP, dtype=np.int64)          # X[i] <-> index base+i
    base = 0
    X[k] = 1; n = k + 1                         # next index to fill
    lastcheck = 1                               # indices < lastcheck have been checked for capture/disagreement
    lastdis = None; z = None; info = None
    t0 = time.time()
    # Brent cycle detection on block states (x_{n-k..n-1})
    saved = None; power = 1; lam = 0; cyc = False; cyc_at = None
    pos4 = None
    while True:
        # fill blocks until buffer full
        while n + k <= base + CAP:
            i = n - base
            seg = X[i-k:i] != 0
            X[i:i+k] = (X[i-1] + np.cumsum(seg)) % 3
            n += k
            if not cyc:
                st = X[n-base-k:n-base]
                if saved is not None and np.array_equal(st, saved):
                    cyc = True; cyc_at = n
                else:
                    lam += 1
                    if lam == power or saved is None:
                        saved = st.copy(); power *= 2; lam = 0
        # check region [lastcheck, n)
        lo = max(lastcheck, 5); hi = n
        A = X[lo-base-4:hi-base]
        d = np.nonzero(A[4:] != A[:-4])[0]
        if d.size: lastdis = lo + int(d[-1])
        if z is None:
            zlo = max(lastcheck, k+1+4*G);
            if zlo < hi:
                o = zlo - 4*G                      # window start
                B = (X[o-base:hi-base] != 0).astype(np.int64)
                idx = np.arange(o, hi)
                best = None
                for rho in range(4):
                    m = B ^ ((idx % 4) != rho).astype(np.int64)
                    c = np.concatenate(([0], np.cumsum(m)))
                    # window [zz-4G, zz] for zz in [zlo,hi): sum = c[zz-o+1]-c[zz-4G-o]
                    zz = np.arange(zlo, hi)
                    ok = (c[zz-o+1] - c[zz-4*G-o] == 0) & ((zz % 4) == rho)
                    w = np.nonzero(ok)[0]
                    if w.size:
                        cand = zlo + int(w[0])
                        best = cand if best is None else min(best, cand)
                if best is not None:
                    z = best
                    s = z - 4*G
                    gx = lambda j: int(X[j-base])
                    info = dict(s=s, xs1=gx(s-1), xs2=gx(s-2), xs3=gx(s-3), xs4=gx(s-4), xs5=gx(s-5),
                                xz2=gx(z-2), xz6=gx(z-6), xz1=gx(z-1), xz5=gx(z-5))
        lastcheck = hi
        if z is not None and n > z + extra:
            dis_after = lastdis is not None and lastdis > z - 2
            mu = 0 if lastdis is None or lastdis <= 4 else lastdis - 4
            return dict(status='cap', z=z, mu=mu, G=G, dis_after=dis_after, **info)
        if cyc and z is None and n > cyc_at + 3*k + 8*G:
            return dict(status='cycle_no_capture', at=cyc_at)
        if n > Lmax or time.time() - t0 > tmax:
            return dict(status='undetermined', n=n)
        # shift buffer
        keep = W
        X[:keep] = X[n-base-keep:n-base]
        X[keep:] = 0
        base = n - keep

if __name__ == '__main__':
    # Lemma 1 sanity
    assert [c*c % 3 for c in range(3)] == [0, 1, 1]
    # 1) naive literal check for small k, and cross-check fast() against naive
    for k in [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23]:
        L = 20000
        x, z, mu = naive_z_mu(k, L)
        print(f"naive k={k}: first={x[1:13]} z={z} mu={mu} z-mu={None if z is None else z-mu}", flush=True)
        F = fast(k, 30, 10**6, extra=5000)
        print("   fast:", F, flush=True)
    KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    TMAX = float(sys.argv[2]) if len(sys.argv) > 2 else 10
    LMAX = int(float(sys.argv[3])) if len(sys.argv) > 3 else 10**10
    bad = []; caps = []; nocap = []; und = []
    T = time.time()
    for k in range(3, KMAX+1):
        if k % 4 not in (2, 3): continue
        F = fast(k, TMAX, LMAX)
        if F['status'] == 'cap':
            G = F['G']; s = F['s']; z = F['z']
            ok = (z - F['mu'] == 6) and not F['dis_after']
            loc = ''
            if G >= 2:
                if k % 4 == 2:
                    lok = F['xz2'] == 1 and F['xz6'] == 2 and F['xs4'] != 0
                else:
                    lok = F['xz2'] == 2 and F['xz6'] == 1 and F['xs5'] == 0 and F['xs1'] != 0 and F['xs4'] != 0
                lok = bool(lok) and s >= 2*k - 1 and F['xs1'] != 0 and F['xs2'] != 0
                lok = lok and ((F['xs3'] == 0) if k % 4 == 2 else (F['xs3'] != 0))
                ok &= lok; loc = f" local_ok={lok}"
            caps.append(k)
            if not ok: bad.append(k)
            print(f"k={k} G={G} z={z} mu={F['mu']} z-mu={z-F['mu']} s={s} s>=2k-1={s>=2*k-1}{loc}", flush=True)
        elif F['status'] == 'cycle_no_capture':
            nocap.append(k); print(f"k={k} cycle (period != 4) detected by block {F['at']}, no capture", flush=True)
        else:
            und.append(k); print(f"k={k} UNDETERMINED up to n={F['n']}", flush=True)
    print(f"\ncapturing k: {len(caps)} {caps}\nnon-capturing (cycle found): {len(nocap)} {nocap}\n"
          f"undetermined: {und}\nexceptions to z-mu=6 / local facts: {bad}\ntotal time {time.time()-T:.0f}s")
