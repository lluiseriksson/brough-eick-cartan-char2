"""Zero-float exact GF(2) verifier for the resolution of the Brough-Eick (2015)
conjectures on graded Cartan-type Lie algebras in characteristic 2.

Pure Python stdlib, integer/bitmask arithmetic only (AST audit (0, 0, 0)).
Supports --check mode for byte-identical replay verification.
"""
import ast
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "verify" / "certificate.json"

FORBIDDEN_IMPORTS = {
    "math", "cmath", "decimal", "fractions", "numpy", "scipy",
    "sympy", "mpmath", "random", "statistics", "flint",
}
FORBIDDEN_CALLS = {"float", "complex", "eval", "exec"}


def ast_audit(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    bad_imports = 0
    bad_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
    return (float_lits, bad_imports, bad_calls)


def mult_binom_mod2(c: tuple[int, ...], a: tuple[int, ...]) -> int:
    for ci, ai in zip(c, a):
        if (ai & ci) != ai:
            return 0
    return 1


def basis_tuples(m: tuple[int, ...]) -> list[tuple[int, ...]]:
    return list(itertools.product(*[range(1 << mi) for mi in m]))


def in_range(u: tuple[int, ...], m: tuple[int, ...]) -> bool:
    return all(0 <= a < (1 << mi) for a, mi in zip(u, m))


def gf2_rref(rows: list[int]) -> dict[int, int]:
    piv: dict[int, int] = {}
    for row in rows:
        x = row
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return piv


def gf2_rank(rows: list[int]) -> int:
    return len(gf2_rref(rows))


def poly_add(*polys: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    res: dict[tuple[int, ...], int] = {}
    for p in polys:
        for k, v in p.items():
            if v & 1:
                if k in res:
                    del res[k]
                else:
                    res[k] = 1
    return res


def poly_mul(
    f: dict[tuple[int, ...], int],
    g: dict[tuple[int, ...], int],
    m: tuple[int, ...],
) -> dict[tuple[int, ...], int]:
    res: dict[tuple[int, ...], int] = {}
    for a in f:
        for b in g:
            s = tuple(x + y for x, y in zip(a, b))
            if in_range(s, m) and mult_binom_mod2(s, a):
                if s in res:
                    del res[s]
                else:
                    res[s] = 1
    return res


def poly_deriv(i: int, f: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    res: dict[tuple[int, ...], int] = {}
    for a in f:
        if a[i] > 0:
            b = list(a)
            b[i] -= 1
            res[tuple(b)] = 1
    return res


def mat_mul_gf2(A: list[int], B: list[int], n: int) -> list[int]:
    res: list[int] = []
    for j in range(n):
        v = B[j]
        out = 0
        while v:
            bi = v & -v
            k = bi.bit_length() - 1
            v ^= bi
            out ^= A[k]
        res.append(out)
    return res


def ad_sq_mod_ad_ker(br: list[list[int]]) -> tuple[list[int], list[int]]:
    n = len(br)
    ad_vecs = []
    for j in range(n):
        vec = 0
        for k in range(n):
            vec |= br[j][k] << (k * n)
        ad_vecs.append(vec)
    piv = gf2_rref(ad_vecs)
    piv_keys = sorted(piv.keys(), reverse=True)
    bad_vecs = []
    bad_idx = []
    for i in range(n):
        sq = mat_mul_gf2(br[i], br[i], n)
        vec = 0
        for k in range(n):
            vec |= sq[k] << (k * n)
        x = vec
        for b in piv_keys:
            if (x >> b) & 1:
                x ^= piv[b]
        bad_vecs.append(x)
        if x != 0:
            bad_idx.append(i)
    pv: dict[int, tuple[int, int]] = {}
    ker = []
    for i, v in enumerate(bad_vecs):
        x = v
        c = 1 << i
        while x:
            b = x.bit_length() - 1
            if b in pv:
                px, pc = pv[b]
                x ^= px
                c ^= pc
            else:
                pv[b] = (x, c)
                break
        else:
            ker.append(c)
    return ker, bad_idx


def compute_k1(br: list[list[int]], V_ker: list[int]) -> list[int]:
    n = len(br)
    piv = gf2_rref(V_ker)
    piv_keys = sorted(piv.keys(), reverse=True)

    def red(v: int) -> int:
        x = v
        for b in piv_keys:
            if (x >> b) & 1:
                x ^= piv[b]
        return x

    def ad_vec(u: int, j: int) -> int:
        out = 0
        uu = u
        while uu:
            bi = uu & -uu
            i = bi.bit_length() - 1
            uu ^= bi
            out ^= br[i][j]
        return out

    eq_piv: dict[int, tuple[int, int]] = {}
    k1 = []
    for idx, u in enumerate(V_ker):
        vec = 0
        for j in range(n):
            r = red(ad_vec(u, j))
            if r:
                vec |= r << (j * n)
        x = vec
        c = 1 << idx
        while x:
            b = x.bit_length() - 1
            if b in eq_piv:
                px, pc = eq_piv[b]
                x ^= px
                c ^= pc
            else:
                eq_piv[b] = (x, c)
                break
        else:
            elem = 0
            cc = c
            while cc:
                bi = cc & -cc
                i = bi.bit_length() - 1
                cc ^= bi
                elem ^= V_ker[i]
            k1.append(elem)
    return k1


def weisfeiler_dims(br: list[list[int]], V_ker: list[int], max_steps: int = 30) -> list[int]:
    cur = list(V_ker)
    dims = [len(cur)]
    for _ in range(max_steps):
        nxt = compute_k1(br, cur)
        dims.append(len(nxt))
        if len(nxt) == len(cur) or len(nxt) == 0:
            break
        cur = nxt
    return dims


def build_H4(m3: tuple[int, int, int]) -> tuple[list[tuple[int, ...]], list[list[int]]]:
    m = m3 + (1,)
    tau = tuple((1 << mi) - 1 for mi in m)
    zero = (0, 0, 0, 0)
    B = [u for u in basis_tuples(m) if u != zero and u != tau]
    idx = {u: i for i, u in enumerate(B)}
    n = len(B)
    br = [[0] * n for _ in range(n)]
    for i, a in enumerate(B):
        for j in range(i + 1, n):
            b = B[j]
            c = 0
            for k in range(4):
                kp = (k + 2) & 3
                if a[k] > 0 and b[kp] > 0:
                    u = list(a)
                    u[k] -= 1
                    v = list(b)
                    v[kp] -= 1
                    s = tuple(u[t] + v[t] for t in range(4))
                    if in_range(s, m) and s != zero and s != tau and mult_binom_mod2(tuple(s), tuple(u)):
                        c ^= 1 << idx[s]
            br[i][j] = c
            br[j][i] = c
    return B, br


def build_S3(m: tuple[int, int, int]) -> tuple[list[list[tuple[tuple[int, ...], int]]], list[list[int]]]:
    all_u = basis_tuples(m)
    w_idx: dict[tuple[tuple[int, ...], int], int] = {}

    def w_bit(u: tuple[int, ...], d: int) -> int:
        k = (u, d)
        if k not in w_idx:
            w_idx[k] = len(w_idx)
        return 1 << w_idx[k]

    gens = []
    for a in all_u:
        for i, j in ((0, 1), (0, 2), (1, 2)):
            v = 0
            if a[j] > 0:
                u = list(a)
                u[j] -= 1
                v ^= w_bit(tuple(u), i)
            if a[i] > 0:
                u = list(a)
                u[i] -= 1
                v ^= w_bit(tuple(u), j)
            if v:
                gens.append(v)

    piv: dict[int, int] = {}
    basis_w = []
    for v in gens:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                basis_w.append(v)
                break

    rev_w = {idx: k for k, idx in w_idx.items()}
    sp_basis = []
    for v in basis_w:
        out = []
        x = v
        while x:
            bi = x & -x
            i = bi.bit_length() - 1
            x ^= bi
            out.append(rev_w[i])
        sp_basis.append(out)

    pivc: dict[int, tuple[int, int]] = {}
    for i, v in enumerate(basis_w):
        x = v
        c = 1 << i
        while x:
            b = x.bit_length() - 1
            if b in pivc:
                px, pc = pivc[b]
                x ^= px
                c ^= pc
            else:
                pivc[b] = (x, c)
                break

    def to_coords(v: int) -> int:
        x = v
        c = 0
        while x:
            b = x.bit_length() - 1
            px, pc = pivc[b]
            x ^= px
            c ^= pc
        assert x == 0
        return c

    n = len(basis_w)
    br = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            res = 0
            for u, di in sp_basis[i]:
                for v, dj in sp_basis[j]:
                    if v[di] > 0:
                        w = list(v)
                        w[di] -= 1
                        s = tuple(u[t] + w[t] for t in range(3))
                        if in_range(s, m) and mult_binom_mod2(s, u):
                            res ^= w_bit(s, dj)
                    if u[dj] > 0:
                        w = list(u)
                        w[dj] -= 1
                        s = tuple(v[t] + w[t] for t in range(3))
                        if in_range(s, m) and mult_binom_mod2(s, v):
                            res ^= w_bit(s, di)
            c = to_coords(res)
            br[i][j] = c
            br[j][i] = c
    return sp_basis, br


def verify_ker_div_decomposition(m1: int, m2: int) -> dict:
    m = (m1, m2, 1)
    tau1 = (1 << m1) - 1
    tau2 = (1 << m2) - 1
    all_u = basis_tuples(m)
    w_basis = [(u, d) for u in all_u for d in range(3)]
    w_idx = {k: i for i, k in enumerate(w_basis)}
    a_idx = {u: i for i, u in enumerate(all_u)}
    cols = []
    for u, d in w_basis:
        col = 0
        if u[d] > 0:
            v = list(u)
            v[d] -= 1
            col = 1 << a_idx[tuple(v)]
        cols.append(col)
    pv: dict[int, tuple[int, int]] = {}
    ker_div = []
    for i, col in enumerate(cols):
        x = col
        c = 1 << i
        while x:
            b = x.bit_length() - 1
            if b in pv:
                px, pc = pv[b]
                x ^= px
                c ^= pc
            else:
                pv[b] = (x, c)
                break
        else:
            ker_div.append(c)

    iota_vecs = []
    for u1 in range(1 << m1):
        for u2 in range(1 << m2):
            if (u1, u2) != (tau1, tau2):
                iota_vecs.append(1 << w_idx[((u1, u2, 0), 2)])
            v = 1 << w_idx[((u1, u2, 0), 0)]
            if u1 > 0:
                v ^= 1 << w_idx[((u1 - 1, u2, 1), 2)]
            iota_vecs.append(v)
            v = 1 << w_idx[((u1, u2, 0), 1)]
            if u2 > 0:
                v ^= 1 << w_idx[((u1, u2 - 1, 1), 2)]
            iota_vecs.append(v)
            if (u1, u2) != (0, 0):
                v = 0
                if u2 > 0:
                    v ^= 1 << w_idx[((u1, u2 - 1, 1), 0)]
                if u1 > 0:
                    v ^= 1 << w_idx[((u1 - 1, u2, 1), 1)]
                iota_vecs.append(v)
    iota_piv = gf2_rref(iota_vecs)
    extra = [
        1 << w_idx[((tau1, tau2, 0), 2)],
        1 << w_idx[((0, tau2, 1), 0)],
        1 << w_idx[((tau1, 0, 1), 1)],
    ]
    assert len(iota_piv) == 4 * (1 << (m1 + m2)) - 2
    assert len(ker_div) == len(iota_piv) + 3
    assert gf2_rank(iota_vecs + extra) == len(ker_div)
    for ev in extra:
        b = ev.bit_length() - 1
        assert cols[b] == 0
    return {
        "m": [m1, m2, 1],
        "dim_ker_div": len(ker_div),
        "dim_im_iota": len(iota_piv),
        "codim_in_ker_div": len(ker_div) - len(iota_piv),
    }


def verify_thm1_isomorphism(m1: int, m2: int) -> dict:
    m = (m1, m2)
    tau = ((1 << m1) - 1, (1 << m2) - 1)
    zero = (0, 0)
    R = basis_tuples(m)

    def to_W_S(t):
        a, b, c, d = t
        return (b, poly_deriv(1, d), c, poly_deriv(0, d), a, poly_add(poly_deriv(0, b), poly_deriv(1, c)))

    def W_br(u, v):
        def apply(w, z):
            r0 = poly_add(
                poly_mul(w[0], poly_deriv(0, z[0]), m),
                poly_mul(w[2], poly_deriv(1, z[0]), m),
                poly_mul(w[4], z[1], m),
            )
            r1 = poly_add(
                poly_mul(w[0], poly_deriv(0, z[1]), m),
                poly_mul(w[1], poly_deriv(0, z[0]), m),
                poly_mul(w[2], poly_deriv(1, z[1]), m),
                poly_mul(w[3], poly_deriv(1, z[0]), m),
                poly_mul(w[5], z[1], m),
            )
            return (r0, r1)

        o1 = apply(u, (v[0], v[1]))
        o1b = apply(v, (u[0], u[1]))
        o2 = apply(u, (v[2], v[3]))
        o2b = apply(v, (u[2], u[3]))
        o3 = apply(u, (v[4], v[5]))
        o3b = apply(v, (u[4], u[5]))
        return (
            poly_add(o1[0], o1b[0]),
            poly_add(o1[1], o1b[1]),
            poly_add(o2[0], o2b[0]),
            poly_add(o2[1], o2b[1]),
            poly_add(o3[0], o3b[0]),
            poly_add(o3[1], o3b[1]),
        )

    def H_br(x, y):
        f0, f3, f4, f34 = x[3], x[1], x[2], x[0]
        g0, g3, g4, g34 = y[3], y[1], y[2], y[0]
        r0 = poly_add(
            poly_mul(poly_deriv(0, f0), g3, m),
            poly_mul(f3, poly_deriv(0, g0), m),
            poly_mul(poly_deriv(1, f0), g4, m),
            poly_mul(f4, poly_deriv(1, g0), m),
        )
        r3 = poly_add(
            poly_mul(poly_deriv(0, f3), g3, m),
            poly_mul(f3, poly_deriv(0, g3), m),
            poly_mul(poly_deriv(1, f3), g4, m),
            poly_mul(f4, poly_deriv(1, g3), m),
            poly_mul(poly_deriv(1, f0), g34, m),
            poly_mul(f34, poly_deriv(1, g0), m),
        )
        r4 = poly_add(
            poly_mul(poly_deriv(0, f4), g3, m),
            poly_mul(f3, poly_deriv(0, g4), m),
            poly_mul(poly_deriv(1, f4), g4, m),
            poly_mul(f4, poly_deriv(1, g4), m),
            poly_mul(poly_deriv(0, f0), g34, m),
            poly_mul(f34, poly_deriv(0, g0), m),
        )
        r34 = poly_add(
            poly_mul(poly_deriv(0, f3), g34, m),
            poly_mul(poly_deriv(0, f34), g3, m),
            poly_mul(f34, poly_deriv(0, g3), m),
            poly_mul(f3, poly_deriv(0, g34), m),
            poly_mul(poly_deriv(1, f4), g34, m),
            poly_mul(poly_deriv(1, f34), g4, m),
            poly_mul(f34, poly_deriv(1, g4), m),
            poly_mul(f4, poly_deriv(1, g34), m),
        )
        assert tau not in r34
        r0.pop(zero, None)
        return (r34, r3, r4, r0)

    gens = []
    for u in R:
        if u != tau:
            gens.append(({u: 1}, {}, {}, {}))
        gens.append(({}, {u: 1}, {}, {}))
        gens.append(({}, {}, {u: 1}, {}))
        if u != zero:
            gens.append(({}, {}, {}, {u: 1}))

    dim = len(gens)
    assert dim == 4 * (1 << (m1 + m2)) - 2
    pairs = 0
    for i in range(dim):
        wi = to_W_S(gens[i])
        for j in range(i + 1, dim):
            lhs = W_br(wi, to_W_S(gens[j]))
            rhs = to_W_S(H_br(gens[i], gens[j]))
            assert lhs == rhs, f"Isomorphism mismatch at m=({m1},{m2}), i={i}, j={j}"
            pairs += 1
    return {"m": [m1, m2, 1], "dim": dim, "bracket_pairs_verified": pairs, "mismatches": 0}


def verify_squaring_identities(m4: tuple[int, int, int, int], m3: tuple[int, int, int]) -> dict:
    tau4 = tuple((1 << mi) - 1 for mi in m4)
    checked_H = 0
    for a in basis_tuples(m4):
        if sum(a) < 2 or a == tau4:
            continue
        f = {a: 1}
        u = [poly_deriv((k + 2) & 3, f) for k in range(4)]
        for uk in u:
            assert not poly_mul(uk, uk, m4)
        sq = []
        for k in range(4):
            s: dict[tuple[int, ...], int] = {}
            for j in range(4):
                s = poly_add(s, poly_mul(u[j], poly_deriv(j, u[k]), m4))
            sq.append(s)
        G = poly_add(
            poly_mul(poly_deriv(0, f), poly_deriv(2, f), m4),
            poly_mul(poly_deriv(1, f), poly_deriv(3, f), m4),
        )
        assert (0, 0, 0, 0) not in G
        assert tau4 not in G
        rhs = [poly_deriv((k + 2) & 3, G) for k in range(4)]
        assert sq == rhs
        checked_H += 1

    tau3 = tuple((1 << mi) - 1 for mi in m3)
    checked_S = 0
    for a in basis_tuples(m3):
        if sum(a) < 2:
            continue
        f = {a: 1}
        for i, j in ((0, 1), (0, 2), (1, 2)):
            u = [{}, {}, {}]
            u[i] = poly_deriv(j, f)
            u[j] = poly_deriv(i, f)
            assert not poly_mul(u[i], u[i], m3)
            assert not poly_mul(u[j], u[j], m3)
            sq = []
            for k in range(3):
                s = {}
                for r in range(3):
                    s = poly_add(s, poly_mul(u[r], poly_deriv(r, u[k]), m3))
                sq.append(s)
            G = poly_mul(poly_deriv(i, f), poly_deriv(j, f), m3)
            assert (0, 0, 0) not in G
            assert tau3 not in G
            rhs = [{}, {}, {}]
            rhs[i] = poly_deriv(j, G)
            rhs[j] = poly_deriv(i, G)
            assert sq == rhs
            checked_S += 1

    poisson_tau_hits = 0
    B4 = basis_tuples(m4)
    for a in B4:
        for b in B4:
            if a >= b:
                continue
            coeff = 0
            for k in range(4):
                kp = (k + 2) & 3
                if a[k] > 0 and b[kp] > 0:
                    c = list(a)
                    c[k] -= 1
                    d = list(b)
                    d[kp] -= 1
                    if tuple(c[t] + d[t] for t in range(4)) == tau4 and mult_binom_mod2(tau4, tuple(c)):
                        coeff ^= 1
            if coeff:
                poisson_tau_hits += 1
    assert poisson_tau_hits == 0
    return {
        "m4": list(m4),
        "m3": list(m3),
        "H_monomials_checked": checked_H,
        "S_generators_checked": checked_S,
        "poisson_tau_hits": poisson_tau_hits,
    }


def verify_contact_case(m: tuple[int, ...]) -> dict:
    n = len(m)
    assert n % 2 == 1
    r = n // 2
    mp = m[:-1]
    mn = m[-1]
    B = basis_tuples(m)
    idx = {u: i for i, u in enumerate(B)}
    dim = len(B)

    def mul_set(A: set, Bset: set) -> set:
        res: set = set()
        for u in A:
            for v in Bset:
                s = tuple(a + b for a, b in zip(u, v))
                if in_range(s, m) and mult_binom_mod2(s, u):
                    if s in res:
                        res.remove(s)
                    else:
                        res.add(s)
        return res

    def D_set(j: int, elem: set) -> set:
        res: set = set()
        for u in elem:
            if u[j] > 0:
                v = list(u)
                v[j] -= 1
                vt = tuple(v)
                if vt in res:
                    res.remove(vt)
                else:
                    res.add(vt)
        return res

    def omega_pow(s: int) -> set:
        res: set = set()
        for S in itertools.combinations(range(r), s):
            u = [0] * n
            for j in S:
                u[j] = 1
                u[j + r] = 1
            res.add(tuple(u))
        return res

    Yn = []
    for k in range(1 << mn):
        elem: set = set()
        for s in range(min(k, r) + 1):
            for u in omega_pow(s):
                v = list(u)
                v[-1] = k - s
                elem.add(tuple(v))
        Yn.append(elem)

    for s in range(r + 1):
        for t in range(r + 1):
            lhs = mul_set(omega_pow(s), omega_pow(t))
            rhs = omega_pow(s + t) if (s + t <= r and ((s & (s + t)) == s)) else set()
            assert lhs == rhs

    for a in range(1 << mn):
        for b in range(a, 1 << mn):
            prod = mul_set(Yn[a], Yn[b])
            if a + b >= (1 << mn):
                assert len(prod) == 0
            else:
                exp = Yn[a + b] if ((a & (a + b)) == a) else set()
                assert prod == exp

    for k in range(1 << mn):
        for j in range(2 * r):
            jp = j + r if j < r else j - r
            t1 = D_set(jp, Yn[k])
            e_j = tuple(1 if i == j else 0 for i in range(n))
            t2 = mul_set({e_j}, D_set(n - 1, Yn[k]))
            assert (t1 ^ t2) == set()

    def DK_raw(u: tuple[int, ...]) -> dict[tuple[tuple[int, ...], int], int]:
        d: dict[tuple[tuple[int, ...], int], int] = {}
        for j in range(2 * r):
            jp = j + r if j < r else j - r
            if u[n - 1] > 0:
                v = list(u)
                v[n - 1] -= 1
                v[j] += 1
                if in_range(tuple(v), m) and (v[j] & 1):
                    k = (tuple(v), j)
                    d[k] = d.get(k, 0) ^ 1
                    if not d[k]:
                        del d[k]
            if u[jp] > 0:
                v = list(u)
                v[jp] -= 1
                k = (tuple(v), j)
                d[k] = d.get(k, 0) ^ 1
                if not d[k]:
                    del d[k]
        for j in range(2 * r):
            jp = j + r if j < r else j - r
            if u[n - 1] > 0:
                v = list(u)
                v[n - 1] -= 1
                coeff = 1
                v[j] += 1
                coeff &= v[j] & 1
                v[jp] += 1
                coeff &= v[jp] & 1
                if coeff and in_range(tuple(v), m):
                    k = (tuple(v), n - 1)
                    d[k] = d.get(k, 0) ^ 1
                    if not d[k]:
                        del d[k]
            if u[j] > 0:
                coeff = u[j] & 1
                if coeff:
                    k = (u, n - 1)
                    d[k] = d.get(k, 0) ^ 1
                    if not d[k]:
                        del d[k]
        return d

    dks = [DK_raw(u) for u in B]
    w_idx: dict[tuple[tuple[int, ...], int], int] = {}

    def to_int(d: dict) -> int:
        x = 0
        for k in d:
            if k not in w_idx:
                w_idx[k] = len(w_idx)
            x |= 1 << w_idx[k]
        return x

    dk_ints = [to_int(d) for d in dks]
    rk_dk = gf2_rank(dk_ints)
    assert rk_dk == dim - (1 << mn)

    for k in range(1 << mn):
        s = 0
        for u in Yn[k]:
            s ^= dk_ints[idx[u]]
        assert s == 0

    def cbr_set(a: tuple[int, ...], b: tuple[int, ...]) -> set:
        res: set = set()
        for j in range(2 * r):
            jp = j + r if j < r else j - r
            if a[j] > 0 and b[jp] > 0:
                c = list(a)
                c[j] -= 1
                d = list(b)
                d[jp] -= 1
                s = tuple(ci + di for ci, di in zip(c, d))
                if in_range(s, m) and mult_binom_mod2(s, tuple(c)):
                    if s in res:
                        res.remove(s)
                    else:
                        res.add(s)
        if (sum(a[: 2 * r]) & 1) and b[-1] > 0:
            d = list(b)
            d[-1] -= 1
            s = tuple(ci + di for ci, di in zip(a, d))
            if in_range(s, m) and mult_binom_mod2(s, a):
                if s in res:
                    res.remove(s)
                else:
                    res.add(s)
        if (sum(b[: 2 * r]) & 1) and a[-1] > 0:
            c = list(a)
            c[-1] -= 1
            s = tuple(ci + di for ci, di in zip(c, b))
            if in_range(s, m) and mult_binom_mod2(s, tuple(c)):
                if s in res:
                    res.remove(s)
                else:
                    res.add(s)
        return res

    w_bracket_checked = 0
    if dim <= 64:
        for i in range(dim):
            for j in range(i + 1, dim):
                lhs: dict = {}
                for (u, di) in dks[i]:
                    for (v, dj) in dks[j]:
                        if v[di] > 0:
                            w = list(v)
                            w[di] -= 1
                            s = tuple(u[t] + w[t] for t in range(n))
                            if in_range(s, m) and mult_binom_mod2(s, u):
                                k = (s, dj)
                                lhs[k] = lhs.get(k, 0) ^ 1
                                if not lhs[k]:
                                    del lhs[k]
                        if u[dj] > 0:
                            w = list(u)
                            w[dj] -= 1
                            s = tuple(v[t] + w[t] for t in range(n))
                            if in_range(s, m) and mult_binom_mod2(s, v):
                                k = (s, di)
                                lhs[k] = lhs.get(k, 0) ^ 1
                                if not lhs[k]:
                                    del lhs[k]
                rhs: dict = {}
                for u in cbr_set(B[i], B[j]):
                    for k in dks[idx[u]]:
                        rhs[k] = rhs.get(k, 0) ^ 1
                        if not rhs[k]:
                            del rhs[k]
                assert lhs == rhs
                w_bracket_checked += 1

    def br_int(i: int, j: int) -> int:
        c = 0
        for u in cbr_set(B[i], B[j]):
            c ^= 1 << idx[u]
        return c

    ker_vecs = []
    for k in range(1 << mn):
        v = 0
        for u in Yn[k]:
            v |= 1 << idx[u]
        ker_vecs.append(v)
    ker_piv = gf2_rref(ker_vecs)
    ker_keys = sorted(ker_piv.keys(), reverse=True)

    def mod_ker(x: int) -> int:
        for b in ker_keys:
            if (x >> b) & 1:
                x ^= ker_piv[b]
        return x

    br_mat = [[0] * dim for _ in range(dim)]
    der_raw = []
    for i in range(dim):
        for j in range(i + 1, dim):
            val = br_int(i, j)
            br_mat[i][j] = val
            br_mat[j][i] = val
            mv = mod_ker(val)
            if mv:
                der_raw.append(mv)
    K_piv = gf2_rref(der_raw)
    dim_K = len(K_piv)
    expected_dim_K = (1 << mn) * ((1 << sum(mp)) - 2)
    assert dim_K == expected_dim_K

    K_basis = list(K_piv.values())

    def ad_v(u: int, v: int) -> int:
        res = 0
        uu = u
        while uu:
            bi = uu & -uu
            i = bi.bit_length() - 1
            uu ^= bi
            vv = v
            while vv:
                bj = vv & -vv
                j = bj.bit_length() - 1
                vv ^= bj
                res ^= br_mat[i][j]
        return mod_ker(res)

    k2_raw = [ad_v(K_basis[i], K_basis[j]) for i in range(dim_K) for j in range(i + 1, dim_K)]
    dim_Kp = gf2_rank(k2_raw)
    if n == 3 and mp == (1, 1):
        assert dim_Kp == 0
    else:
        assert dim_Kp == dim_K

    if n == 3 and mp == (1, 1):
        quot_dim = 0
        rad_dim = 0
    elif n == 3 and 1 in mp:
        m2 = max(mp)
        quot_dim = (1 << m2) - 1
        rad_dim = dim_Kp - quot_dim
    else:
        quot_dim = (1 << sum(mp)) - 2
        rad_dim = dim_Kp - quot_dim

    return {
        "n": n,
        "m": list(m),
        "dim_A": dim,
        "dim_ker_DK": dim - rk_dk,
        "dim_im_DK": rk_dk,
        "dim_K": dim_K,
        "dim_K_prime": dim_Kp,
        "expected_dim_N": rad_dim,
        "expected_dim_quot": quot_dim,
        "w_bracket_pairs_checked": w_bracket_checked,
    }


def verify_H2_1_m2_perfection_and_quotient(m2: int) -> dict:
    m = (1, m2)
    tau = (1, (1 << m2) - 1)
    B = [u for u in basis_tuples(m) if u != (0, 0) and u != tau]
    idx = {u: i for i, u in enumerate(B)}
    n = len(B)

    def h_br(a, b):
        res = {}
        for j, jp in ((0, 1), (1, 0)):
            if a[j] > 0 and b[jp] > 0:
                u = list(a)
                u[j] -= 1
                v = list(b)
                v[jp] -= 1
                s = (u[0] + v[0], u[1] + v[1])
                if in_range(s, m) and s != (0, 0) and s != tau and mult_binom_mod2(s, tuple(u)):
                    if s in res:
                        del res[s]
                    else:
                        res[s] = 1
        return res

    gens = []
    for i in range(n):
        for j in range(i + 1, n):
            c = 0
            for s in h_br(B[i], B[j]):
                c ^= 1 << idx[s]
            if c:
                gens.append(c)
    assert gf2_rank(gens) == n

    N_set = {(0, j) for j in range(1, 1 << m2)}
    assert len(N_set) == (1 << m2) - 1
    for a in N_set:
        for b in B:
            out = h_br(a, b)
            for s in out:
                assert s in N_set
                assert b not in N_set

    def witt_br(i: int, j: int) -> tuple[int, int]:
        k = i + j - 1
        if k < 0 or k >= (1 << m2) - 1:
            return (0, -1)
        c1 = 1 if (i & k) == i else 0
        c2 = 1 if (j & k) == j else 0
        return (c1 ^ c2, k)

    for i in range((1 << m2) - 1):
        for j in range(i + 1, (1 << m2) - 1):
            lhs = h_br((1, i), (1, j))
            coeff, k = witt_br(i, j)
            rhs = {(1, k): 1} if coeff else {}
            assert lhs == rhs

    return {
        "m2": m2,
        "dim_H": n,
        "perfect": True,
        "dim_N_H": len(N_set),
        "dim_W1_prime": (1 << m2) - 1,
    }


def verify_nilpotency_class_H2(m2: int, mn: int) -> dict:
    m = (1, m2)
    tau = (1, (1 << m2) - 1)
    B_H = [u for u in basis_tuples(m) if u != (0, 0) and u != tau]
    basis = [(u, k) for u in B_H for k in range(1 << mn)]
    idx = {x: i for i, x in enumerate(basis)}
    dim = len(basis)
    N_set = {(0, j) for j in range(1, 1 << m2)}

    def br_elem(i: int, j: int) -> int:
        (a, ka) = basis[i]
        (b, kb) = basis[j]
        if ka + kb >= (1 << mn) or (ka & (ka + kb)) != ka:
            return 0
        c = 0
        for jj, jp in ((0, 1), (1, 0)):
            if a[jj] > 0 and b[jp] > 0:
                u = list(a)
                u[jj] -= 1
                v = list(b)
                v[jp] -= 1
                s = (u[0] + v[0], u[1] + v[1])
                if in_range(s, m) and s != (0, 0) and s != tau and mult_binom_mod2(s, tuple(u)):
                    c ^= 1 << idx[(s, ka + kb)]
        return c

    br_mat = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i + 1, dim):
            val = br_elem(i, j)
            br_mat[i][j] = val
            br_mat[j][i] = val

    I_basis = [1 << i for i, (u, k) in enumerate(basis) if (u in N_set) or (k >= 1)]

    def ad_v(u: int, v: int) -> int:
        res = 0
        uu = u
        while uu:
            bi = uu & -uu
            i = bi.bit_length() - 1
            uu ^= bi
            vv = v
            while vv:
                bj = vv & -vv
                j = bj.bit_length() - 1
                vv ^= bj
                res ^= br_mat[i][j]
        return res

    cur = list(I_basis)
    lcs_dims = [len(cur)]
    for _ in range((1 << mn) + 3):
        nxt = []
        for u in I_basis:
            for v in cur:
                w = ad_v(u, v)
                if w:
                    nxt.append(w)
        piv = gf2_rref(nxt)
        cur = list(piv.values())
        lcs_dims.append(len(cur))
        if not cur:
            break
    assert lcs_dims[-1] == 0
    assert len(lcs_dims) - 1 <= (1 << mn)
    return {
        "m2": m2,
        "mn": mn,
        "dim_K": dim,
        "dim_I": len(I_basis),
        "dim_quot": dim - len(I_basis),
        "lcs_dims": lcs_dims,
        "nilpotency_class": len(lcs_dims) - 1,
    }


def run_all() -> dict:
    self_audit = ast_audit(Path(__file__))
    assert self_audit == (0, 0, 0), f"AST audit failed: {self_audit}"

    thm1_iso = [verify_thm1_isomorphism(m1, m2) for m1, m2 in [(1, 1), (2, 1), (1, 2), (2, 2), (3, 1), (1, 3), (3, 2)]]
    thm1_ker = [verify_ker_div_decomposition(m1, m2) for m1, m2 in [(1, 1), (2, 1), (2, 2), (3, 1)]]

    thm1_cases = [
        ((1, 1, 1), True),
        ((2, 1, 1), True),
        ((1, 2, 1), True),
        ((1, 1, 2), True),
        ((2, 2, 1), True),
        ((1, 2, 2), True),
        ((3, 1, 1), True),
        ((1, 1, 3), True),
        ((2, 1, 2), False),
        ((3, 2, 1), True),
        ((3, 1, 2), False),
        ((2, 1, 3), False),
        ((2, 2, 2), False),
    ]
    thm1_table = []
    for m3, expected_iso in thm1_cases:
        BH, brH = build_H4(m3)
        BS, brS = build_S3(m3)
        kerH, badH = ad_sq_mod_ad_ker(brH)
        kerS, badS = ad_sq_mod_ad_ker(brS)
        wH = weisfeiler_dims(brH, kerH)
        wS = weisfeiler_dims(brS, kerS)
        dim = len(BH)
        assert dim == len(BS) == (1 << (sum(m3) + 1)) - 2
        if expected_iso:
            assert wH == wS
        else:
            assert wH[1] != wS[1]
            if m3[1] == 1:
                assert dim - wH[1] == 11 and dim - wS[1] == 9
            else:
                assert dim - wH[1] == 12 and dim - wS[1] == 11
        thm1_table.append({
            "m3": list(m3),
            "dim": dim,
            "min_m1_m3": min(m3[0], m3[2]),
            "expected_iso": expected_iso,
            "dim_V_H": len(kerH),
            "dim_V_S": len(kerS),
            "dim_K1_H": wH[1],
            "dim_K1_S": wS[1],
            "codim_K1_H": dim - wH[1],
            "codim_K1_S": dim - wS[1],
            "weisfeiler_H": wH,
            "weisfeiler_S": wS,
            "bad_H": [list(BH[i]) for i in badH],
            "bad_S_len": len(badS),
        })

    squaring = [
        verify_squaring_identities((2, 1, 2, 1), (2, 1, 2)),
        verify_squaring_identities((2, 2, 2, 1), (2, 2, 2)),
    ]

    contact_cases = [
        (1, 1, 1), (1, 1, 2), (2, 1, 1), (1, 2, 1),
        (2, 1, 2), (1, 2, 2), (2, 2, 1), (2, 2, 2),
        (3, 1, 1), (3, 1, 2),
        (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (2, 1, 1, 1, 1),
    ]
    thm2_table = [verify_contact_case(m) for m in contact_cases]

    h2_perf = [verify_H2_1_m2_perfection_and_quotient(m2) for m2 in [2, 3, 4]]
    nilp_checks = [
        verify_nilpotency_class_H2(2, 1),
        verify_nilpotency_class_H2(2, 2),
        verify_nilpotency_class_H2(3, 1),
    ]

    disproofs = [row for row in thm1_table if not row["expected_iso"]]
    assert len(disproofs) == 4
    assert disproofs[0]["m3"] == [2, 1, 2] and disproofs[0]["dim"] == 62

    return {
        "script": "verify/verify_zero_float.py",
        "ast_audit": list(self_audit),
        "thm1_isomorphism_checks": thm1_iso,
        "thm1_ker_div_checks": thm1_ker,
        "thm1_table": thm1_table,
        "squaring_identities": squaring,
        "thm2_contact_table": thm2_table,
        "h2_perfection_and_quotient": h2_perf,
        "nilpotency_class_checks": nilp_checks,
        "status": "VERIFY_OK",
    }


def main() -> int:
    check_mode = "--check" in sys.argv
    cert = run_all()
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    if check_mode:
        if not CERT_PATH.exists():
            print("ERROR: certificate.json missing", file=sys.stderr)
            return 1
        existing = CERT_PATH.read_text(encoding="utf-8")
        if existing != payload:
            print("ERROR: replay mismatch against certificate.json", file=sys.stderr)
            return 1
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        print(f"VERIFY_OK AST_AUDIT=(0,0,0) REPLAY=BYTE_IDENTICAL SHA256={digest}")
        return 0
    CERT_PATH.write_text(payload, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"WROTE_CERTIFICATE AST_AUDIT=(0,0,0) SHA256={digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
