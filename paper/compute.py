"""Hermetic exact integer and rational verification script for
Proof of Conjecture 4.11 on Reduced Universal Grobner Bases of Critical
Ideals of Trees (arXiv:1504.06239v2).

Zero third-party dependencies and zero floating-point arithmetic: generates
all non-isomorphic unlabelled trees on n = 1..9 via canonical AHU encoding,
checks the path-cover min-max identity, checks multi-order Buchberger S-polynomial reductions over
Z[X], and checks exact Q Schur-complement rank specializations.
"""
# Standard Library
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

# First Party
from ouropen_emit import Emitter


def canonical_tree_code(n, edges):
    """Return canonical isomorphism invariant of a tree on 0..n-1 via AHU
    rooted encoding minimized over all roots."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def rooted(u, parent):
        kids = [rooted(v, u) for v in adj[u] if v != parent]
        kids.sort()
        return tuple(kids)

    return min(rooted(r, -1) for r in range(n))


def nonisomorphic_trees_up_to(max_n):
    """Return dict mapping n in 1..max_n to list of edge tuples for all
    non-isomorphic unlabelled trees on n vertices."""
    by_n = {1: [()]}
    for n in range(2, max_n + 1):
        seen = {}
        for prev_edges in by_n[n - 1]:
            for attach in range(n - 1):
                new_edges = prev_edges + ((attach, n - 1),)
                code = canonical_tree_code(n, new_edges)
                if code not in seen:
                    seen[code] = new_edges
        by_n[n] = list(seen.values())
    return by_n


def bit_components(full, adj, gone):
    """Yield vertex bitmasks of connected components of T - gone."""
    unseen = full ^ gone
    while unseen:
        todo = unseen & -unseen
        block = 0
        while todo:
            v = todo & -todo
            block |= v
            unseen ^= v
            todo = (todo ^ v) | (adj[v] & unseen)
        yield block


def rooted_order(n, adj_list, root=0):
    """Return (reverse breadth-first order, children_map) for a tree rooted
    at root."""
    parent = {root: None}
    children = {v: [] for v in range(n)}
    order = [root]
    for u in order:
        for nb in adj_list[u]:
            if nb not in parent:
                parent[nb] = u
                children[u].append(nb)
                order.append(nb)
    return list(reversed(order)), children


def greedy_path_cover_witness(postorder, children, r_mask):
    """Exact O(n) rooted-tree witness for the min-max path-cover identity:
    returns (p_R, s_mask) achieving c_R(T - s_mask) - |s_mask| = p_R."""
    paths = 0
    s_mask = 0
    has_r = {}
    for u in postorder:
        r_kids = [c for c in children[u] if has_r[c]]
        b = len(r_kids)
        if b >= 2:
            paths += b - 1
            s_mask |= 1 << u
            has_r[u] = False
        elif b == 1 or ((r_mask >> u) & 1):
            has_r[u] = True
        else:
            has_r[u] = False
    if has_r[postorder[-1]]:
        paths += 1
    return paths, s_mask


def tree_two_matchings(edges):
    """Yield (edge_count, incident_vertex_mask, max_deg) for every
    subgraph of T with maximum degree <= 2 (no loops)."""
    for k in range(len(edges) + 1):
        for sub in combinations(edges, k):
            deg = Counter(v for e in sub for v in e)
            d = max(deg.values(), default=0)
            if d <= 2:
                yield k, sum(1 << v for v in deg), d


def exact_rank_q(mat):
    """Compute exact rank over Q (Fraction) of a matrix of Fractions."""
    rows = [list(r) for r in mat]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [
                    rows[i][j] - fac * rows[r][j] for j in range(n)
                ]
        r += 1
        if r == m:
            break
    return r


def solve_linear_q(a_mat, b_vec):
    """Solve A x = b exactly over Q (Fraction). Raises if singular."""
    k = len(b_vec)
    aug = [list(a_mat[i]) + [b_vec[i]] for i in range(k)]
    for c in range(k):
        piv = None
        for i in range(c, k):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            raise ValueError('Singular principal block H')
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for i in range(k):
            if i != c and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [
                    aug[i][j] - fac * aug[c][j] for j in range(k + 1)
                ]
    return [aug[i][k] for i in range(k)]


def order_key_fn(order_name, n):
    """Return comparison key for a squarefree bitmask monomial m."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    if order_name == 'deglex':
        return lambda m: (m.bit_count(), m)
    if order_name == 'pure_lex':
        return lambda m: tuple((m >> i) & 1 for i in range(n))
    if order_name == 'rev_pure_lex':
        return lambda m: tuple((m >> i) & 1 for i in range(n - 1, -1, -1))
    if order_name == 'weighted_lex':
        w = primes[:n]
        return lambda m: (
            sum(w[i] for i in range(n) if (m >> i) & 1),
            m.bit_count(),
            m,
        )
    raise ValueError(f'Unknown monomial order: {order_name!r}')


def exact_spec_check(n, adj_list, full, adj, allowed, s_mask, j):
    """Construct exact Q specialization L(T, x(t)) at t = n + 5 and assert
    rank <= j - 1."""
    t_val = Fraction(n + 5)
    rest = full ^ allowed
    blocks = list(bit_components(full, adj, s_mask))
    diag = [None] * n
    for v in range(n):
        if (allowed >> v) & 1:
            diag[v] = (t_val * t_val) * Fraction(v + 1)
        else:
            diag[v] = t_val
    for blk in blocks:
        r_in_blk = blk & rest
        if not r_in_blk:
            continue
        w = (r_in_blk & -r_in_blk).bit_length() - 1
        others = [u for u in range(n) if u != w and ((blk >> u) & 1)]
        if not others:
            diag[w] = Fraction(0)
        else:
            idx = {u: i for i, u in enumerate(others)}
            k = len(others)
            h_mat = [[Fraction(0)] * k for _ in range(k)]
            b_vec = [Fraction(0)] * k
            for i, u in enumerate(others):
                h_mat[i][i] = diag[u]
                for nb in adj_list[u]:
                    if nb == w:
                        b_vec[i] = Fraction(-1)
                    elif nb in idx:
                        h_mat[i][idx[nb]] = Fraction(-1)
            sol = solve_linear_q(h_mat, b_vec)
            diag[w] = sum(b_vec[i] * sol[i] for i in range(k))
    l_mat = [[Fraction(0)] * n for _ in range(n)]
    for v in range(n):
        l_mat[v][v] = diag[v]
        for nb in adj_list[v]:
            l_mat[v][nb] = Fraction(-1)
    rk = exact_rank_q(l_mat)
    assert rk <= j - 1, f'Rank violation: n={n} j={j} B={allowed} rk={rk}'
    return rk, diag


def verify_tree(n, edges, tally, orders=('deglex',), brute_minmax=False,
                check_spec=False):
    """Check the path-cover min-max identity, monicity/reducedness, S-polynomial reductions over Z
    across all requested monomial orders, and optional exact Q rank
    specializations."""
    full = (1 << n) - 1
    adj_list = {v: [] for v in range(n)}
    for u, v in edges:
        adj_list[u].append(v)
        adj_list[v].append(u)
    adj = {1 << v: sum(1 << u for u in adj_list[v]) for v in range(n)}
    postorder, children = rooted_order(n, adj_list, root=0)
    cc = (
        [list(bit_components(full, adj, gone)) for gone in range(1 << n)]
        if brute_minmax else None
    )
    subs = list(tree_two_matchings(edges))
    mats = [(v, (-1) ** k) for k, v, d in subs if d <= 1]

    capacity = {}
    witness_s = {}
    for allowed in range(1 << n):
        cap = max(k + (allowed & ~v).bit_count() for k, v, _ in subs)
        rest = full ^ allowed
        p_r, s_mask = greedy_path_cover_witness(postorder, children, rest)
        blocks_s = list(bit_components(full, adj, s_mask))
        c_r_s = sum(1 for blk in blocks_s if blk & rest)
        assert c_r_s - s_mask.bit_count() == p_r
        assert n - cap == p_r
        if brute_minmax:
            brute_val = max(
                sum(1 for blk in blocks if blk & rest) - gone.bit_count()
                for gone, blocks in enumerate(cc)
            )
            assert brute_val == p_r
            tally['brute_minmax_pairs'] += 1
        capacity[allowed] = cap
        witness_s[allowed] = s_mask
        tally['minmax_pairs'] += 1

    key_fns = {name: order_key_fn(name, n) for name in orders}

    for j in range(1, n + 1):
        loops = []
        for v, cap in capacity.items():
            if cap >= j and not any((v & w) == w for w in loops):
                loops.append(v)

        basis = {}
        for v in loops:
            poly = Counter()
            for m, sign in mats:
                if (m & v) == m:
                    poly[m ^ v] += sign
            assert poly[v] == 1
            for mon, coeff in poly.items():
                if coeff != 0 and mon != v:
                    assert (mon & v) == mon and mon != v
            basis[v] = poly

        for a in loops:
            for b in loops:
                if a == b:
                    continue
                for mon, coeff in basis[a].items():
                    if coeff != 0:
                        assert (mon & b) != b

        for order_name, kfn in key_fns.items():
            for a, b in combinations(loops, 2):
                if not (a & b):
                    tally[f'coprime_{order_name}'] += 1
                    continue
                diff = Counter()
                for x, sign in ((a, 1), (b, -1)):
                    lift = (a | b) ^ x
                    for m, c in basis[x].items():
                        diff[m | lift] += sign * c
                while any(diff.values()):
                    lead = max(
                        (m for m, c in diff.items() if c), key=kfn
                    )
                    div = next(
                        (v for v in loops if (v & lead) == v), None
                    )
                    if div is None:
                        raise AssertionError(
                            f'Nonzero remainder: order={order_name} j={j}'
                        )
                    scalar = diff[lead]
                    lift = lead ^ div
                    for m, c in basis[div].items():
                        diff[m | lift] -= c * scalar
                tally[f'overlap_{order_name}'] += 1

        if check_spec:
            for allowed in range(1 << n):
                if capacity[allowed] >= j:
                    continue
                exact_spec_check(
                    n, adj_list, full, adj, allowed, witness_s[allowed], j
                )
                tally['exact_q_rank_specs'] += 1

        tally['tree_orders'] += 1
    tally['trees'] += 1


def verify_worked_t7():
    """Verify worked 7-vertex double-branched caterpillar T_7."""
    n = 7
    edges = ((0, 1), (1, 2), (2, 3), (1, 4), (1, 5), (2, 6))
    full = (1 << n) - 1
    adj_list = {v: [] for v in range(n)}
    for u, v in edges:
        adj_list[u].append(v)
        adj_list[v].append(u)
    adj = {1 << v: sum(1 << u for u in adj_list[v]) for v in range(n)}
    postorder, children = rooted_order(n, adj_list, root=0)
    subs = list(tree_two_matchings(edges))
    nu2 = max(k for k, _, _ in subs)

    cap = {}
    for allowed in range(1 << n):
        cap[allowed] = max(
            k + (allowed & ~v).bit_count() for k, v, _ in subs
        )
    basis_sizes = {}
    for j in range(1, n + 1):
        loops = []
        for v, c in cap.items():
            if c >= j and not any((v & w) == w for w in loops):
                loops.append(v)
        basis_sizes[j] = len(loops)

    b2_mask = (1 << 0) | (1 << 2) | (1 << 6)
    r2_mask = full ^ b2_mask
    p2, s2_mask = greedy_path_cover_witness(postorder, children, r2_mask)
    rk2, diag2 = exact_spec_check(n, adj_list, full, adj, b2_mask, s2_mask, 6)
    x3_val = diag2[3]

    # Repeat the arithmetic and the assertion of Box 1, then compare the
    # value with the one from exact_spec_check:
    t = Fraction(12)
    x = [t**2, t, 3*t**2, Fraction(0),
         Fraction(0), Fraction(0), 7*t**2]
    # Component {2,3,6}, w=3: H=[[x2,-1],[-1,x6]]
    x[3] = x[6] / (x[2]*x[6] - 1)
    # Null vectors on {4}, {5}, {2,3,6} => rank<=5
    assert x[3]*x[2]*x[6] - x[3] == x[6]
    assert x[3] == x3_val
    return {
        'n': n,
        'nu2': nu2,
        'b5_size': basis_sizes[5],
        'b6_size': basis_sizes[6],
        'b7_size': basis_sizes[7],
        'j6_p_r': p2,
        'j6_s_size': s2_mask.bit_count(),
        'j6_c_r': p2 + s2_mask.bit_count(),
        'j6_rank_t12': rk2,
        'j6_x3_num': x3_val.numerator,
        'j6_x3_den': x3_val.denominator,
        'j6_x0_t12': int(diag2[0]),
        'j6_x1_t12': int(diag2[1]),
        'j6_x2_t12': int(diag2[2]),
        'j6_x6_t12': int(diag2[6]),
    }


def main():
    max_order_all = 9
    max_order_multi = 8
    max_order_brute = 7
    max_order_spec = 5

    trees_by_n = nonisomorphic_trees_up_to(max_order_all)
    orders_all = ('deglex', 'pure_lex', 'rev_pure_lex', 'weighted_lex')
    per_order = {}
    totals = Counter()

    for n in range(1, max_order_all + 1):
        t_n = Counter()
        use_orders = orders_all if n <= max_order_multi else ('deglex',)
        for edges in trees_by_n[n]:
            verify_tree(
                n,
                edges,
                t_n,
                orders=use_orders,
                brute_minmax=(n <= max_order_brute),
                check_spec=(n <= max_order_spec),
            )
        per_order[n] = t_n
        totals += t_n

    t7 = verify_worked_t7()

    here = Path(__file__).resolve().parent
    em = Emitter(here / 'numbers.json')
    em.emit('max_order_all', max_order_all,
            note='input_param: maximum tree order for exhaustive deglex and min-max census')
    em.emit('max_order_multi', max_order_multi,
            note='input_param: maximum tree order for four-order universal GB verification')
    em.emit('max_order_brute', max_order_brute,
            note='input_param: maximum tree order for brute-force 2^n separator verification')
    em.emit('max_order_spec', max_order_spec,
            note='input_param: maximum tree order for exhaustive exact-Q rank specializations')

    for n in range(1, max_order_all + 1):
        tn = per_order[n]
        em.emit(f'trees_n{n}', tn['trees'])
        em.emit(f'minmax_n{n}', tn['minmax_pairs'])
        em.emit(f'orders_n{n}', tn['tree_orders'])
        em.emit(f'overlap_deglex_n{n}', tn['overlap_deglex'])
        em.emit(f'coprime_deglex_n{n}', tn['coprime_deglex'])

    em.emit('total_trees_n1_9', totals['trees'])
    em.emit('total_trees_n1_8', sum(per_order[n]['trees'] for n in range(1, 9)))
    em.emit('total_minmax_n1_9', totals['minmax_pairs'])
    em.emit('total_minmax_n1_8',
            sum(per_order[n]['minmax_pairs'] for n in range(1, 9)))
    em.emit('total_brute_minmax_n1_7', totals['brute_minmax_pairs'])
    em.emit('total_tree_orders_n1_9', totals['tree_orders'])
    em.emit('total_tree_orders_n1_8',
            sum(per_order[n]['tree_orders'] for n in range(1, 9)))
    em.emit('total_overlap_deglex_n1_9', totals['overlap_deglex'])
    em.emit('total_coprime_deglex_n1_9', totals['coprime_deglex'])
    em.emit('total_spairs_deglex_n1_9',
            totals['overlap_deglex'] + totals['coprime_deglex'])

    ov_n8 = sum(per_order[n]['overlap_deglex'] for n in range(1, 9))
    cp_n8 = sum(per_order[n]['coprime_deglex'] for n in range(1, 9))
    em.emit('overlap_per_order_n1_8', ov_n8)
    em.emit('coprime_per_order_n1_8', cp_n8)
    em.emit('total_overlap_4orders_n1_8', 4 * ov_n8)
    em.emit('total_spairs_4orders_n1_8', 4 * (ov_n8 + cp_n8))
    em.emit('exact_q_rank_specs_n1_5', totals['exact_q_rank_specs'])
    em.emit('trees_n1_5', sum(per_order[n]['trees'] for n in range(1, 6)))
    em.emit('trees_n1_7', sum(per_order[n]['trees'] for n in range(1, 8)))

    em.emit('t7_n', t7['n'])
    em.emit('t7_nu2', t7['nu2'])
    em.emit('t7_b5_size', t7['b5_size'])
    em.emit('t7_b6_size', t7['b6_size'])
    em.emit('t7_b7_size', t7['b7_size'])
    em.emit('t7_j6_p_r', t7['j6_p_r'])
    em.emit('t7_j6_s_size', t7['j6_s_size'])
    em.emit('t7_j6_c_r', t7['j6_c_r'])
    em.emit('t7_j6_rank_t12', t7['j6_rank_t12'])
    em.emit('t7_j6_x3_num', t7['j6_x3_num'])
    em.emit('t7_j6_x3_den', t7['j6_x3_den'])
    em.emit_ratio('t7_j6_x3_frac', t7['j6_x3_num'], t7['j6_x3_den'], sep='/')
    em.emit('t7_j6_x0_t12', t7['j6_x0_t12'])
    em.emit('t7_j6_x1_t12', t7['j6_x1_t12'])
    em.emit('t7_j6_x2_t12', t7['j6_x2_t12'])
    em.emit('t7_j6_x6_t12', t7['j6_x6_t12'])

    em.check('total_trees_95', totals['trees'] == 95)
    em.check('total_minmax_31886', totals['minmax_pairs'] == 31886)
    em.check('total_minmax_n8_7822',
             sum(per_order[n]['minmax_pairs'] for n in range(1, 9)) == 7822)
    em.check('total_overlap_14812', totals['overlap_deglex'] == 14812)
    em.check('total_coprime_2649', totals['coprime_deglex'] == 2649)
    em.check('four_orders_agree',
             all(totals[f'overlap_{o}'] == ov_n8
                 for o in ('pure_lex', 'rev_pure_lex', 'weighted_lex')))
    em.check('t7_schur_exact',
             t7['j6_x3_num'] == 1008 and t7['j6_x3_den'] == 435455)
    em.check('t7_rank_bound', t7['j6_rank_t12'] <= 5)

    em.save()


if __name__ == '__main__':
    main()
