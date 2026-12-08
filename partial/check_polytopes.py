#!/usr/bin/env python3
"""check_polytopes.py: exact check of five fixed-point-free bases (m = 3), with a negative control.

Setting (MathOverflow 389307, the weak form of T. Banakh's Lviv Scottish Book problem; MathOverflow
388960 is the strong form).  K = -K is a convex body in R^3.  A direction u != 0 is admissible if every
line x + R u through a boundary point x meets the boundary in at most two points.  For admissible u,
theta_u sends a boundary point x to the other boundary point on x + R u, or to x itself if there is
none ("x is alone on its u-line").  The question asks for admissible u_1, ..., u_m such that
F = theta_{u_m} o ... o theta_{u_1} has no fixed point on the boundary.  With m = 3 independent
directions this is the strong form ("non-extremal basis").

Every body below is a polytope K = {x : <g, x> <= c for (g, c) in its inequality list}, with integer
normals g, integers c > 0, and the list closed under (g, c) -> (-g, c); so K = -K, 0 is an interior
point, and K is bounded because the normals span R^3 (checked).  For each body and its three
directions the script checks, in exact rational arithmetic:

  (a) admissible:   <g, u> != 0 for every facet normal g;
  (b) independent:  det(u_1, u_2, u_3) != 0;
  (c) X-ray cover:  every boundary point is X-rayed by at least one u_i, i.e. is not alone on its
                    u_i-line (for admissible u this is the same as: the line meets the interior).
                    Checked face by face on the exact face lattice (vertices, edges, facets).

Why (a), (b), (c) give a composition without fixed points:
  1. theta_existsUnique (CubeTheorem.lean; hypotheses: HonestAdmissible K u, x in frontier K) says
     that for an admissible u the relation Theta K u is the graph of a map theta_u on the boundary.
     So a fixed point p of F = theta_{u_3} o theta_{u_2} o theta_{u_1} is the same thing as a closed
     Theta-chain p = x_0 -> x_1 -> x_2 -> x_3 = p with steps u_1, u_2, u_3.  (a) gives HonestAdmissible
     for a polytope (proof at admissible() below).
  2. closed_chain_iff_of_linearIndependent (CubeTheorem.lean) has a single hypothesis,
     LinearIndependent R u, and holds for every set K: a closed chain through p exists iff p is a
     boundary point alone on every line p + R u_i.  (b) is that hypothesis (three vectors in R^3 are
     linearly independent iff their determinant is nonzero).
  3. The shadow criterion for polytopes (proof at alone() below) and (c) say that no boundary point
     is alone on all three lines.
  Hence F has no fixed point, and the same holds for every order of the three maps.

Independent cross-check: F is computed directly, by exact chord computations, at every point of a
rational grid with several hundred boundary points per facet; the script confirms F(x) != x at every
grid point and reports the least |F(x) - x|.  The grid meets the relative interior of every face, and
any fixed point of F would fill the relative interior of a whole face (steps 2 and 3), so this
second code path (chords only, no sign test) would also detect any failure of (c).

Negative control: on the cube [-1,1]^3 no admissible triple passes (c) (S. A. Bîsceanu's vertex
count: an admissible u X-rays only the two vertices +-sgn(u)), so the test is able to fail.

Standard library only; exact arithmetic with fractions.Fraction; runs in seconds:
    python3 -I check_polytopes.py
Exit status 0 if and only if every check passes.
"""

import argparse
import itertools
import math
import platform
import random
import sys
import time
from fractions import Fraction as Q

# ------------------------------------------------------------------------------------------------
# The bodies.  'upper' lists pairs (g, c); the body is {x : |<g, x>| <= c for every pair}, that is the
# inequalities <g, x> <= c and <-g, x> <= c.  These are exactly the coordinates for which the
# directions were found by an earlier random search over small-integer triples (the directions are
# valid for these coordinates; under a linear change of coordinates x -> T x they become T u_i).
# 'expect' = (vertices, edges, facets, {polygon size: number of facets of that size}).
# 'dirs' = [u_1, u_2, u_3], applied in this order: F = theta_{u_3} o theta_{u_2} o theta_{u_1}.
# ------------------------------------------------------------------------------------------------
BODIES = [
    dict(name='octahedron',
         upper=[((1, 1, 1), 1), ((1, -1, 1), 1), ((1, 1, -1), 1), ((1, -1, -1), 1)],
         plain='|x| + |y| + |z| <= 1',
         expect=(6, 12, 8, {3: 8}),
         dirs=[(1, 0, 3), (2, -3, 0), (1, 0, 0)]),
    dict(name='rhombic dodecahedron',
         upper=[((1, 1, 0), 1), ((1, -1, 0), 1), ((1, 0, 1), 1), ((1, 0, -1), 1),
                ((0, 1, 1), 1), ((0, 1, -1), 1)],
         plain='|x| + |y| <= 1, |x| + |z| <= 1, |y| + |z| <= 1',
         expect=(14, 24, 12, {4: 12}),
         dirs=[(2, 0, 1), (1, -3, 2), (1, 0, -2)]),
    dict(name='cuboctahedron',
         upper=[((1, 0, 0), 1), ((0, 1, 0), 1), ((0, 0, 1), 1),
                ((1, 1, 1), 2), ((1, -1, 1), 2), ((1, 1, -1), 2), ((1, -1, -1), 2)],
         plain='|x|, |y|, |z| <= 1 and |x| + |y| + |z| <= 2',
         expect=(12, 24, 14, {3: 8, 4: 6}),
         dirs=[(3, 2, 3), (1, -3, -3), (1, 1, -1)]),
    dict(name='truncated octahedron',
         upper=[((1, 0, 0), 2), ((0, 1, 0), 2), ((0, 0, 1), 2),
                ((1, 1, 1), 3), ((1, -1, 1), 3), ((1, 1, -1), 3), ((1, -1, -1), 3)],
         plain='|x|, |y|, |z| <= 2 and |x| + |y| + |z| <= 3',
         expect=(24, 36, 14, {4: 6, 6: 8}),
         dirs=[(2, 3, 3), (-2, 3, -3), (-2, 2, 1)]),
    dict(name='hexagonal prism',
         upper=[((1, 0, 0), 1), ((0, 1, 0), 1), ((1, -1, 0), 1), ((0, 0, 1), 1)],
         plain='|x| <= 1, |y| <= 1, |x - y| <= 1, |z| <= 1',
         expect=(12, 18, 8, {4: 6, 6: 2}),
         dirs=[(2, 1, 2), (1, 3, -3), (-1, 3, 1)]),
]
CUBE = dict(name='cube', upper=[((1, 0, 0), 1), ((0, 1, 0), 1), ((0, 0, 1), 1)],
            plain='|x|, |y|, |z| <= 1', expect=(8, 12, 6, {4: 6}))

SEED = 20261208          # fixed seed: the run is reproducible
PER_FACET = 300          # target number of grid points per facet for the cross-check

FAILS = []


def ok(cond, what):
    """Record one check; print and remember a failure."""
    if not cond:
        FAILS.append(what)
        print('  FAIL: ' + what)
    return bool(cond)


# ------------------------------------------------------------------------------------------------
# Exact linear algebra in R^3 (tuples of int or Fraction).
# ------------------------------------------------------------------------------------------------
def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def mul(s, a):
    return (s * a[0], s * a[1], s * a[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def det3(a, b, c):
    return dot(a, cross(b, c))


def rank(vectors):
    """Exact rank of a list of vectors in Q^3 (Gaussian elimination over Fraction)."""
    rows = [[Q(t) for t in v] for v in vectors]
    r = 0
    for col in range(3):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def fq(q):
    return str(q.numerator) if q.denominator == 1 else '%d/%d' % (q.numerator, q.denominator)


def fv(v):
    return '(' + ', '.join(fq(Q(t)) for t in v) + ')'


def fdir(u):
    return '(' + ','.join(str(t) for t in u) + ')'


def form(g):
    """The linear form <g, x> as text, e.g. (1, -1, 0) -> 'x - y'."""
    out = ''
    for coef, name in zip(g, 'xyz'):
        if coef == 0:
            continue
        term = name if abs(coef) == 1 else '%d%s' % (abs(coef), name)
        if out == '':
            out = ('-' if coef < 0 else '') + term
        else:
            out += (' - ' if coef < 0 else ' + ') + term
    return out


# ------------------------------------------------------------------------------------------------
# Polytopes and their face lattice.
# ------------------------------------------------------------------------------------------------
class Polytope:
    """K = {x : <G[i], x> <= C[i] for every i}, built from the 'upper' pairs and their negatives."""

    def __init__(self, spec):
        self.name = spec['name']
        self.upper = [(tuple(g), c) for g, c in spec['upper']]
        self.G, self.C = [], []
        for g, c in self.upper:
            for s in (1, -1):
                self.G.append(tuple(s * t for t in g))
                self.C.append(c)
        self.m = len(self.G)
        self._vertices()
        self._edges()
        self._facets()
        self.faces = ([('vertex', k, self.NV[k]) for k in range(len(self.V))] +
                      [('edge', (k, l), N) for k, l, N in self.E] +
                      [('facet', i, self.NF[i]) for i in range(self.m)])

    def active(self, x):
        """Indices of the inequalities that are tight at x (x must lie in K)."""
        return frozenset(i for i in range(self.m) if dot(self.G[i], x) == self.C[i])

    def contains(self, x):
        return all(dot(g, x) <= c for g, c in zip(self.G, self.C))

    def _vertices(self):
        # Every vertex is the unique solution of three tight inequalities with independent normals,
        # so solving all such triples and keeping the feasible solutions finds every vertex.
        found = {}
        for i, j, k in itertools.combinations(range(self.m), 3):
            gi, gj, gk = self.G[i], self.G[j], self.G[k]
            d = det3(gi, gj, gk)
            if d == 0:
                continue
            num = add(add(mul(self.C[i], cross(gj, gk)), mul(self.C[j], cross(gk, gi))),
                      mul(self.C[k], cross(gi, gj)))
            x = tuple(Q(t, d) for t in num)             # Cramer's rule: M x = (C_i, C_j, C_k)
            assert dot(gi, x) == self.C[i] and dot(gj, x) == self.C[j] and dot(gk, x) == self.C[k]
            if self.contains(x):
                found[x] = True
        self.V = sorted(found)
        self.NV = [self.active(v) for v in self.V]

    def _edges(self):
        # In a 3-polytope two distinct vertices span an edge iff they lie on two common facets
        # (the two facets meet in a face of dimension <= 1 that contains both).  The relative
        # interior of the edge [v, w] has active set N(v) & N(w): an affine function that is <= c on
        # the segment equals c at an inner point iff it equals c at both ends.
        self.E = []
        for k, l in itertools.combinations(range(len(self.V)), 2):
            common = self.NV[k] & self.NV[l]
            if len(common) >= 2:
                self.E.append((k, l, common))

    def _facets(self):
        # Facet i: the vertices on the plane <G[i], x> = C[i].  The relative interior of a face is
        # made of strictly positive convex combinations of all its vertices, so its active set is
        # the intersection of the vertices' active sets.
        self.FV, self.NF, self.cycle = [], [], []
        for i in range(self.m):
            vs = [k for k in range(len(self.V)) if i in self.NV[k]]
            self.FV.append(vs)
            self.NF.append(frozenset.intersection(*[self.NV[k] for k in vs]) if vs else frozenset())
            # cyclic order of the facet's vertices along the edges lying in the facet
            adj = {k: [] for k in vs}
            for k, l, common in self.E:
                if i in common:
                    adj[k].append(l)
                    adj[l].append(k)
            order = []
            if vs and all(len(adj[k]) == 2 for k in vs):
                prev, cur = None, vs[0]
                while True:
                    order.append(cur)
                    nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
                    prev, cur = cur, nxt
                    if cur == vs[0] or len(order) > len(vs):
                        break
            self.cycle.append(order)

    def grid(self, per_facet=None, n_fixed=None):
        """Rational boundary grid: on each facet, fan triangles (centroid, v_j, v_{j+1}) carry the points
        centroid + (a/N)(v_j - centroid) + (b/N)(v_{j+1} - centroid), a, b >= 0, a + b <= N.  A k-gon
        gets 1 + k N (N + 1) / 2 distinct points.  N is the least value giving >= per_facet points, or
        n_fixed.  Returns (sorted list of distinct points, {facet: (N, count)})."""
        pts, info = set(), {}
        for i in range(self.m):
            vs = [self.V[k] for k in self.cycle[i]]
            k = len(vs)
            if n_fixed is not None:
                N = n_fixed
            else:
                N = 1
                while 1 + k * N * (N + 1) // 2 < per_facet:
                    N += 1
            c = tuple(sum(v[t] for v in vs) / k for t in range(3))
            here = set()
            for j in range(k):
                a_vec, b_vec = sub(vs[j], c), sub(vs[(j + 1) % k], c)
                for a in range(N + 1):
                    for b in range(N + 1 - a):
                        here.add(add(c, add(mul(Q(a, N), a_vec), mul(Q(b, N), b_vec))))
            ok(len(here) == 1 + k * N * (N + 1) // 2,
               '%s: facet %d fan grid has %d points, expected %d' % (self.name, i, len(here),
                                                                     1 + k * N * (N + 1) // 2))
            info[i] = (N, len(here))
            pts |= here
        return sorted(pts), info


def validate(P, spec):
    """Validate the H-description and the face lattice exactly; print a short report."""
    name = P.name
    nV, nE, nF = len(P.V), len(P.E), P.m
    eV, eE, eF, esizes = spec['expect']
    good = True
    good &= ok(all(c > 0 for c in P.C), name + ': right-hand sides positive (0 is an interior point)')
    good &= ok(all(any(t != 0 for t in g) for g in P.G), name + ': nonzero normals')
    good &= ok(rank([g for g, c in P.upper]) == 3, name + ': normals span R^3 (K is bounded)')
    par = [(i, j) for i, j in itertools.combinations(range(P.m), 2)
           if cross(P.G[i], P.G[j]) == (0, 0, 0) and dot(P.G[i], P.G[j]) > 0]
    good &= ok(not par, name + ': no two inequalities with positively parallel normals')
    # every inequality defines a facet: its vertices span a plane (affine dimension 2)
    for i in range(P.m):
        vs = [P.V[k] for k in P.FV[i]]
        dim2 = len(vs) >= 3 and rank([sub(v, vs[0]) for v in vs[1:]]) == 2
        good &= ok(dim2, '%s: inequality %s <= %d defines a facet' % (name, form(P.G[i]), P.C[i]))
        good &= ok(P.NF[i] == frozenset([i]), '%s: facet %d has active set {%d} on its relative interior'
                   % (name, i, i))
        cen = tuple(sum(v[t] for v in vs) / len(vs) for t in range(3)) if vs else (0, 0, 0)
        good &= ok(P.active(cen) == frozenset([i]), '%s: facet %d centroid active set' % (name, i))
        good &= ok(len(P.cycle[i]) == len(P.FV[i]) and len(set(P.cycle[i])) == len(P.FV[i]),
                   '%s: facet %d boundary is one cycle through its %d vertices' % (name, i, len(vs)))
    for k, v in enumerate(P.V):
        good &= ok(rank([P.G[i] for i in P.NV[k]]) == 3, '%s: vertex %s has 3 independent tight normals'
                   % (name, fv(v)))
    for k, l, common in P.E:
        good &= ok(len(common) == 2, '%s: edge %s-%s lies in exactly two facets' % (name, fv(P.V[k]), fv(P.V[l])))
        mid = mul(Q(1, 2), add(P.V[k], P.V[l]))
        good &= ok(P.active(mid) == common, '%s: edge midpoint active set' % name)
    degs = [sum(1 for k2, l2, _ in P.E if k in (k2, l2)) for k in range(nV)]
    good &= ok(min(degs) >= 3 and sum(degs) == 2 * nE, name + ': vertex degrees >= 3, sum = 2E')
    sizes = {}
    for i in range(P.m):
        sizes[len(P.FV[i])] = sizes.get(len(P.FV[i]), 0) + 1
    good &= ok(sum(len(P.FV[i]) for i in range(P.m)) == 2 * nE, name + ': facet sizes sum to 2E')
    good &= ok(nV - nE + nF == 2, '%s: Euler V - E + F = %d - %d + %d = %d' % (name, nV, nE, nF, nV - nE + nF))
    good &= ok((nV, nE, nF) == (eV, eE, eF), '%s: (V, E, F) = %s, expected %s' % (name, (nV, nE, nF), (eV, eE, eF)))
    good &= ok(sizes == esizes, '%s: facet polygons %s, expected %s' % (name, sizes, esizes))
    vset = set(P.V)
    good &= ok(all(tuple(-t for t in v) in vset for v in P.V), name + ': vertex set is centrally symmetric')
    ineq = ', '.join('|%s| <= %d' % (form(g), c) for g, c in P.upper)
    poly = ' + '.join('%d %s' % (sizes[s], {3: 'triangles', 4: 'quadrilaterals', 6: 'hexagons'}.get(s, '%d-gons' % s))
                      for s in sorted(sizes))
    print('  inequalities: %s   [%s]' % (ineq, spec['plain']))
    print('  face lattice: V = %d, E = %d, F = %d (%s); V - E + F = %d; every inequality is a facet: %s'
          % (nV, nE, nF, poly, nV - nE + nF, 'yes' if good else 'NO'))
    return good


# ------------------------------------------------------------------------------------------------
# (a) admissibility, (c) shadow criterion.
# ------------------------------------------------------------------------------------------------
def admissible(P, u):
    """u is admissible for the polytope iff <g, u> != 0 for every facet normal g.

    A line meets the boundary in more than two points iff it contains a boundary segment, so this
    is the statement: a boundary segment parallel to u exists iff u is parallel to some facet.
    - If <g, u> = 0 for the normal g of a facet, take x in the relative interior of that facet (only
      g is tight there; checked in validate()).  For small |t| the point x + t u keeps g tight and the
      other inequalities strict, so it stays in the facet: infinitely many boundary points on one line.
    - Conversely, let a line in direction u carry three boundary points p < q < r.  K is convex, so the
      open segment (p, r) lies in the boundary (an interior point s of it would make the whole open
      segment interior: [s, p) and [s, r) consist of interior points; but q is not interior).  Let g be
      an inequality tight at the midpoint z of [p, r].  The affine function <g, .> is <= c on [p, r]
      and equals c at the inner point z, so it is constant on [p, r]; hence <g, r - p> = 0 and
      <g, u> = 0.  So <g, u> != 0 for all g (every inequality here is a facet) gives at most two
      boundary points on every u-line: honest admissibility (encard <= 2) as in CubeTheorem.lean."""
    return all(dot(g, u) != 0 for g in P.G)


def alone(P, N, u):
    """Shadow criterion.  A boundary point x with active set N is alone on its u-line iff N contains
    a normal g with <g, u> > 0 and a normal g' with <g', u> < 0.

    Proof.  {t : x + t u in K} is a closed bounded interval [t_-, t_+] containing 0 (K is compact and
    convex), and both ends x + t_- u, x + t_+ u are boundary points.  A tight g with <g, u> > 0 forbids
    every t > 0, so then t_+ = 0; if every tight g has <g, u> <= 0, the tight inequalities allow t > 0
    and the others have slack, so t_+ > 0.  Likewise t_- = 0 iff some tight g has <g, u> < 0.  And x is
    alone iff t_- = t_+ = 0.  The active set is constant on the relative interior of each face, so the
    test runs once per face.  A facet point (N = {g}) is never alone.  For admissible u, "not alone"
    is the same as "X-rayed" (the line meets the interior): a chord of positive length inside the
    boundary would carry infinitely many boundary points."""
    pos = neg = False
    for i in N:
        s = dot(P.G[i], u)
        if s > 0:
            pos = True
        elif s < 0:
            neg = True
    return pos and neg


def xray_cover(P, dirs):
    """For every face, the indices of the directions that X-ray it (exactly: are not alone there)."""
    return [(kind, label, N, [j for j, u in enumerate(dirs) if not alone(P, N, u)])
            for kind, label, N in P.faces]


# ------------------------------------------------------------------------------------------------
# Direct chord computations (cross-check; no sign test involved).
# ------------------------------------------------------------------------------------------------
def make_theta(P, u):
    """theta_u on the boundary, by exact chord computation: {t : x + t u in K} = [lo, hi], computed
    from all inequalities; for a boundary point and admissible u one end is t = 0 (else x would be
    inside a chord, so interior, or the chord would lie in the boundary); theta_u(x) = x + (lo + hi) u."""
    data = [(g, c, dot(g, u)) for g, c in zip(P.G, P.C)]
    if any(b == 0 for _, _, b in data):
        raise ValueError('direction not admissible')

    def theta(x):
        lo = hi = None
        for g, c, b in data:
            s = c - dot(g, x)
            if s < 0:
                raise ValueError('point outside K: %s' % fv(x))
            t = s / b
            if b > 0:
                if hi is None or t < hi:
                    hi = t
            elif lo is None or t > lo:
                lo = t
        if lo * hi != 0:
            raise ValueError('point %s is not an end of its chord' % fv(x))
        t = lo + hi
        return add(x, mul(t, u)) if t != 0 else x
    return theta


def compose_check(P, dirs, pts, involution):
    """Apply F = theta_{u_3} o theta_{u_2} o theta_{u_1} at every point.  Returns
    (number of exact fixed points, least squared displacement, a point attaining it, number of chord
    computations, number of involution failures, number of chord errors)."""
    thetas = [make_theta(P, u) for u in dirs]
    nfix, best, arg, nchords, inv_bad, errors = 0, None, None, 0, 0, 0
    fixed_pts = []
    for x in pts:
        y = x
        try:
            for th in thetas:
                z = th(y)
                nchords += 1
                if involution:
                    if th(z) != y:
                        inv_bad += 1
                    nchords += 1
                y = z
        except ValueError:
            errors += 1
            continue
        d = sub(y, x)
        d2 = dot(d, d)
        if d2 == 0:
            nfix += 1
            fixed_pts.append(x)
        if best is None or d2 < best:
            best, arg = d2, x
    return nfix, best, arg, nchords, inv_bad, errors, fixed_pts


def pointwise_agreement(P, dirs, pts):
    """For independent directions: F(x) = x exactly iff x is alone on all three lines (sign test on
    the active set of x).  Returns (number of disagreements, number of fixed points)."""
    thetas = [make_theta(P, u) for u in dirs]
    bad = nfix = 0
    for x in pts:
        y = x
        for th in thetas:
            y = th(y)
        fixed = (y == x)
        N = P.active(x)
        predicted = all(alone(P, N, u) for u in dirs)
        nfix += fixed
        bad += (fixed != predicted)
    return bad, nfix


def unit_tests():
    """Chord computations against chords computed by hand."""
    cube = Polytope(CUBE)
    octa = Polytope(BODIES[0])
    a = (1, 1, -2)
    th_a = make_theta(cube, a)
    for z in (Q(-1), Q(-1, 2), Q(0), Q(1, 3), Q(1)):
        # on the edge (1, 1, z) the a-chord ends on the top face: ((1+z)/2, (1+z)/2, 1)
        ok(th_a((Q(1), Q(1), z)) == ((1 + z) / 2, (1 + z) / 2, Q(1)),
           'unit test: theta_a(1, 1, %s) on the cube' % fq(z))
    ok(make_theta(cube, (1, 1, 1))((Q(1), Q(0), Q(0))) == (Q(0), Q(-1), Q(-1)),
       'unit test: theta_(1,1,1)(1, 0, 0) = (0, -1, -1) on the cube')
    ok(make_theta(cube, (1, 1, 1))((Q(1), Q(-1), Q(0))) == (Q(1), Q(-1), Q(0)),
       'unit test: (1, -1, 0) is alone on its (1,1,1)-line on the cube')
    ok(make_theta(octa, (1, 0, 0))((Q(1, 2), Q(0), Q(1, 2))) == (Q(-1, 2), Q(0), Q(1, 2)),
       'unit test: theta_(1,0,0)(1/2, 0, 1/2) = (-1/2, 0, 1/2) on the octahedron')
    # (0, 0, 1) + t (1, 2, 4), t < 0: |t| + 2|t| + |1 + 4t| <= 1 holds iff t >= -2/7
    ok(make_theta(octa, (1, 2, 4))((Q(0), Q(0), Q(1))) == (Q(-2, 7), Q(-4, 7), Q(-1, 7)),
       'unit test: theta_(1,2,4)(0, 0, 1) = (-2/7, -4/7, -1/7) on the octahedron')
    # (0, 0, 1) + t (1, 3, 1): |t| + 3|t| + |1 + t| > 1 for every t != 0
    ok(make_theta(octa, (1, 3, 1))((Q(0), Q(0), Q(1))) == (Q(0), Q(0), Q(1)),
       'unit test: the vertex (0, 0, 1) of the octahedron is alone on its (1,3,1)-line')
    # the same facts through the sign test (active normals at (0, 0, 1): (+-1, +-1, 1))
    ok(alone(cube, cube.active((Q(1), Q(-1), Q(0))), (1, 1, 1)), 'unit test: sign test, cube edge')
    ok(not alone(octa, octa.active((Q(1), Q(0), Q(0))), (1, 0, 0)), 'unit test: sign test, octahedron vertex')
    ok(not alone(octa, octa.active((Q(0), Q(0), Q(1))), (1, 2, 4)), 'unit test: sign test, (1,2,4) X-rays (0,0,1)')
    ok(alone(octa, octa.active((Q(0), Q(0), Q(1))), (1, 3, 1)), 'unit test: sign test, (0,0,1) alone on (1,3,1)')
    print('  chord-map unit tests against hand-computed chords: %s' % ('passed' if not FAILS else 'FAILED'))


# ------------------------------------------------------------------------------------------------
# One body with its certificate.
# ------------------------------------------------------------------------------------------------
def check_certificate(spec, per_facet):
    t0 = time.time()
    P = Polytope(spec)
    dirs = [tuple(u) for u in spec['dirs']]
    print('\n== %s ==' % P.name)
    lattice = validate(P, spec)
    print('  directions (applied in this order): u1 = %s, u2 = %s, u3 = %s'
          % tuple(fdir(u) for u in dirs))
    if not lattice:
        # (c) and the grid are built on the validated face lattice
        print('  verdict: FAIL (face lattice invalid; remaining checks skipped)')
        return dict(name=P.name, V=len(P.V), E=len(P.E), F=P.m, dirs=dirs, det=det3(*dirs),
                    adm=all(admissible(P, u) for u in dirs), faces='-', grid=0, mind=float('nan'),
                    passed=False, P=None)

    # (a)
    adm = [admissible(P, u) for u in dirs]
    for j, u in enumerate(dirs):
        print('  (a) u%d: <g, u%d> over the facet normals g = +-(%s): %s -> %s'
              % (j + 1, j + 1, '; '.join(form(g) for g, c in P.upper),
                 ', '.join('%d' % dot(g, u) for g, c in P.upper),
                 'admissible' if adm[j] else 'NOT admissible'))
        ok(adm[j], '%s: u%d admissible' % (P.name, j + 1))

    # (b)
    d = det3(*dirs)
    ok(d != 0, '%s: directions independent' % P.name)
    print('  (b) det(u1, u2, u3) = %d -> %s' % (d, 'linearly independent' if d != 0 else 'DEPENDENT'))

    # (c)
    cover = xray_cover(P, dirs)
    bad = [f for f in cover if not f[3]]
    nface = {'vertex': 0, 'edge': 0, 'facet': 0}
    okface = {'vertex': 0, 'edge': 0, 'facet': 0}
    by_dir = {'vertex': [0, 0, 0], 'edge': [0, 0, 0], 'facet': [0, 0, 0]}
    for kind, label, N, by in cover:
        nface[kind] += 1
        okface[kind] += bool(by)
        for j in by:
            by_dir[kind][j] += 1
    plural = {'vertex': 'vertices', 'edge': 'edges', 'facet': 'facets'}
    for kind in ('vertex', 'edge', 'facet'):
        print('  (c) %-8s X-rayed by some u_i: %2d/%-2d   (by u1: %2d, u2: %2d, u3: %2d)'
              % (plural[kind], okface[kind], nface[kind], *by_dir[kind]))
    print('      vertices and the directions that X-ray them:')
    vlines = []
    for kind, label, N, by in cover:
        if kind == 'vertex':
            vlines.append('%-22s %-9s' % (fv(P.V[label]), ','.join('u%d' % (j + 1) for j in by) or 'NONE'))
    for r in range(0, len(vlines), 3):
        print('        ' + '  '.join(vlines[r:r + 3]))
    for kind, label, N, by in bad:
        where = fv(P.V[label]) if kind == 'vertex' else (
            fv(P.V[label[0]]) + '-' + fv(P.V[label[1]]) if kind == 'edge' else 'facet %d' % label)
        print('      NOT X-rayed: %s %s' % (kind, where))
    ok(not bad, '%s: every face X-rayed by some direction' % P.name)
    xr = not bad

    # cross-check on the fine grid, in the certificate's order
    pts, info = P.grid(per_facet=per_facet)
    counts = [cnt for (N, cnt) in info.values()]
    Ns = sorted(set((len(P.cycle[i]), info[i][0]) for i in info))
    face_hit = set(P.active(x) for x in pts)
    covered = all(N in face_hit for kind, label, N in P.faces)
    ok(covered, '%s: the grid meets the relative interior of every face' % P.name)
    print('  cross-check: %d distinct boundary grid points (%d to %d per facet; N per %s); the grid meets'
          ' every face: %s'
          % (len(pts), min(counts), max(counts),
             ', '.join('%d-gon N=%d' % s for s in Ns), 'yes' if covered else 'NO'))
    if not all(adm):
        # theta_u is not a map for a non-admissible u; nothing to compute
        nfix, mind, errors, inv_bad = None, float('nan'), None, None
        print('    skipped: the chord maps are defined only for admissible directions')
    else:
        nfix, best, arg, nchords, inv_bad, errors, _ = compose_check(P, dirs, pts, involution=True)
        ok(errors == 0, '%s: chord computations consistent (boundary points, one end at t = 0)' % P.name)
        ok(inv_bad == 0, '%s: theta_u(theta_u(y)) = y at every chord' % P.name)
        ok(nfix == 0, '%s: no grid point with F(x) = x' % P.name)
        mind = math.sqrt(best) if best is not None else float('nan')
        print('    F = theta_u3 o theta_u2 o theta_u1 computed by %d exact chord computations (with the'
              ' involution check theta_u(theta_u(y)) = y: %d failures)' % (nchords, inv_bad))
        print('    exact fixed points on the grid: %d;  min |F(x) - x| = %.4f at x = %s'
              % (nfix, mind, fv(arg)))

        # all six orders, coarse grid; pointwise agreement with the sign test (independent triples only:
        # for dependent directions the basis lemma does not apply)
        cpts, _ = P.grid(n_fixed=3)
        order_min, order_fix, agree_bad = [], 0, 0
        for perm in itertools.permutations(range(3)):
            pd = [dirs[j] for j in perm]
            n2, b2, a2, _, _, e2, _ = compose_check(P, pd, cpts, involution=False)
            ok(n2 == 0 and e2 == 0, '%s: order %s has no fixed grid point' % (P.name, perm))
            order_fix += n2
            order_min.append(math.sqrt(b2))
            if d != 0:
                bad2, _ = pointwise_agreement(P, pd, cpts)
                agree_bad += bad2
        if d != 0:
            ok(agree_bad == 0, '%s: chord computation agrees with the sign test at every coarse grid point'
               % P.name)
        print('    all 6 orders of the three maps, coarse grid (%d points): exact fixed points %d; min |F(x) - x|'
              ' per order: %s; pointwise agreement with the sign test: %s'
              % (len(cpts), order_fix, ', '.join('%.3f' % t for t in order_min),
                 ('yes' if agree_bad == 0 else 'NO') if d != 0 else 'not applicable (dependent)'))
    passed = lattice and all(adm) and d != 0 and xr and nfix == 0 and errors == 0 and inv_bad == 0 and covered
    print('  verdict: %s  (%.1fs)' % ('PASS: F has no fixed point (by (a), (b), (c) and the basis lemma)'
                                      if passed else 'FAIL', time.time() - t0))
    return dict(name=P.name, V=len(P.V), E=len(P.E), F=P.m, dirs=dirs, det=d, adm=all(adm),
                faces='%d/%d' % (sum(okface.values()), sum(nface.values())), grid=len(pts),
                mind=mind, passed=passed, P=P)


# ------------------------------------------------------------------------------------------------
# Negative control on the cube, and random triples on the five bodies.
# ------------------------------------------------------------------------------------------------
def rand_dir(rng, P, R=3):
    while True:
        u = tuple(rng.randint(-R, R) for _ in range(3))
        if u != (0, 0, 0) and admissible(P, u):
            return u


def face_masks(P, vectors):
    """Bit mask of the faces each vector X-rays."""
    masks = {}
    for u in vectors:
        if u not in masks:
            masks[u] = sum(1 << f for f, (kind, label, N) in enumerate(P.faces) if not alone(P, N, u))
    return masks


def negative_control():
    t0 = time.time()
    print('\n== Negative control: the cube [-1,1]^3 (%s) ==' % CUBE['plain'])
    P = Polytope(CUBE)
    if not validate(P, CUBE):
        print('  verdict: FAIL (face lattice invalid; negative control skipped)')
        return dict(random=0, random_indep=0, random_pass=-1, box=0, box_indep=0, box_pass=-1,
                    unx_min=-1, unx_max=-1)
    full = (1 << len(P.faces)) - 1
    vmask = sum(1 << f for f, (kind, label, N) in enumerate(P.faces) if kind == 'vertex')
    rng = random.Random(SEED)

    # Bîsceanu's count: an admissible u X-rays exactly the two vertices +-sgn(u)
    box = [u for u in itertools.product((-2, -1, 0, 1, 2), repeat=3) if u != (0, 0, 0) and admissible(P, u)]
    rnd = [[rand_dir(rng, P) for _ in range(3)] for _ in range(1000)]
    allv = set(box) | set(u for tr in rnd for u in tr)
    masks = face_masks(P, allv)
    count_ok = True
    for u in allv:
        xv = [P.V[label] for kind, label, N in P.faces if kind == 'vertex' and not alone(P, N, u)]
        sg = tuple(Q(1 if t > 0 else -1) for t in u)
        count_ok &= sorted(xv) == sorted([sg, tuple(-t for t in sg)])
    ok(count_ok, 'cube: each admissible direction X-rays exactly the vertices +-sgn(u)')
    print('  admissible on the cube = no zero coordinate (checked by (a) for %d vectors); each X-rays exactly'
          ' the two vertices +-sgn(u): %s' % (len(allv), 'yes' if count_ok else 'NO'))

    # 1000 random admissible small-integer triples
    indep = passed = 0
    unx = []
    for tr in rnd:
        if det3(*tr) != 0:
            indep += 1
        m = masks[tr[0]] | masks[tr[1]] | masks[tr[2]]
        passed += (m == full)
        unx.append(bin(vmask & ~m).count('1'))
    ok(passed == 0, 'cube: no random triple passes (c)')
    print('  1000 random admissible triples (entries in -3..3, seed %d): %d linearly independent; passing (c):'
          ' %d; vertices X-rayed by none of the three: min %d, max %d'
          % (SEED, indep, passed, min(unx), max(unx)))

    # every triple of distinct admissible vectors from the box {-2,...,2}^3
    ntr = indep_b = passed_b = 0
    for tr in itertools.combinations(box, 3):
        ntr += 1
        indep_b += det3(*tr) != 0
        passed_b += (masks[tr[0]] | masks[tr[1]] | masks[tr[2]]) == full
    ok(passed_b == 0, 'cube: no box triple passes (c)')
    print('  all %d triples of distinct admissible vectors with entries in {-2,...,2} (%d vectors): %d'
          ' linearly independent; passing (c): %d' % (ntr, len(box), indep_b, passed_b))

    # the chord computation finds the fixed points the sign test predicts
    cpts, _ = P.grid(n_fixed=3)
    shown = 0
    for tr in rnd:
        if det3(*tr) == 0:
            continue
        bad, nfix = pointwise_agreement(P, tr, cpts)
        ok(bad == 0 and nfix > 0, 'cube: chord computation finds the predicted fixed points for %s' % (tr,))
        fixed_v = [fv(v) for v in P.V if all(alone(P, P.active(v), u) for u in tr)]
        print('  triple %s: F(x) = x exactly at %d of %d coarse grid points, matching the sign test point by'
              ' point; fixed vertices %s' % ('; '.join(fdir(u) for u in tr), nfix, len(cpts), ', '.join(fixed_v)))
        shown += 1
        if shown == 3:
            break
    print('  verdict: %s  (%.1fs)' % ('as expected, no admissible basis of the cube passes; the test can fail'
                                      if passed == 0 and passed_b == 0 else 'UNEXPECTED', time.time() - t0))
    return dict(random=1000, random_indep=indep, random_pass=passed, box=ntr, box_indep=indep_b,
                box_pass=passed_b, unx_min=min(unx), unx_max=max(unx))


def discrimination(results):
    """Random admissible triples on the five bodies: (c) is not automatic, and where it fails the
    chord computation finds the fixed points that the sign test predicts."""
    t0 = time.time()
    print('\n== Random triples on the five bodies (the test discriminates) ==')
    rng = random.Random(SEED + 1)
    out = {}
    for r in results:
        P = r['P']
        if P is None:              # invalid face lattice, already reported
            continue
        cpts, _ = P.grid(n_fixed=3)
        tries, indep, passed = 400, 0, 0
        samples_pass, samples_fail = [], []
        for _ in range(tries):
            tr = [rand_dir(rng, P) for _ in range(3)]
            if det3(*tr) == 0:
                continue
            indep += 1
            good = all(by for kind, label, N, by in xray_cover(P, tr))
            passed += good
            (samples_pass if good else samples_fail).append(tr)
        agree = 0
        tested = samples_pass[:2] + samples_fail[:2]
        for tr in tested:
            bad, nfix = pointwise_agreement(P, tr, cpts)
            expect_fixed = tr in samples_fail
            ok(bad == 0 and (nfix > 0) == expect_fixed,
               '%s: chord computation and sign test agree for %s' % (P.name, tr))
            agree += (bad == 0 and (nfix > 0) == expect_fixed)
        out[P.name] = (tries, indep, passed)
        print('  %-21s %d random admissible triples (entries in -3..3): %d independent, %d pass (c);'
              ' chord computation agrees with the sign test on %d/%d sampled triples (%d pass, %d fail)'
              % (P.name, tries, indep, passed, agree, len(tested), len(samples_pass[:2]), len(samples_fail[:2])))
    print('  (%.1fs)' % (time.time() - t0))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--per-facet', type=int, default=PER_FACET, help='target grid points per facet')
    args = ap.parse_args()
    t0 = time.time()
    print('check_polytopes.py  (run %s UTC, Python %s, exact arithmetic: fractions.Fraction)'
          % (time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()), platform.python_version()))
    print('\n== Logic ==')
    print('  (a) admissible: <g, u> != 0 for every facet normal g  ==> HonestAdmissible (no boundary segment is'
          ' parallel to u)\n'
          '      ==> theta_existsUnique: Theta K u is the graph of theta_u, so fixed points of F are closed chains.\n'
          '  (b) det(u1, u2, u3) != 0 = LinearIndependent R u, the only hypothesis of'
          ' closed_chain_iff_of_linearIndependent\n'
          '      (stated for any set K): closed chains are exactly the boundary points alone on all three lines.\n'
          '  (c) shadow criterion (K compact convex polytope): x is alone on its u-line iff its active normals\n'
          '      take both signs on u; (c) checks that no face (vertex, edge, facet) is alone on all three lines.\n'
          '  So F = theta_u3 o theta_u2 o theta_u1 has no fixed point, in every order of the three maps.')
    print('\n== Preliminaries ==')
    unit_tests()
    results = [check_certificate(spec, args.per_facet) for spec in BODIES]
    neg = negative_control()
    disc = discrimination(results)

    print('\n== Summary: fixed-point-free bases (m = 3), exact check ==')
    head = '%-21s %3s %3s %3s  %-31s %4s %4s %4s %7s %6s %9s  %s' % (
        'body', 'V', 'E', 'F', 'directions u1; u2; u3', 'det', '(a)', '(b)', '(c)', 'grid', 'min|Fx-x|', 'result')
    print(head)
    print('-' * len(head))
    for r in results:
        print('%-21s %3d %3d %3d  %-31s %4d %4s %4s %7s %6d %9.4f  %s' % (
            r['name'], r['V'], r['E'], r['F'], '; '.join(fdir(u) for u in r['dirs']), r['det'],
            'yes' if r['adm'] else 'NO', 'yes' if r['det'] != 0 else 'NO', r['faces'], r['grid'], r['mind'],
            'PASS' if r['passed'] else 'FAIL'))
    print('(c) = faces (vertices + edges + facets) X-rayed by at least one direction / all faces;'
          ' grid = distinct boundary points where F was computed directly.')
    print('cube (negative control): %d/%d random admissible triples and %d/%d box triples pass (c), as'
          ' Bîsceanu\'s count requires (0 expected).'
          % (neg['random_pass'], neg['random'], neg['box_pass'], neg['box']))
    print('random triples on the five bodies, passing (c) among the independent ones: %s.'
          % ', '.join('%s %d/%d' % (k, v[2], v[1]) for k, v in disc.items()))
    print('remarks: fewer than three directions never span R^3 and always leave a closed chain (span lemma,\n'
          '  closed_chain_of_span_ne_top), so m = 3 is the least m for each of the five bodies: each has a\n'
          '  non-extremal basis.  For an invertible linear map T, theta^{TK}_{Tu} o T = T o theta^K_u, so the\n'
          '  directions T u_i serve T K; e.g. every right prism over a regular hexagon is a linear image of the\n'
          '  prism above (the hexagon |x|, |y|, |x - y| <= 1 is affinely regular).')
    print('\ntotal time %.1fs' % (time.time() - t0))
    if FAILS:
        print('RESULT: %d CHECK(S) FAILED' % len(FAILS))
        for f in FAILS:
            print('  - ' + f)
        sys.exit(1)
    print('RESULT: ALL CHECKS PASSED')
    sys.exit(0)


if __name__ == '__main__':
    main()
