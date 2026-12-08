# Toolkits

Reusable Lean 4 libraries built for the proofs in this repository. Each file imports only `Mathlib`, compiles on
its own, and contains no `sorry`. They cover ground Mathlib does not (yet): first hits of rays, refraction, drawings
of graphs in the plane and on the sphere without the Jordan curve theorem, confocal quadrics, discrepancy,
illumination, and solid angles of triangles and of simplex vertices.

**If you use one of these libraries, please cite this repository:** Jon Radoff, *Following the Light* (2026),
[doi:10.5281/zenodo.24730791](https://doi.org/10.5281/zenodo.24730791). The BibTeX entry is in the [Citation section of the main README](../README.md#citation), and
[CITATION.cff](../CITATION.cff) has the same data.

## The libraries

| Library | Lines | Namespace | Headline results | Used by |
|---|---:|---|---|---|
| [Rays.lean](Rays.lean) | 944 | `Rays` | `exists_first_hit`, `isVisible_of_first_hit`, `ray_meets_of_isBounded`, `face_dirs`, `persp_lipschitzOn`, `four_lit_faces`, `mt_hit_iff` (Möller–Trumbore is correct) | mo-171439, Q1 |
| [RigidMotions.lean](RigidMotions.lean) | 712 | `RigidMotions` | `mirror_eq_reflection`, `unfold_reflect`, `heron_le`, `rodriguesMat_mem_SO3`, `quatMat_mem_SO3`, `quatMat_surjective` | built alongside mo-171439 |
| [PlanarGraphs.lean](PlanarGraphs.lean) | 1,606 | `PlanarGraphs` | `windSum_mem_int`, `windSum_jump`, `euler_lower`, `card_edgeFinset_le` (E ≤ 3V − 6), `not_isPlaneDrawing_K5`, `not_isPlaneDrawing_K33` | planar prototype for mo-171439 |
| [SphereGeometry.lean](SphereGeometry.lean) | 5,812 | `SphereGeometry` | `areaSum_mem`, `areaSum_jump`, `not_isSphereDrawing_K5`, `three_convexCorners`, `six_pieces_general`, `arrangement_six_pieces` | mo-171439, Q2 |
| [Refraction.lean](Refraction.lean) | 1,642 | `Refraction` | `isRefraction_iff_tang`, `IsRefraction.sin`, `no_refraction_of_tir`, `fermat_of_snell`, `fermat_polyline`, `discrete_ray_eq`, `isSnellRay_ray`, `not_rayEquationFromSnell` | built alongside mo-500956 |
| [ConfocalQuadrics.lean](ConfocalQuadrics.lean) | 1,483 | `Sol35017` | `chasles`, `lagrange_sum`, `vandermonde_solve`, `cauchy_zero`, `parallel_accel`, `jacobi_system` | mo-35017 |
| [Discrepancy.lean](Discrepancy.lean) | 1,126 | `Discrepancy` | `gsum_D_f`, `comb_bound`, `exists_big_D`, `schmidt_anchored` (Schmidt's lower bound) | mo-332167, lower bound |
| [Halton.lean](Halton.lean) | 954 | `Halton` | `floor_radInv_eq_iff`, `card_elementary_box`, `box_error`, `halton_discrepancy` (Halton's theorem) | mo-332167, upper bound |
| [Illumination.lean](Illumination.lean) | 1,104 | `Illumination` | `coveredBy_of_illuminates`, `parallelepiped_coveredBy`, `normal_arc`, `exists_normal_of_not_illuminates`, `levi`, `levi_full` | the illumination appendix |
| [SolidAngle.lean](SolidAngle.lean) | 3,417 | `SolidAngle`, `SolidAngle.Simplex` | `toSphere_isometry_invariant`, `toSphere_lune`, `girard` (Girard's theorem), `van_oosterom_strackee`, `octant_triangle`, `toSphere_cap_ge`, `toSphere_slab_le`, `minSolidAngle_bounds`, `lower_exponent_sharp`, `upper_exponent_sharp`, `lower_order_attained`, `upper_order_attained` | mo-89807 (the bounds); added in 1.1.0 |

Each file starts with a module docstring that lists what it proves and how. Some highlights:

- **Rays.** First hits on closed sets and on finitely many compact pieces, visibility in Mathlib's sense
  (`IsVisible`), direction caps of planar pieces, a pinhole camera with Lipschitz transfer of null sets, and
  Möller–Trumbore's ray–triangle test with a correctness theorem.
- **PlanarGraphs and SphereGeometry.** Separation without the Jordan curve theorem: winding numbers by principal
  arguments in the plane, and on the sphere a sum of half-areas `arg((1 + y·a + a·b + b·y) + i det[y, a, b])` made
  constant by a quaternion telescoping identity. On top of it: faces, darts, Euler's bound, K₅ and K₃,₃, three convex
  corners of a face in a cap, and the six-pieces theorem for labelled great-circle arrangements.
- **Refraction.** Snell's law in vector form in any real inner product space, with the refracted direction, total
  internal reflection, Fermat's principle (no calculus), slabs, thin prisms and layered media; step media and Snell
  rays in ℝ³, and the resonant mesh-aligned rays of the mo-500956 counterexample.
- **ConfocalQuadrics.** Chasles' theorem, Joachimsthal's discriminant, divided differences and Cauchy systems, and
  the Jacobi–Darboux system for lines tangent to confocal caustics, in both directions and every dimension.
- **Discrepancy and Halton.** Schmidt's `log N` lower bound by Halász's Riesz product, with finite sums only, and
  Halton's upper bound for Halton and Hammersley point sets.
- **Illumination.** Illumination by directions gives a cover by smaller homothets in any dimension; parallelepipeds;
  Levi's planar theorem.
- **SolidAngle** (added in 1.1.0). Solid angles with Mathlib's sphere measure. Part A, in `ℝ³`: lunes measure
  `2(π − angle)` (Archimedes' computation and a rotation); Girard's theorem for spherical triangles, by counting lunes;
  and the Van Oosterom–Strackee formula `Ω = 2 arg(D + i |det(a, b, c)|)` for the solid angle of a triangle. Part B,
  in every dimension `d ≥ 2`: the minimum vertex solid angle of a `d`-simplex against `ρ = r/R`,
  `c_d ρ^(d−1) ≤ σ_min ≤ d² 2^(d−1) √ρ`, with spherical caps and bands as tools, and the sharpness of both exponents
  (corner pyramids).

## Using them

The files were compiled with Lean `v4.33.1` and Mathlib `v4.33.1` (commit `0df444a360eaa60ab8c11dca51a86af692955474`);
other Mathlib versions may need small fixes. Two ways to use one:

1. **Copy the file** into your project. It needs only `import Mathlib`. Keep its header, which carries the licence
   and the citation.
2. **Depend on this repository** with Lake, at a commit or tag, and import the module by its file name (`import Rays`,
   `import Discrepancy`, …):

   ```toml
   [[require]]
   name = "following_the_light"
   git = "https://github.com/metavert-io/following-the-light"
   rev = "main"
   ```

   Your project then has to use the same Lean and Mathlib versions as this one.

`lake build Toolkits` builds all ten. The CI of this repository builds them and checks that a headline theorem of
each depends only on `propext`, `Classical.choice` and `Quot.sound` ([scripts/check_axioms.py](../scripts/check_axioms.py)).

A few helper namespaces are named `CodexW…`: they hold lemmas that worker agents added while filling a proof
skeleton. ConfocalQuadrics also defines the mo-35017 statement's definitions in `OMA.S_mo_35017`, so do not import it
together with that statement module.

## Licence

The `.lean` files are under the MIT License, © 2026 Metavert LLC ([LICENSE](../LICENSE)). This README is under
CC BY 4.0, © 2026 Jon Radoff ([LICENSE-docs.md](../LICENSE-docs.md)).
