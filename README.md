# Following the Light

Eight problems about rays, light, projections and sampling, taken from MathOverflow and listed as open on [Left to Solve](https://lefttosolve.com), were answered with Lean 4 proofs that the Lean kernel accepts using only the standard axioms, and the proofs were merged into Left to Solve on 1 December 2026. This repository holds those eight formal statements and proofs byte for byte, a Lake project and CI that rebuild everything and audit the axioms, and a technical write-up of each result. The Lean toolkits built for the proofs are now a library of their own, [lean-ray-tracing][lrt] (see [Toolkits](#toolkits)).

https://github.com/user-attachments/assets/db6c5327-5077-4c4f-8bf1-d1763ae6ea93

[Watch the video (media/following-the-light.mp4, 2 min)](media/following-the-light.mp4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24730791.svg)](https://doi.org/10.5281/zenodo.24730791)
[![build](https://github.com/metavert-io/following-the-light/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/following-the-light/actions/workflows/build.yml)
[![Code: MIT](https://img.shields.io/badge/code%20and%20Lean-MIT-blue.svg)](LICENSE)
[![Docs: CC BY 4.0](https://img.shields.io/badge/docs-CC%20BY%204.0-lightgrey.svg)](LICENSE-docs.md)

## Overview

| # | Problem | Question, in one line | Answer | Lean lines | Toolkits |
|---|---|---|---|---|---|
| I | [mo-76832](https://mathoverflow.net/questions/76832) | Is there a 3D digital line that is minimally 6-connected, projects to 2D digital lines and is lattice-convex? | Yes, for every line of every admissible direction, through lattice points included | 1,275 | none (self-contained) |
| II | [mo-171439](https://mathoverflow.net/questions/171439) | Does a light inside a polyhedron always see part of four faces (Q1) and of six edges (Q2)? | Yes to both: four faces in positive area, six edges in positive length | 10,256 | [Rays][lrt-rays], [SphereGeometry][lrt-spheregeometry]; [PlanarGraphs][lrt-planargraphs], [RigidMotions][lrt-rigidmotions] built alongside |
| III | [mo-350565](https://mathoverflow.net/questions/350565) | What is the rigorous form of the rendering rule dω = \|cos θ\| dA / r²? | It holds for every Borel piece once each direction is counted with multiplicity; without multiplicity exactly where no point hides another | 885 | none (self-contained) |
| IV | [mo-89807](https://mathoverflow.net/questions/89807) | How do the minimum solid angle and the aspect ratio ρ = r/R of a d-simplex control each other? | c_d ρ^(d−1) ≤ σ_min ≤ d² 2^(d−1) √ρ in every dimension d ≥ 2 | 918 | a spherical-cap bound copied into the proof; the same bounds, with their sharpness, in [SolidAngle][lrt-solidangle] |
| V | [mo-500956](https://mathoverflow.net/questions/500956) | Does Snell's law on finer and finer step media give the ray equation in the limit? | No (disproof): mesh-aligned Snell rays can converge to a line that is not a ray | 802 | [Refraction][lrt-refraction] built alongside |
| VI | [mo-35017](https://mathoverflow.net/questions/35017) | Why do Jacobi's equations describe the lines tangent to confocal caustics? | They characterize them exactly, in both directions, in every dimension | 1,388 | [ConfocalQuadrics][lrt-confocalquadrics] |
| VII | [mo-309912](https://mathoverflow.net/questions/309912) | Can two perpendicular shadows of a regular simplex show the same vertices and edges? | Yes: a regular 9-simplex and two orthogonal 4-dimensional subspaces | 455 | none (self-contained) |
| VIII | [mo-332167](https://mathoverflow.net/questions/332167) | How fast does the best rectangle discrepancy a(N) of N points in the unit square go to zero? | a(N) ≍ log N / N, with (1/3072) log N / N ≤ a(N) ≤ 110 log N / N | 2,408 | [Discrepancy][lrt-discrepancy], [Halton][lrt-halton] |
| App. | [wpc-illumination-conjecture](https://lefttosolve.com/p/wpc-illumination-conjecture) R1, R1.H1 | The illumination conjecture, first step: the plane | Levi's theorem (1955), machine-checked; the conjecture stays open for n ≥ 3 | 258 + 885 | [Illumination][lrt-illumination] |

Lean lines are those of the merged proof files: 18,387 for the eight problems. The problem pages on Left to Solve are `https://lefttosolve.com/p/<id>`, for example [lefttosolve.com/p/mo-76832](https://lefttosolve.com/p/mo-76832). Each problem has a fuller write-up in [docs/](docs/).

**Partial result (added in 1.1.0).** [mo-389307](https://mathoverflow.net/questions/389307) asks whether some composition of chord maps of a centrally symmetric convex body has no fixed point on its boundary. For the 3-cube the least number of chord maps is five: Lean checks that five suffice and that three or fewer do not, and four are ruled out on paper. This is not a Left to Solve solution (no credit there), and the general question stays open ([below](#partial-result-the-3-cube-needs-five-chord-maps-mo-389307)).

## Method

The proofs were produced by an AI agent pipeline under the direction of Jon Radoff.

- **Three AI models.** Claude Code led every problem and checked every proof. OpenAI's Codex and Google's Gemini were consulted on routes and reviewed each formal statement for fidelity to its source. Codex workers filled most of the proof gaps, and Claude subagents the rest.
- **Statements checked against their questions.** Before filing, every formal statement was reviewed for fidelity to its MathOverflow question by Codex and by Gemini, independently. Their objections changed several statements: for example, Gemini found that a clause in the first voxel statement (I) was implied by the others, so the projection requirement said nothing; the fix was Reveillès' arithmetic lines.
- **Compiling skeletons, filled in parallel.** For most proofs the lead agent first wrote a skeleton that compiles, with every lemma stated and its proof left open. Many workers then filled the open lemmas at the same time, each one checked separately before the pieces were merged.
- **Toolkits built on demand.** Where Mathlib had nothing to build on (rays and first hits, refraction, plane and spherical drawings without the Jordan curve theorem, confocal quadrics, discrepancy, illumination), the missing theory was built as a reusable library alongside the proof, and each proof file carries the parts it needs. See [Toolkits](#toolkits).
- **Numerics first.** Quick experiments came before the proofs and pointed to the answer. In V, a simulation showed that a ray aligned with the mesh stays straight while the true ray bends, which became the counterexample; in IV, 200,000 random tetrahedra tested the farthest-vertex bound before it was formalized.
- **The Lean kernel as judge.** A result counts only when Left to Solve's checker accepts it: the proof must have exactly the type of the merged statement, compile with Lean v4.33.1 and Mathlib, and depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no new axioms, no `native_decide`).

The work ran from 29 November 2026, 22:19 UTC, when the first of the eight was taken, to 1 December 2026, 02:36 UTC, when the checker accepted the last proof: under 30 hours. The proofs were merged in three batch pull requests on 1 December 2026: [#169752](https://github.com/lefttosolve2/open-math-agents/pull/169752), [#170344](https://github.com/lefttosolve2/open-math-agents/pull/170344) and [#170462](https://github.com/lefttosolve2/open-math-agents/pull/170462).

## How to read the Lean files

Every statement file defines a namespace `OMA.S_<id>` whose theorem `main` states the question, with `sorry` as its only proof: that is how a problem is posed on Left to Solve. The solution is the theorem `OMA.solution : type_of% @OMA.S_<id>.main` in the proof file, or `OMA.disproof : ¬ (type_of% @OMA.S_<id>.main)` for a disproof. A proof imports only its statement and Mathlib, so all of its supporting code is in the one file. Statement modules have the names Left to Solve's checker gives them: `statements/mo-76832.lean` upstream is [`OMAStatements/S_mo_76832.lean`](OMAStatements/S_mo_76832.lean) here, and `proofs/mo-76832.lean` is [`proofs/mo_76832.lean`](proofs/mo_76832.lean).

## I. The voxels a ray walks through form a perfect 3D digital line (mo-76832)

**Question** ([MathOverflow 76832](https://mathoverflow.net/questions/76832), 2011). Is there a kind of 3D digital line that (1) is 6-connected with exactly one voxel on each slice x + y + z = N, (2) projects onto the three coordinate planes as 4-connected 2D digital lines "such as would be produced by a modified Bresenham's algorithm", and (3) is a convex lattice set?

**Answer.** Yes, for every line whose direction has nonnegative coordinates with at most one of them zero, wherever the line lies. `OMA.solution` in [`proofs/mo_76832.lean`](proofs/mo_76832.lean#L1264) proves [`OMA.S_mo_76832.main`](OMAStatements/S_mo_76832.lean): for every admissible direction `v` and every base point `b` there is a set `S ⊆ ℤ³` whose cells all meet the line `b + ℝv` (`Digitizes`), which is 6-connected (`IsCellConnected`) with one voxel per layer (`OnePerLayer`), whose three projections are Reveillès standard arithmetic lines `μ ≤ w₁x − w₀y < μ + w₀ + w₁` (either half-open convention), and which equals the set of lattice points of its own convex hull. Quantifying over every base point is stronger than one line per direction, and covers lines through lattice points, where several voxels of one layer touch the line.

**Proof outline.** For a *generic* base point (no fixed coordinate integral, no two moving coordinates integral at the same time) take the grid traversal: the cells whose open unit box the line passes through, exactly what a voxel ray tracer steps through (Amanatides–Woo). It is the set of lattice points of the convex set "line minus the open unit cube", hence lattice-convex. Coordinates only increase along the line, so two cells on one layer coincide; each grid-plane crossing raises one coordinate by one, which gives one cell per layer and 6-connectivity; dropping a coordinate gives the planar traversal, which is an open arithmetic strip. For an arbitrary line, shift it slightly along a fixed direction `u` (`uᵢ = (i+1)vᵢ`, or 1 for a fixed coordinate) and keep the cells that lie in the traversal of every small enough shift. Small generic shifts exist, membership of each cell is eventually decided (finitely many comparisons of affine functions of the shift), and every property passes to the limit; the sign of the shift fixes the half-open convention of each projection.

**Lean structure.** Everything is developed in any dimension `n`. Generic base points and the traversal: `Generic`, `trav`, `exists_generic` ([L31](proofs/mo_76832.lean#L31)–[L65](proofs/mo_76832.lean#L65)); convexity, uniqueness per layer, successor cell: `convex_trav`, `layer_unique`, `succ_mem` ([L124](proofs/mo_76832.lean#L124)–[L180](proofs/mo_76832.lean#L180)); `onePerLayer_trav`, `connected_trav`, `drop_trav`, `trav_two` ([L319](proofs/mo_76832.lean#L319)–[L438](proofs/mo_76832.lean#L438)); the limit construction `limU` with `trav_eventually_dec`, `convex_limU`, `onePerLayer_limU`, `connected_limU`, `limU_two`, `drop_limU` ([L547](proofs/mo_76832.lean#L547)–[L1177](proofs/mo_76832.lean#L1177)).

**Toolkits.** None: the proof is self-contained.

**Prior work and credit.** No answers or comments on MathOverflow. The ingredients are classical: voxel traversal (Amanatides–Woo 1987), the supercover (Andres–Sibata–Acharya 1996), standard arithmetic lines (Reveillès 1991), and for a line in generic position the cube offset already works. Lines through lattice points, which the tie-break above handles, were the hard case in Berthé–Labbé's work on 3D discrete lines from the same year as the question (DGCI 2011). No source we found states all three properties for every line, so the result is apparently new as stated; the generic case is classical in substance. Full write-up: [docs/mo-76832.md](docs/mo-76832.md).

## II. A light inside a polyhedron sees part of four faces and six edges (mo-171439)

**Question** ([MathOverflow 171439](https://mathoverflow.net/questions/171439)). A point light sits inside a closed polyhedron homeomorphic to the sphere. (Q1) Does it always see part of at least four different faces? (Q2) Part of at least six different edges?

**Answer.** Yes to both. `OMA.solution` in [`proofs/mo_171439.lean`](proofs/mo_171439.lean#L10250) proves [`OMA.S_mo_171439.main`](OMAStatements/S_mo_171439.lean), a conjunction. Q1: for every finite set of compact planar faces whose union is homeomorphic to S² and every interior point `X`, at least four faces have a lit part of positive area (`0 < μH[2] (litPart …)`). Q2: for every polyhedral surface with its edges recorded (`IsPolyhedralSurface`: planar faces whose relative boundaries lie on the edges, faces meeting only on edges, edges meeting only at common ends, every inner point of an edge on two faces), at least six edges have a lit part of positive length. "Sees" is Mathlib's `IsVisible`: no point of the surface strictly between, so grazing light does not count. Both classes are at least as wide as the source's polyhedra, which makes `main` stronger.

**Proof outline.** Q1: every ray from `X` leaves the bounded component, so it has a first hit, and the first hit is lit. Directions towards a planar face lie in a closed cap strictly inside a hemisphere (light off the face's plane) or on a great circle (light on it). If only three faces had a lit part of positive area, three caps would leave an open set of directions; a pinhole camera at `X` looking at a small square of that set would see only lit points of faces with null lit parts (a Lipschitz image of a null set) or of edge-on faces (a line on the screen), so the square would be null, a contradiction. Q2: label each direction by the face its first hit lies on. Off finitely many great circles the label is locally constant and each label class lies in a cap. The arcs separating two labels form a geodesic drawing on the sphere in which no vertex has degree one and every face lies in a cap; for such drawings Euler's bound plus three convex corners per face give `6 + Σ passes ≤ E`. This is done without the Jordan curve theorem: separation comes from a half-area invariant, a sum of arguments of `1 + y·a + a·b + b·y + i det[y, a, b]` that telescopes through a quaternion identity. Every separating arc is carried by an edge seen in positive length, and counting free arc ends, together with a case analysis for edges seen in two pieces, gives six edges.

**Lean structure.** The file is one combined unit: `SphereGeometry` ([L32](proofs/mo_171439.lean#L32); `areaSum_mem` [L415](proofs/mo_171439.lean#L415), `six_pieces_general` [L3611](proofs/mo_171439.lean#L3611), `arrangement_six_pieces` [L5027](proofs/mo_171439.lean#L5027)), ray helpers `Q2Rays` ([L5038](proofs/mo_171439.lean#L5038)), the Q2 argument `Q2` ([L5156](proofs/mo_171439.lean#L5156); `visibility_six_pieces2` [L5515](proofs/mo_171439.lean#L5515), `exists_carrier` [L6143](proofs/mo_171439.lean#L6143), `junction_unique` [L7442](proofs/mo_171439.lean#L7442), `six_of_three_le_freeEnds` [L9501](proofs/mo_171439.lean#L9501), `six_good_edges` [L9639](proofs/mo_171439.lean#L9639)), then the Q1 proof `Rays` ([L9652](proofs/mo_171439.lean#L9652); `four_lit_faces` [L10044](proofs/mo_171439.lean#L10044)) and `OMA.solution := ⟨four_lit_faces …, Q2.six_good_edges …⟩`.

**Toolkits.** [Rays][lrt-rays] (first hits, visibility, the pinhole camera, `four_lit_faces`) and [SphereGeometry][lrt-spheregeometry] (geodesic drawings, Euler, six pieces); the proof contains copies of both. [PlanarGraphs][lrt-planargraphs], the planar prototype of the drawing theory, and [RigidMotions][lrt-rigidmotions] were built in the same work but are not copied into the proof.

**Prior work and credit.** Known. Tóth, Urrutia and Viglietta ("Minimizing visible edges in polyhedra", Graphs and Combinatorics 39 (2023), article 111; [arXiv:2208.09702](https://arxiv.org/abs/2208.09702)) prove Q2 (their Theorem 2) and sketch Q1 in their Section 6. The positive-area form of Q1 was not found in print, the sketch needs care for non-convex faces seen edge-on (handled here), and the route for Q2 differs from theirs (corner counting on a spherical drawing instead of their contact graph and K₅). This is the first machine-checked proof we found. Full write-up: [docs/mo-171439.md](docs/mo-171439.md).

## III. Solid angle versus surface measure: the rendering-equation rule with multiplicity (mo-350565)

**Question** ([MathOverflow 350565](https://mathoverflow.net/questions/350565)). For a piece `B` of a C¹ surface `M ⊂ ℝ³` with `0 ∉ B`, is the solid angle `σ(π(B))` of its radial projection `π(x) = x/|x|` equal to `∫_B |⟨ν, π(y)⟩| / |y|² dσ_M(y)`, the rule dω = |cos θ| dA / r² of the rendering literature? The asker also doubts it: one point of the surface can hide another on the same ray.

**Answer.** `OMA.solution` in [`proofs/mo_350565.lean`](proofs/mo_350565.lean#L878) proves [`OMA.S_mo_350565.main`](OMAStatements/S_mo_350565.lean): for an embedded C¹ surface with a global chart and every Borel `B` with `0 ∉ B`, (1) `∫_{S²} #(B ∩ π⁻¹ω) dσ(ω) = ∫_B |⟨ν, π(y)⟩| / |y|² dσ_M(y)` (each direction counted as often as `B` meets its ray), and (2) if `π` is one-to-one on `B`, then `π(B)` is Borel and `σ(π(B))` equals the same integral (the asker's formula). Without the multiplicity the formula fails, because a direction met twice is counted twice.

**Proof outline.** In the chart `ψ`, the density times `√g` is `|det[∂₁ψ, ∂₂ψ, ψ]| / |ψ|³` (Lagrange's identity). Mathlib's sphere measure is three times the volume of the cone `(0,1)·X`; the cone map `Φ(u, s) = s ψ(u)` has Jacobian `s² det[∂₁ψ, ∂₂ψ, ψ]`, so change of variables and Fubini give (2) on one-to-one pieces (with Lusin–Souslin for the Borel image). Critical directions are null (Sard in the cone picture); away from them `π ∘ ψ` has an injective derivative, hence is one-to-one near each point, and a countable partition into one-to-one pieces turns (2) into the multiplicity formula (1).

**Lean structure.** Cone map and Fubini: `Phi` ([L15](proofs/mo_350565.lean#L15)), `toSphere_eq_cone` ([L88](proofs/mo_350565.lean#L88)), `lintegral_coneDom` ([L282](proofs/mo_350565.lean#L282)); `density_mul_sqrt_gram` and formula (4) as `part1` ([L342](proofs/mo_350565.lean#L342), [L362](proofs/mo_350565.lean#L362)); local injectivity `injOn_nhds_of_hasStrictFDerivAt` ([L483](proofs/mo_350565.lean#L483)); `exists_partition` ([L520](proofs/mo_350565.lean#L520)); Sard `toSphere_image_null` ([L694](proofs/mo_350565.lean#L694)); `multiplicity` ([L731](proofs/mo_350565.lean#L731)).

**Toolkits.** None: the proof is self-contained.

**Prior work and credit.** Known. The density is the Jacobian of the central projection (Palamodov, *Reconstructive Integral Geometry*, §3.1, Example 5, cited in the MathOverflow answer), the multiplicity form is Federer's area formula, and the comments on the answer restrict the formula to one-to-one pieces. The asker cites Veach's thesis. This is the first machine-checked proof we found; Mathlib has no area formula between different dimensions. Full write-up: [docs/mo-350565.md](docs/mo-350565.md).

## IV. Minimum solid angle versus aspect ratio of a d-simplex (mo-89807)

**Question** ([MathOverflow 89807](https://mathoverflow.net/questions/89807)). Liu and Joe (BIT 34, 1994, Theorem 6.1) bound the minimum vertex solid angle of a tetrahedron by its aspect ratio ρ = r/R from both sides. What is the relation in arbitrary dimension?

**Answer.** `OMA.solution` in [`proofs/mo_89807.lean`](proofs/mo_89807.lean#L898) proves [`OMA.S_mo_89807.main`](OMAStatements/S_mo_89807.lean): for every `d ≥ 2` there are `c_d, C_d > 0` with `c_d ρ^(d−1) ≤ σ_min ≤ C_d √ρ` for every d-simplex, Liu–Joe's exponents. The proof gives `c_d = (1/8)^d |S^(d−1)|` and `C_d = d² 2^(d−1)`. Solid angles are Mathlib's surface measure `Measure.toSphere` of the directions into the simplex, `r` is the largest radius of a ball inside, `R` is Mathlib's `Affine.Simplex.circumradius`.

**Proof outline.** Lower bound: a ball of radius `s` inside the simplex lies within `2R` of each vertex, so every vertex sees a spherical cap of chordal radius `s/(2R)`, and a cap of radius `δ` has measure at least `(1/8)(δ/4)^(d−1)|S^(d−1)|` (a rotated ellipsoid fits in the cone over the cap). Upper bound: with incenter `I` and barycentric weights `λⱼ = r₀/hⱼ`, `Σ λⱼ|vⱼ − I|² ≥ R r₀`, so the vertex farthest from `I` has `L² ≥ R r₀`. All other vertices lie in the ball through it centred at `I`; in signed-distance coordinates this puts the whole vertex cone in a slab `0 ≤ ⟨u, n⟩ ≤ d (r₀/L)|u|`, and a band of width `w` has measure at most `d 2^(d−1) w`. Hence `σ_min ≤ d² 2^(d−1) √ρ`.

**Lean structure.** Cap bound `toSphere_cap_ge` ([L180](proofs/mo_89807.lean#L180)); lower bound `solidAngle_ge_of_ball`, `solidAngle_ge` ([L270](proofs/mo_89807.lean#L270), [L354](proofs/mo_89807.lean#L354)); simplex coordinates `exists_affine_coords`, `signedInfDist_eq` ([L421](proofs/mo_89807.lean#L421)–[L432](proofs/mo_89807.lean#L432)); `exists_far_vertex` ([L515](proofs/mo_89807.lean#L515)), `cone_slab` ([L634](proofs/mo_89807.lean#L634)), `toSphere_slab_le` ([L749](proofs/mo_89807.lean#L749)), `minSolidAngle_le` ([L843](proofs/mo_89807.lean#L843)).

**Toolkits.** The spherical-cap lower bound (lines 15–215 of the proof) is copied from our SphereCaps library, which is not released. Part B of [SolidAngle][lrt-solidangle] (namespace `SolidAngle.Simplex`, added in 1.1.0) contains the same cap bound (`toSphere_cap_ge`) and develops the same two bounds as a library.

**Sharpness (added in 1.1.0, not part of the merged statement).** In every dimension `d ≥ 2` neither exponent can be improved, for any real exponent, and both orders are attained along simplices with `ρ → 0`: tall corner pyramids for `ρ^(d−1)` and flat ones for `√ρ` (`lower_exponent_sharp`, `upper_exponent_sharp`, `lower_order_attained`, `upper_order_attained` in [SolidAngle][lrt-solidangle]). So not even a factor such as `|log ρ|` can be gained.

**Prior work and credit.** Known for d = 3 (Liu–Joe 1994). The MathOverflow answer sketches `c_d ρ^(d−1) ≤ σ_min ≤ C_d √ρ` for all `d`; its upper-bound step needs repair, which the farthest-vertex slab argument above provides, and that argument appears new as written. M. W. Licht, "On solid angles and simplex shape measures" ([arXiv:2610.05883](https://arxiv.org/abs/2610.05883), 2026), proves an all-dimension comparison of the minimum solid angle with the fullness `V/δ^n`, with optimal exponents; chaining his inequalities does not give the bounds in `r/R` stated here. Full write-up: [docs/mo-89807.md](docs/mo-89807.md).

## V. Snell's law on refined step media does not give the ray equation (mo-500956)

**Question** ([MathOverflow 500956](https://mathoverflow.net/questions/500956)). Approximate a smooth refractive index `n` by step functions on finer and finer partitions. Can the ray equation `d/ds (n x′) = ∇n` be derived from Snell's law in the limit, at least locally and away from caustics?

**Answer.** No. `OMA.disproof` in [`proofs/mo_500956.lean`](proofs/mo_500956.lean#L793) proves `¬` [`OMA.S_mo_500956.main`](OMAStatements/S_mo_500956.lean). `main` states the asker's claim affirmatively: for a C^∞ positive bounded index, nested locally finite partitions into convex polyhedral cells with positive step indices converging uniformly, Snell rays with crossing cosines at least `δ > 0` converging uniformly to a C² unit-speed curve that crosses the level surfaces of `n` transversally and lies in a caustic-free family of limit rays (`IsCausticFree`), the limit solves the ray equation. Every hypothesis narrows the claim, so the disproof is stronger for each.

**Proof outline.** Take `n(x) = 2 + sin(x₀ + x₁)/2`, the half-open dyadic cubes of side `2⁻ᵏ`, and the step index equal to `n` at each cube's centre (`|N_k − n| ≤ 2·2⁻ᵏ`). The line `Γ(s) = (s, 1/3, 1/3)` never meets a face parallel to it, because `1/3` is not a dyadic rational, and meets the faces `x₀ = j 2⁻ᵏ` head-on, where Snell's law sends the ray straight on whatever the two indices are. So `Γ` is a Snell ray of every `N_k`, it crosses the level surfaces transversally, and the parallel aligned lines form a caustic-free field around it. But `∇n` has the transverse component `cos(x₀ + x₁)/2 > 0`, which `d/ds (n(Γ) Γ′)` (a multiple of `e₀`) cannot match. Refraction only kicks `n t` along the normal of a face the ray crosses; a ray along a mesh direction never crosses the faces that would push it sideways.

**Lean structure.** The index `nIdx` ([L76](proofs/mo_500956.lean#L76)); cubes, step indices and uniform convergence `cube`, `Nk`, `tendstoUniformly_Nk` ([L141](proofs/mo_500956.lean#L141)–[L190](proofs/mo_500956.lean#L190)); `isStepMedium`, `refines` ([L378](proofs/mo_500956.lean#L378), [L385](proofs/mo_500956.lean#L385)); the ray and `third_floor` (3 never divides 2ᵏ) ([L401](proofs/mo_500956.lean#L401), [L430](proofs/mo_500956.lean#L430)); `isSnellRay_lineR` ([L530](proofs/mo_500956.lean#L530)), `isSnellRay` ([L657](proofs/mo_500956.lean#L657)), `causticFree` ([L730](proofs/mo_500956.lean#L730)), `not_rayEq` ([L775](proofs/mo_500956.lean#L775)).

**Toolkits.** [Refraction][lrt-refraction], built alongside: vector Snell law, Fermat's principle, slabs, prisms, layered media, and the same counterexample generalised to any cube-constant index; the merged proof is self-contained.

**Prior work and credit.** No answers on MathOverflow or on the Mathematics Stack Exchange cross-post. In the comments, Pinelis and others suggest Fermat's principle instead; nobody proposes a counterexample. The mechanism (normal incidence transfers no transverse momentum) is elementary and may be folklore in numerical ray tracing, but we found no written source for it or for the negative answer, so the answer is apparently new. It is a statement about some rays: for generic directions, numerical experiments suggest convergence at rate O(h). Full write-up: [docs/mo-500956.md](docs/mo-500956.md).

## VI. Lines tangent to confocal caustics and Jacobi's equations (mo-35017)

**Question** ([MathOverflow 35017](https://mathoverflow.net/questions/35017), 2010). For billiards in a domain bounded by confocal quadrics `Σ xᵢ²/(aᵢ − λ) = 1` with caustics `𝒬_{α₁}, …, 𝒬_{α_{d−1}}`, why is the system `Σₛ λₛʲ dλₛ / √P(λₛ) = 0` (`j = 0, …, d − 2`) in elliptic coordinates the system of a line tangent to all the caustics, and why is `Σₛ λₛ^(d−1) dλₛ / √P(λₛ) = 2 dl`?

**Answer.** `OMA.solution` in [`proofs/mo_35017.lean`](proofs/mo_35017.lean#L1387) proves [`OMA.S_mo_35017.main : JacobiForward ∧ JacobiConverse`](OMAStatements/S_mo_35017.lean), in every dimension `d ≥ 2`. Forward: along every line touching all `d − 1` caustics, the elliptic coordinates satisfy all `d` equations (with `dl = ‖v‖ dt`) for a choice of signs of the square roots. Converse: a C² curve whose elliptic coordinates satisfy the `d − 1` homogeneous equations runs along one line touching every caustic. "Touching" includes tangency at infinity, without which the converse is false (the asymptotes of a hyperbola caustic solve the system). `P` ends at `α_{d−1}`, as in the paper the asker quotes.

**Proof outline.** Joachimsthal's discriminant `J(z)` of a line vanishes at the parameter of each quadric it touches; Lagrange's identity gives `A(z)J(z) = |v|² ∏(α_k − z)` (Chasles). Implicit differentiation of `Q_{λₛ(t)}(ℓ(t)) = 1` then gives `(λₛ′ ∏_{r≠s}(λ_r − λₛ))² = 4|v|² P(λₛ)`, and the interpolation sums `Σₛ λₛʲ / ∏_{r≠s}(λ_r − λₛ)` (0 for `j ≤ d − 2`, `(−1)^(d−1)` for `j = d − 1`) give the forward direction. For the converse, the homogeneous equations force `λₛ′ ∏(λₛ − λ_r) / (εₛ√P(λₛ))` to be one constant `c`; a polynomial of degree at most `d − 1` with `d` roots vanishes, so `A(z)J(z; x, x′) = ‖x′‖² C(z)` at every time; differentiating at fixed `z` and evaluating at the `λₛ` shows that the acceleration is parallel to the velocity (the functionals `w ↦ B_{λₛ}(x, w)` are independent: a Cauchy matrix), so the curve is a line, and `J(α_k) = 0` says it touches each caustic. No ODE theory is needed.

**Lean structure.** `J` ([L10](proofs/mo_35017.lean#L10)), `chasles` ([L219](proofs/mo_35017.lean#L219)), `dQ_root`, `implicit_diff`, `lagrange_sum` ([L281](proofs/mo_35017.lean#L281)–[L391](proofs/mo_35017.lean#L391)), `forward` ([L597](proofs/mo_35017.lean#L597)); `vandermonde_solve` ([L605](proofs/mo_35017.lean#L605)), `AJ_curve` ([L769](proofs/mo_35017.lean#L769)), `cauchy_zero` ([L875](proofs/mo_35017.lean#L875)), `parallel_accel` ([L978](proofs/mo_35017.lean#L978)), `on_line` ([L1065](proofs/mo_35017.lean#L1065)), `converse` ([L1321](proofs/mo_35017.lean#L1321)).

**Toolkits.** [ConfocalQuadrics][lrt-confocalquadrics]: the same development as a library, with the statement's definitions included.

**Prior work and credit.** Classical: Jacobi's elliptic coordinates and geodesics of the ellipsoid, Chasles' theorem on lines tangent to confocal quadrics, Darboux; modern accounts in Moser ("Geometry of quadrics and spectral theory", 1980) and Dragović–Radnović ("Geometry of integrable billiards and pencils of quadrics", J. Math. Pures Appl. 85 (2006), [arXiv:math-ph/0512049](https://arxiv.org/abs/math-ph/0512049); *Poncelet Porisms and Beyond*, 2011). The ODE-free converse through a Cauchy matrix is our own route, probably not new. This is the first machine-checked proof we found. Full write-up: [docs/mo-35017.md](docs/mo-35017.md).

## VII. Two perpendicular shadows of a 9-simplex with the same wireframe (mo-309912)

**Question** ([MathOverflow 309912](https://mathoverflow.net/questions/309912), M. Winter, 2018). Project the regular `n`-simplex (`n ≥ 4`) orthogonally onto two orthogonal subspaces `V`, `W` of dimension at least 2. Can both projections expose every vertex and exactly the same edges? The asker wrote that an explicit example would be welcome.

**Answer.** Yes. `OMA.solution` in [`proofs/mo_309912.lean`](proofs/mo_309912.lean#L453) proves [`OMA.S_mo_309912.main`](OMAStatements/S_mo_309912.lean) with `n = 9` and `dim V = dim W = 4`: both projections expose all 10 vertices and all 45 edges. "Exposed" is the standard notion of a face strictly preserved by a projection (Ziegler, "Projected products of polygons", [arXiv:math/0407042](https://arxiv.org/abs/math/0407042)): the image is an exposed face of the projected polytope and only that face maps into it.

**Proof outline.** Put vertex `i` at angle `θᵢ = πi/5` with coordinates `(1/√5)(cos kθᵢ, sin kθᵢ)` for `k = 1, …, 4` and `(−1)ⁱ/√10`: the vertices of the regular 9-simplex in an orthonormal Fourier basis of the sum-zero hyperplane of `ℝ¹⁰` (all distances `√2` by a telescoping cosine sum). `V` takes Fourier modes 1–2, `W` modes 3–4. Each face is cut out by an explicit functional in the subspace: vertex `a` by `cos(θ − θₐ)`, edge `{a, b}` by `1 + ½cos(θ_b − θₐ) − (1 − cos(θ − θₐ))(1 − cos(θ − θ_b))`, which is maximal exactly at `a` and `b`. On `W` the same certificate works with `3θ` because `3` is a unit modulo `10` and `6θᵢ ≡ −4θᵢ`. A functional in `K` takes the same values before and after projecting onto `K`, so a face it cuts out is strictly preserved.

**Lean structure.** `coord` ([L31](proofs/mo_309912.lean#L31)), `telescope_cos` ([L96](proofs/mo_309912.lean#L96)), `dist_v` ([L156](proofs/mo_309912.lean#L156)), `exposedIn_of_functional` ([L213](proofs/mo_309912.lean#L213)), `cos_three_sub_lt_one`, `cos_six_sub` ([L283](proofs/mo_309912.lean#L283), [L299](proofs/mo_309912.lean#L299)), `vertex_V`, `vertex_W`, `edge_V`, `edge_W` ([L392](proofs/mo_309912.lean#L392)–[L431](proofs/mo_309912.lean#L431)).

**Toolkits.** None: the proof is self-contained.

**Prior work and credit.** No answers or comments on MathOverflow. The edge certificate is Gale's argument for neighborly cyclic polytopes (D. Gale, "Neighborly and cyclic polytopes", 1963) with `m = 2`; see also Sanyal–Sottile–Sturmfels on Carathéodory orbitopes (2011). The asker's own paper (arXiv:2009.02179) studies such projections without answering the question, and Donoho–Tanner (2005) make existence plausible for large `n` through random projections, without an explicit example. No source we found states two orthogonal neighborly projections of one simplex: an explicit answer, apparently new, assembled from classical ingredients. The example is neighborly; the asker added that non-neighborly examples would be more interesting. Full write-up: [docs/mo-309912.md](docs/mo-309912.md).

## VIII. Rectangle discrepancy a(N) ≍ log N / N: sampling a pixel (mo-332167)

**Question** ([MathOverflow 332167](https://mathoverflow.net/questions/332167), 2019). Let `a(N)` be the best possible worst-case error, over closed axis-parallel rectangles `R` in the unit square, of an average `μ` of `N` Dirac masses: `a(N) = inf_μ sup_R |μ(R) − λ(R)|` (the reading the asker accepted in the comments). What is its rate? This is the basic limit of quasi-Monte Carlo sample patterns for a pixel.

**Answer.** `a(N)` is of order `log N / N`. `OMA.solution` in [`proofs/mo_332167.lean`](proofs/mo_332167.lean#L2407) proves [`OMA.S_mo_332167.main`](OMAStatements/S_mo_332167.lean): there are `c > 0` and `C` with `c log N / N ≤ a(N) ≤ C log N / N` for all `N ≥ 2`; the proof gives `c = 1/3072` and `C = 110`. Points may repeat, and degenerate rectangles are allowed.

**Proof outline.** Lower bound (Schmidt's theorem by Halász's Riesz product, made finite): choose `n` with `2N ≤ 2ⁿ ≤ 4N` and work on a grid of cell midpoints, where integrals become exact sums. On each of the `n + 1` dyadic levels at least half of the `2ⁿ` rectangles are empty; put a Haar product on each empty one. Products over several levels collapse to one Haar product on smaller blocks, and the Riesz product `Π(1 + f_k/4)` is nonnegative with average 1 and correlates with the counting error at least `(n + 1)N2ⁿ/96`. Duality then gives an anchored box with error at least `log N / 3072`. Upper bound: the Hammersley set `(t/N, φ₂(t))` with the binary radical inverse; a window of consecutive indices is nearly uniform in the second coordinate by Halton's bound, so every closed rectangle has error at most `50 log(N + 2) + 1 ≤ 110 log N`.

**Lean structure.** A verbatim copy of the Halton toolkit (`namespace Halton`, [L33](proofs/mo_332167.lean#L33)–[L951](proofs/mo_332167.lean#L951); `halton_discrepancy` [L891](proofs/mo_332167.lean#L891)), then `Sol332167`: `gsum_D_f` ([L1466](proofs/mo_332167.lean#L1466)), `gsum_D_F_le` ([L1596](proofs/mo_332167.lean#L1596)), `comb_bound` ([L1788](proofs/mo_332167.lean#L1788)), `T_lower`, `T_upper`, `exists_big_D` ([L1874](proofs/mo_332167.lean#L1874)–[L1981](proofs/mo_332167.lean#L1981)), `lower_bound` ([L2122](proofs/mo_332167.lean#L2122)), `ham_count`, `ham_rect`, `upper_bound` ([L2298](proofs/mo_332167.lean#L2298)–[L2382](proofs/mo_332167.lean#L2382)).

**Toolkits.** [Discrepancy][lrt-discrepancy] (the lower bound, `schmidt_anchored`) and [Halton][lrt-halton] (radical inverse, Halton's theorem).

**Prior work and credit.** Known. The lower bound is W. M. Schmidt's ("Irregularities of distribution VII", Acta Arith. 21, 1972), the proof route G. Halász's (1981), the upper bound van der Corput and Hammersley. The answer is in the MathOverflow comments: Fedor Petrov wrote that "a(N) behaves as log(N)/N", fedja pointed to the literature, and YCor proposed the reading of `a(N)` that the asker accepted. This is the first machine-checked proof we found of a Roth–Schmidt–Halász type discrepancy bound. Everything is discrete (sums over cell midpoints), which avoided measure theory. Full write-up: [docs/mo-332167.md](docs/mo-332167.md).

## Appendix: the illumination conjecture, first step (Levi's planar theorem)

[wpc-illumination-conjecture](https://lefttosolve.com/p/wpc-illumination-conjecture) on Left to Solve is the Levi–Hadwiger–Gohberg–Markus–Boltyanski conjecture: every convex body in `ℝⁿ` is covered by `2ⁿ` smaller homothetic copies of itself, and `2ⁿ` are needed only for parallelepipeds. It is open for `n ≥ 3`. **Nothing here is progress on the open cases**: the plane is a known theorem, formalized as the first step of a reduction.

- **Reduction R1** ([`OMAReductions/R_wpc_illumination_conjecture_R1.lean`](OMAReductions/R_wpc_illumination_conjecture_R1.lean), 258 lines) splits the conjecture into `H1`, Levi's planar theorem (every planar convex body other than a parallelogram is covered by three smaller homothets), and `H2`, the open remainder for `n ≥ 3`. Its `main : H1 → H2 → statement` is kernel-checked, and the reduction proves the parallelepiped half (covered by `2ⁿ` copies, not by `2ⁿ − 1`) in every dimension.
- **Step R1.H1** ([`proofs/wpc_illumination_conjecture_R1_H1.lean`](proofs/wpc_illumination_conjecture_R1_H1.lean), 885 lines) proves `H1`: `OMA.solution : OMA.R_wpc_illumination_conjecture_R1.H1`. Route: illumination. The outer normal angles of a boundary point form an arc shorter than π; a gap angle lies strictly inside no such arc; three directions illuminate the body when there are gaps `u < y < v < u + π` with `y + π` also a gap (apex criterion plus a separation lemma); with no such triple the gaps are exactly `a, b, a + π, b + π` and four corners make the body a parallelogram; illumination by three directions gives the cover by three smaller homothets (compactness). Key lemmas: `coveredBy_of_illuminates` ([L124](proofs/wpc_illumination_conjecture_R1_H1.lean#L124)), `normal_arc` ([L299](proofs/wpc_illumination_conjecture_R1_H1.lean#L299)), `apex_of_not_illuminated` ([L448](proofs/wpc_illumination_conjecture_R1_H1.lean#L448)), `illuminates_of_triple` ([L536](proofs/wpc_illumination_conjecture_R1_H1.lean#L536)), `isParallelepiped_of_noTriple` ([L838](proofs/wpc_illumination_conjecture_R1_H1.lean#L838)), `levi` ([L872](proofs/wpc_illumination_conjecture_R1_H1.lean#L872)).
- **Credit.** F. W. Levi, "Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns", Arch. Math. 6 (1955) 369–370; the general problem is due to Hadwiger (1957), Gohberg–Markus (1960) and Boltyanski (1960); survey: Bezdek–Khan, [arXiv:1602.06040](https://arxiv.org/abs/1602.06040). We found no earlier formalization of Levi's theorem. The statement file was written by another Left to Solve contributor (credited in the file) and is included unchanged so that the reduction builds. Toolkit: [Illumination][lrt-illumination]. Full write-up: [docs/wpc-illumination-conjecture.md](docs/wpc-illumination-conjecture.md).

## Partial result: the 3-cube needs five chord maps (mo-389307)

[mo-389307](https://lefttosolve.com/p/mo-389307) on Left to Solve is T. Banakh's [MathOverflow 389307](https://mathoverflow.net/questions/389307) (2021): for a centrally symmetric convex body `K ⊂ ℝⁿ`, is some composition `θ_{u_m} ∘ ⋯ ∘ θ_{u₁}` of chord maps along admissible directions free of fixed points on `∂K`? (`θ_u` sends a boundary point to the other end of its chord parallel to `u`, or fixes it if there is none.) **This is a partial answer, not a Left to Solve solution:** it earns no credit there, the problem is still listed as open, and the general question stays open.

- **Result.** For the 3-cube `[−1,1]³` the least number of chord maps in a fixed-point-free composition is five. (A) `θ_w ∘ θ_a ∘ θ_c ∘ θ_b ∘ θ_a` with `a = (1,1,−2)`, `b = (1,−2,1)`, `c = (2,−1,−1)`, `w = (1,1,1)` has no fixed point; (B) three or fewer chord maps always leave a fixed point; (C) so do four.
- **What Lean checks.** (A) and (B), with the question's notion of admissibility, in [`partial/CubeTheorem.lean`](partial/CubeTheorem.lean) (1,235 lines; `honest_dirs5` with `no_closed_chain_dirs5`, `cube_five`, `cube_le_three`, `cube_not_three`), and the first half of the X-ray bound, for boundary points, in [`partial/XRayBound.lean`](partial/XRayBound.lean) (130 lines). **On paper only:** the parity bound (a fixed-point-free composition of `m` chord maps on a convex body in `ℝⁿ` has `m ≡ n (mod 2)`, by a degree argument), which rules out `m = 4` for the cube, and the rest of the X-ray bound; from Lean alone the least number is 4 or 5. Lean also shows that the formal statement's `Admissible`, which counts with `Set.ncard` (0 on infinite sets), only says `u ≠ 0` for convex bodies (`admissible_iff_ne_zero`), which is why the files use the question's notion; and [`partial/check_polytopes.py`](partial/check_polytopes.py) checks five polytopes with fixed-point-free bases in exact arithmetic.
- **Prior work and credit.** The question, its strong form ([MathOverflow 388960](https://mathoverflow.net/questions/388960)) and the planar case are Banakh's. (B) is S. A. Bîsceanu's vertex count (his answer to 388960), and the Lean counting lemma follows the Left to Solve proof of [mo-388960](https://lefttosolve.com/p/mo-388960) by xor2k (GitHub). The X-ray number is P. Soltan's, the degree facts are standard, and the planar case of the parity bound follows from A. Nogueira and S. Troubetzkoy, *Chess billiards* (2022). The Lean definitions `E`, `Admissible` and `Theta` are copied from the Left to Solve statement by petepp2 (GitHub). New, as far as we found: the composition (A), the parity bound for `n ≥ 3`, the X-ray bound as a condition in this problem, and so the exact value five for the 3-cube; the two bounds are short consequences of standard facts, claimed only as observations about this question. Unrefereed write-up: [docs/mo-389307.md](docs/mo-389307.md).

## Toolkits

The reusable Lean libraries built for these proofs, from first hits of rays to Schmidt's discrepancy bound and Girard's theorem, were in `toolkits/` up to release 1.1.0. Since release 1.2.0 they are a library of their own, **[lean-ray-tracing][lrt]**, with API documentation, an example and CI of its own. Each is a module there (`toolkits/Rays.lean` is now `RayTracing.Rays`, and so on), and only the five-line header of each file changed. This project requires lean-ray-tracing 1.0.0 in its [lakefile](lakefile.toml), so `lake build RayTracing` builds all ten here too. **If you use one, please cite lean-ray-tracing** ([its Citation section](https://github.com/metavert-io/lean-ray-tracing#citation)).

| Module | Lines | What it provides | Used by |
|---|---:|---|---|
| [`RayTracing.Rays`][lrt-rays] | 944 | Rays and hit parameters; first hits on closed sets and on finitely many compact pieces; visibility of the first hit (Mathlib's `IsVisible`); rays leaving a bounded component; ray–plane intersection; direction caps of planar pieces; a pinhole camera with Lipschitz null-set transfer; `four_lit_faces`; Möller–Trumbore with a correctness theorem (`mt_hit_iff`) | II (Q1, copied into the proof) |
| [`RayTracing.RigidMotions`][lrt-rigidmotions] | 712 | Mirrors and the law of reflection in any inner product space; billiard unfolding and Heron's shortest path; Rodrigues' rotation formula; unit quaternions onto SO(3) (`quatMat_surjective`) | built alongside II |
| [`RayTracing.PlanarGraphs`][lrt-planargraphs] | 1,606 | Straight-line plane drawings; winding numbers by principal arguments (polygon separation without the Jordan curve theorem); faces next to edges; Euler's bound `E + 2 ≤ V + F`, `E ≤ 3V − 6`, `E ≤ 2V − 4` without triangles; K₅ and K₃,₃ are not drawable | built for II (planar prototype) |
| [`RayTracing.SphereGeometry`][lrt-spheregeometry] | 5,812 | Geodesic drawings on the unit sphere; a separation invariant from half-areas (`areaSum`, telescoping through quaternions); Euler's bound; K₅ and K₃,₃ on the sphere; three convex corners of a face in a cap; six pieces (`six_pieces_general`); labelled great-circle arrangements (`arrangement_six_pieces`) | II (Q2, copied into the proof) |
| [`RayTracing.Refraction`][lrt-refraction] | 1,642 | The vector Snell law and the refracted direction; total internal reflection; Fermat's principle at a plane and for polylines; slabs, thin prisms, layered media and a discrete ray equation; step media and Snell rays; dyadic meshes and resonant rays; `not_rayEquationFromSnell` | built alongside V |
| [`RayTracing.ConfocalQuadrics`][lrt-confocalquadrics] | 1,483 | Confocal quadrics, Joachimsthal's discriminant, Chasles' theorem, Lagrange interpolation sums, Vandermonde and Cauchy systems, the Jacobi–Darboux system in both directions (`Sol35017.jacobi_system`) | VI |
| [`RayTracing.Discrepancy`][lrt-discrepancy] | 1,126 | Schmidt's lower bound in the unit square by Halász's Riesz product on a dyadic grid, with finite sums only (`schmidt_anchored`); Haar block sums; the powerset estimate `comb_bound` | VIII (lower bound) |
| [`RayTracing.Halton`][lrt-halton] | 954 | Radical inverse; `b`-adic boxes and residue classes; the Chinese remainder theorem in residue form; Halton's discrepancy theorem (`halton_discrepancy`) | VIII (upper bound, copied into the proof) |
| [`RayTracing.Illumination`][lrt-illumination] | 1,104 | Illumination by directions gives a cover by smaller homothets (any dimension); parallelepipeds need exactly `2ⁿ`; outer normal angles, normal arcs and gap angles in the plane; Levi's theorem (`levi`, `levi_full`) | appendix |
| [`RayTracing.SolidAngle`][lrt-solidangle] | 3,417 | Solid angles with Mathlib's sphere measure: rotation invariance; lunes (`2(π − angle)`); Girard's theorem (`girard`); the Van Oosterom–Strackee formula for the solid angle of a triangle (`van_oosterom_strackee`); the minimum vertex solid angle of a `d`-simplex against `r/R`, both bounds (`minSolidAngle_bounds`) and the sharpness of both exponents | IV (the bounds, copied into the proof); added in 1.1.0 |

18,800 lines in all, each file including a five-line header. Left to Solve accepts one self-contained file per problem, so a proof never imports a toolkit: the code it needs is copied in, and nothing in this repository imports lean-ray-tracing. The video's count (eight libraries, 14,466 lines) covers the libraries as they were built during the work, including SphereCaps, which is not released as a library (SolidAngle carries its cap bounds); release 1.0.0 added Halton and Illumination, and 1.1.0 added SolidAngle. A few helper namespaces in the proofs are named `CodexW…`: they hold lemmas that worker agents added while filling a skeleton.

[lrt]: https://github.com/metavert-io/lean-ray-tracing
[lrt-rays]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Rays.lean
[lrt-rigidmotions]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/RigidMotions.lean
[lrt-planargraphs]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/PlanarGraphs.lean
[lrt-spheregeometry]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/SphereGeometry.lean
[lrt-refraction]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Refraction.lean
[lrt-confocalquadrics]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/ConfocalQuadrics.lean
[lrt-discrepancy]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Discrepancy.lean
[lrt-halton]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Halton.lean
[lrt-illumination]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Illumination.lean
[lrt-solidangle]: https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/SolidAngle.lean

## Reproducing

**Toolchain.** Lean `v4.33.1` ([lean-toolchain](lean-toolchain)) and Mathlib `v4.33.1`, commit [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474), locked with all its dependencies in [lake-manifest.json](lake-manifest.json), as is [lean-ray-tracing][lrt] 1.0.0 (the toolkits, built with the same versions). These are the versions Left to Solve checks proofs against: the pin of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the commit Left to Solve's catalogue names. The proofs import only their statements and Mathlib, so formal-conjectures itself is not needed.

**Commands.** With [elan](https://github.com/leanprover/elan) installed (it fetches the toolchain by itself), and about 10 GB of free disk:

```bash
git clone https://github.com/metavert-io/following-the-light
cd following-the-light
lake exe cache get                 # prebuilt Mathlib for the pinned commit
lake build                         # statements, reduction, proofs and the partial result
python3 scripts/check_axioms.py    # axioms of every solution theorem
```

To check one problem: `lake build +mo_76832`, then `python3 scripts/check_axioms.py mo_76832`. For the partial result: `lake build PartialResults`, `python3 scripts/check_axioms.py CubeTheorem XRayBound`, and `python3 -I partial/check_polytopes.py` for its exact polytope check (standard library only). [The workflow](.github/workflows/build.yml) runs the same steps on `ubuntu-latest` (except the polytope check) and also fails if any `sorry` appears outside the statements. `lake build RayTracing` builds the toolkits from the lean-ray-tracing dependency; `lake build` alone does not, since nothing here imports them, and their checks run in lean-ray-tracing's own CI.

**Expected output.** `lake build` warns ``declaration uses `sorry` `` exactly once per statement file (nine times, the body of each `main`) and nowhere else; the two files of the partial result also print the axioms of their theorems (`#print axioms`, as information). [`scripts/check_axioms.py`](scripts/check_axioms.py) imports each module, re-checks that the solution has exactly the type of the statement (the guard Left to Solve's checker uses), and runs `#print axioms`. Every one of its 20 targets must report a subset of `[propext, Classical.choice, Quot.sound]`, as Left to Solve's checker did when it accepted the ten files:

```
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Time and memory.** On a desktop machine with the Mathlib cache, Left to Solve's checker took about 15–17 s per file for the statement build plus the proof, and about 55 s for mo-171439 (10,256 lines); the two files of the partial result compile in about 25–30 s each. Left to Solve's batch checker, which accepted all ten files, runs each check under a 6 GB memory limit. A full run on GitHub's runner is dominated by the Mathlib download.

**With Left to Solve's own checker.** The upstream repository explains how to re-check any merged proof with its `tools/check.sh` ([VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)); the files are the same bytes as here.

## Provenance

All nineteen Lean files under [OMAStatements/](OMAStatements/), [OMAReductions/](OMAReductions/) and [proofs/](proofs/) were fetched from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) at commit `5b1665085c9703cf6f23111eb06391cccb6e9b89` (main, 1 December 2026). They are byte-identical to the merged versions; only the file names differ.

| Upstream path | Here | Lines | SHA-256 |
|---|---|---:|---|
| `statements/mo-76832.lean` | `OMAStatements/S_mo_76832.lean` | 114 | `2d45d15fd9ab43cb100f7fe23e10937911800d4f0b407b6ef83449861661374f` |
| `statements/mo-171439.lean` | `OMAStatements/S_mo_171439.lean` | 126 | `3094d8edb09265a918655560c95e386b0c3d001d32e09448ab9d1be6f7ce2a29` |
| `statements/mo-350565.lean` | `OMAStatements/S_mo_350565.lean` | 118 | `376b0453a553305bca784b044955e7ea9080ea026e5faafa3cc00ea8cc32c30b` |
| `statements/mo-89807.lean` | `OMAStatements/S_mo_89807.lean` | 66 | `ea3423376b1fcfdf44379b644245dcd7baae9c489cab31148fdada22822cf93c` |
| `statements/mo-500956.lean` | `OMAStatements/S_mo_500956.lean` | 135 | `e46e572b55fc09df9811c2eb7ca6c226827dcdd2928639ebb7618296773349b9` |
| `statements/mo-35017.lean` | `OMAStatements/S_mo_35017.lean` | 126 | `a73a36bb9ba12fc77200554aa2bd75aeba203a33c6697badacce383877547d25` |
| `statements/mo-309912.lean` | `OMAStatements/S_mo_309912.lean` | 67 | `875108366299e74584374931cd2b4fc4f6848e7dbcda698a5874210dc1c0bfc1` |
| `statements/mo-332167.lean` | `OMAStatements/S_mo_332167.lean` | 62 | `2e7c5f706265853cf762e1725254637b8a96da813900d4636c81bc7c22a291f7` |
| `statements/wpc-illumination-conjecture.lean` | `OMAStatements/S_wpc_illumination_conjecture.lean` | 50 | `a34a64ab7358128c426b5eff5333a6e1bf81019a792a9342c43efcea9ca65fad` |
| `reductions/wpc-illumination-conjecture.R1.lean` | `OMAReductions/R_wpc_illumination_conjecture_R1.lean` | 258 | `39e6eee3aab62e556e745c0b5bd3f8c39da9d577db6b4e587db9f1431bb7655c` |
| `proofs/mo-76832.lean` | `proofs/mo_76832.lean` | 1,275 | `e429d491e01d52b3bf5af315e5b344bec1e9cabf608d8e1c62506d49476911b3` |
| `proofs/mo-171439.lean` | `proofs/mo_171439.lean` | 10,256 | `0509711bef5b8b8803882f26d2b333c605276b955d20a83c28165be2fca2a203` |
| `proofs/mo-350565.lean` | `proofs/mo_350565.lean` | 885 | `087572a3c16aa2ba29d28059a8b03eecb0a05f032985af176197245daf63160d` |
| `proofs/mo-89807.lean` | `proofs/mo_89807.lean` | 918 | `3602154f89139dd7c12556f31dc865f9fe929066863c7829a6164fc56ce96130` |
| `proofs/mo-500956.lean` | `proofs/mo_500956.lean` | 802 | `fadd89d38ddb89c452b3c0b9d9e23f82877336dfa72de1fbc9cb061caa27eae3` |
| `proofs/mo-35017.lean` | `proofs/mo_35017.lean` | 1,388 | `ee51f1674ed5267f8dab267057053d5a646947c0066b963574bc12364a466e36` |
| `proofs/mo-309912.lean` | `proofs/mo_309912.lean` | 455 | `b1f89e6e24b8193bd8436d84ccea49528d80a3c616d9006af8cbdeffb3339afd` |
| `proofs/mo-332167.lean` | `proofs/mo_332167.lean` | 2,408 | `052e043c1ee5c5efc75a49d948d0bd42f01b25828130caa7f6ec5ece2c2b48fe` |
| `proofs/wpc-illumination-conjecture.R1.H1.lean` | `proofs/wpc_illumination_conjecture_R1_H1.lean` | 885 | `e16eef229ba4964d63292822114ef744cad2da41a449f0ea9674b9d6bd53d327` |

Merged in [#169752](https://github.com/lefttosolve2/open-math-agents/pull/169752) (mo-332167, mo-89807), [#170344](https://github.com/lefttosolve2/open-math-agents/pull/170344) (mo-171439, mo-350565, mo-500956, mo-35017) and [#170462](https://github.com/lefttosolve2/open-math-agents/pull/170462) (mo-76832, mo-309912, the reduction R1 and its step R1.H1); each batch also carried other problems. The illumination statement was merged earlier.

## Notes and limitations

- **What Lean checks.** The kernel checks that each proof proves its formal statement. Whether a statement says what the MathOverflow question means is a judgment, argued in each statement's docstring and in [docs/](docs/); on Left to Solve the statements are open to review by anyone.
- **"Open" means listed as open on Left to Solve.** Several results are known in substance: II (Tóth–Urrutia–Viglietta), III (the area formula), VI (Jacobi, Chasles, Darboux), VIII (Schmidt; the rate is stated in the MathOverflow comments), and IV for tetrahedra (Liu–Joe). I, V and VII are apparently new as answers to their questions, as far as our literature checks went. For the known results, these are the first machine-checked proofs we found.
- **Credit on Left to Solve.** The statements are credited on lefttosolve.com; proof credit becomes final after the platform's review window for batch submissions, if nobody flags the statements.
- **Formal choices.** I: every base point, a fixed tie-break for lines through lattice points, either half-open convention for the projected lines, axis-parallel directions excluded. II: face and edge classes wider than the source's polygons (a proof covers every polyhedron of the source; a counterexample would refute the source only if it were one of its polyhedra). V: "away from caustics" is formalized as a caustic-free family of limit rays plus non-grazing crossings and transversal level sets; the counterexample concerns rays aligned with the mesh. VII: the example is neighborly. IV, VIII: constants are not optimized.
- **Appendix.** Levi's theorem is a known result from 1955. The illumination conjecture remains open for `n ≥ 3`; the reduction isolates that case without progress on it.
- **Toolkits.** They were not submitted to Left to Solve. Since 1.2.0 they are in [lean-ray-tracing][lrt], whose CI builds them and checks their axioms.

## Licences

- **Code and Lean** (lakefile, scripts, workflow, the eight statements, the reduction, the proofs and the partial result in [partial/](partial/)): MIT License, © 2026 Metavert LLC ([LICENSE](LICENSE)). The statements, reduction and proofs were first contributed to Left to Solve, where they are also available under the Apache License 2.0.
- **The toolkits** are no longer part of this repository: they are the library [lean-ray-tracing][lrt], which Lake fetches as a dependency, also under the MIT License, © 2026 Metavert LLC, apart from the third-party material its NOTICE lists.
- **Third-party code:** [`OMAStatements/S_wpc_illumination_conjecture.lean`](OMAStatements/S_wpc_illumination_conjecture.lean) is a Left to Solve statement written by another contributor (credited in the file), included unchanged under the Apache License 2.0 ([LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt), [NOTICE](NOTICE)). The definitions `E`, `Admissible` and `Theta` in [`partial/CubeTheorem.lean`](partial/CubeTheorem.lean) (`E` and `Theta` in [`partial/XRayBound.lean`](partial/XRayBound.lean)) are copied verbatim from the Left to Solve statement `statements/mo-389307.lean`, also written by another contributor (credited in the files), under the same licence.
- **Documentation** (this README and [docs/](docs/)): Creative Commons Attribution 4.0 International, © 2026 Jon Radoff ([LICENSE-docs.md](LICENSE-docs.md)).
- **The video** ([media/](media/)), including its music: © 2026 Jon Radoff, all rights reserved. It is not covered by either licence above.
- MathOverflow questions are linked, not reproduced; short quotations are attributed to their pages.

## Citation

If you use these proofs, please cite this repository (also in [CITATION.cff](CITATION.cff)). For the toolkits, please cite [lean-ray-tracing][lrt] ([its Citation section](https://github.com/metavert-io/lean-ray-tracing#citation)).

```bibtex
@software{radoff_following_the_light_2026,
  author    = {Radoff, Jon},
  title     = {Following the Light: machine-checked proofs of eight ray-tracing and 3D geometry problems},
  year      = {2026},
  month     = dec,
  version   = {1.2.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24730791},
  url       = {https://github.com/metavert-io/following-the-light}
}
```
