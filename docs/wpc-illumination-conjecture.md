# Appendix. The illumination conjecture in the plane: Levi's theorem, machine-checked

| | |
|---|---|
| Problem | [wpc-illumination-conjecture](https://lefttosolve.com/p/wpc-illumination-conjecture) on Left to Solve (Levi–Hadwiger–Gohberg–Markus–Boltyanski) |
| Status | **Open** for `n ≥ 3`. What is proved here is the known planar case (Levi, 1955), formalized as the first step of a reduction |
| Statement | [`OMAStatements/S_wpc_illumination_conjecture.lean`](../OMAStatements/S_wpc_illumination_conjecture.lean) (50 lines; written by another Left to Solve contributor, Apache-2.0) |
| Reduction R1 | [`OMAReductions/R_wpc_illumination_conjecture_R1.lean`](../OMAReductions/R_wpc_illumination_conjecture_R1.lean) (258 lines), `OMA.R_wpc_illumination_conjecture_R1.main : H1 → H2 → main` |
| Step R1.H1 | [`proofs/wpc_illumination_conjecture_R1_H1.lean`](../proofs/wpc_illumination_conjecture_R1_H1.lean) (885 lines), `OMA.solution : OMA.R_wpc_illumination_conjecture_R1.H1` |
| Toolkit | [Illumination](https://github.com/metavert-io/lean-ray-tracing/blob/v1.0.0/RayTracing/Illumination.lean) in [lean-ray-tracing](https://github.com/metavert-io/lean-ray-tracing) |

## The conjecture

Shine parallel light at a convex body: a direction `d` *illuminates* a boundary point `x` when the ray from `x` along
`d` enters the interior at once, not skimming along the boundary, which is the grazing test of a light ray. How many
directions does a convex body need? Equivalently, how many smaller homothetic copies `sK + v` (`0 < s < 1`) cover `K`?
The conjecture: every convex body in `ℝⁿ` is covered by `2ⁿ` smaller homothets, and `2ⁿ` are necessary only for
parallelepipeds. The merged statement is this covering form, for every `n`:
`CoveredBy K (2^n) ∧ (¬ CoveredBy K (2^n − 1) ↔ IsParallelepiped K)` for compact convex `K` with nonempty interior.

## The reduction R1

R1 splits the conjecture into two hypotheses:

- `H1` (Levi, 1955): every planar convex body that is not a parallelogram is covered by three smaller homothets;
- `H2` (the open remainder): for `n ≥ 3`, every convex body that is not a parallelepiped is covered by `2ⁿ − 1` smaller
  homothets.

Inside the reduction file, kernel-checked: a parallelepiped is covered by its `2ⁿ` half-size copies at the vertices and
not by `2ⁿ − 1` (a smaller homothet holds at most one vertex), in every dimension; in dimensions 0 and 1 every convex
body is a parallelepiped; `CoveredBy` is monotone in the number of copies. Then `main : H1 → H2 → statement` (cases
`n = 0, 1, 2, ≥ 3`). Given the parallelepiped half, `H2` is equivalent to the conjecture for `n ≥ 3`, no weaker and no
stronger. As the file's docstring says, this is a formal decomposition (known cases discharged, the open part
isolated), not progress on the open cases.

## Written proof of H1 (Levi's theorem)

Notation: `K ⊂ ℝ²` compact and convex with interior, `u(θ) = (cos θ, sin θ)`; `θ` is an *outer normal angle* at
`x ∈ K` if `x` maximizes `⟨u(θ), ·⟩` on `K`.

1. *From lights to covers (any dimension).* If every point of `K` is illuminated by one of `d₁, …, d_m`, then `K` is
   covered by `m` smaller homothets. At a point the good `ε` form an interval `(0, ε_x]` (convexity), so compactness
   gives one `δ` with `K ⊆ ⋃(int K − δdᵢ)`; with `c ∈ int K`, `int K` is the increasing union of `c + λ(int K − c)`,
   `λ ↑ 1`, so compactness gives one `λ < 1` and `K ⊆ ⋃(λK + (1 − λ)c − δdᵢ)`.
2. *Normal arcs.* `sin(b − a) u(θ) = sin(b − θ) u(a) + sin(θ − a) u(b)`, so an angle between two normal angles of `x`
   less than `π` apart is again one. No point has opposite normals (else `K` lies in a line). Hence the normal angles at
   `x` form an arc `[α, β]` modulo `2π` with `β − α < π`, and an angle strictly inside it is a normal angle of `x` only.
3. *Separation.* If `d` does not illuminate `x ∈ K`, some outer normal angle `θ` at `x` has `⟨u(θ), d⟩ ≥ 0`
   (Hahn–Banach between `int K` and the open ray `x + ℝ₊d`).
4. *Apex criterion.* Let `p₁ < p₂ < p₃ < p₁ + π` and take the directions `u(p₃ − π/2)`, `u(p₂ + π/2)`, `u(p₁ − π/2)`.
   If none illuminates `x`, step 3 gives normal angles whose sines have fixed signs, and a case analysis on the arc of
   step 2 shows that the arc contains `[p₁, p₂]`, `[p₃, p₁ + π]` or `[p₂ + π, p₃ + π]`, the fourth case making it longer
   than `π`.
5. *Gap angles; a triple gives three lights.* Call `θ` a *gap* if it is strictly inside no point's normal arc (edge
   normals, smooth normals, ends of corner arcs). If `u < y < v < u + π` with `u`, `v` and `y + π` gaps, put
   `p₁ = u − (π + u − v)/2`, `p₂ = (u + y)/2`, `p₃ = (y + v)/2`. The three arcs of step 4 contain the gaps strictly inside,
   so no point has a whole arc as normals: the three directions illuminate every point, and step 1 gives three
   homothets.
6. *No triple: a parallelogram.* Every open half-turn contains a gap; with no triple, `θ` a gap implies `θ + π` a gap;
   so the gaps per turn are exactly `a, b, a + π, b + π`. Each of the four intervals is one corner's normal arc, and with
   the independent functionals `⟨u(a), ·⟩`, `⟨u(b), ·⟩` the body is the parallelogram spanned by those four corners.
7. *Assembly.* Not a parallelogram gives a triple (6), hence three homothets (5). ∎

The reformulation used (three positively spanning directions illuminate `K` iff none of the three alternate arcs cut
out by their six perpendicular normals lies inside one corner's normal arc) turns the geometry into linear
inequalities on angles, which keeps the Lean proof short.

## Lean map

| Step | Declarations | Line |
|---|---|---|
| definitions | `Illuminates` | [29](../proofs/wpc_illumination_conjecture_R1_H1.lean#L29) |
| 1 | `coveredBy_of_illuminates` | [124](../proofs/wpc_illumination_conjecture_R1_H1.lean#L124) |
| 2 | `normal_arc` | [299](../proofs/wpc_illumination_conjecture_R1_H1.lean#L299) |
| 3 | `exists_normal_of_not_illuminates` | [375](../proofs/wpc_illumination_conjecture_R1_H1.lean#L375) |
| 4 | `apex_of_not_illuminated` | [448](../proofs/wpc_illumination_conjecture_R1_H1.lean#L448) |
| 5 | `illuminates_of_triple` | [536](../proofs/wpc_illumination_conjecture_R1_H1.lean#L536) |
| 6 | `isParallelepiped_of_noTriple` | [838](../proofs/wpc_illumination_conjecture_R1_H1.lean#L838) |
| 7 | `levi`, `OMA.solution` | [872](../proofs/wpc_illumination_conjecture_R1_H1.lean#L872), [882](../proofs/wpc_illumination_conjecture_R1_H1.lean#L882) |
| reduction | `parallelepiped_coveredBy`, `parallelepiped_not_coveredBy`, `main` | [reduction file](../OMAReductions/R_wpc_illumination_conjecture_R1.lean#L246) |

## Prior work and credit

- F. W. Levi, "Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns", *Arch. Math.* 6 (1955)
  369–370: the planar case, in the form "covered by translates of the open kernel". H. Hadwiger (1957), I. Gohberg and
  A. Markus (1960) and V. Boltyanski (1960, illumination) posed the general problem; the equivalences are standard
  (K. Bezdek and M. A. Khan, [arXiv:1602.06040](https://arxiv.org/abs/1602.06040)).
- We found no earlier formalization of Levi's theorem. Mathlib and formal-conjectures have no illumination results; a
  public Lean project has definitions and the equivalence between directional illumination and covers by translates of
  the interior, but not the planar theorem.
- The gap-angle reformulation above is our own; we did not find Levi's two-page argument online.

## What this is not

It is not progress on the illumination conjecture, which remains open in dimension three and above. It is a
machine-checked proof of a known theorem, placed as the first step of a reduction that isolates the open case.

---
Text licensed under [CC BY 4.0](../LICENSE-docs.md), © 2026 Jon Radoff.
