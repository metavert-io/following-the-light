/-
Part of Following the Light (https://github.com/metavert-io/following-the-light):
a partial answer to MathOverflow 389307 for the 3-cube, written up in docs/mo-389307.md.
MIT License © 2026 Metavert LLC, except the definitions `E`, `Admissible` and `Theta`, copied
verbatim from Left to Solve's statements/mo-389307.lean (Apache License 2.0; see NOTICE).
If you use this file, please cite: Jon Radoff, Following the Light (2026), https://doi.org/10.5281/zenodo.24730791.
-/
import Mathlib

/-!
# On the 3-cube, five chord maps suffice and three do not (MathOverflow 389307)

Let `K = -K` be a convex body in `ℝⁿ`. A direction `u` is *admissible* if every line `x + ℝu`
through a boundary point meets `∂K` in at most two points. Then `θ_u : ∂K → ∂K` sends `x` to the
other end of its chord parallel to `u`, or to `x` itself if that line has no other boundary point.
T. Banakh asked (MathOverflow 389307, 2021, the weak form of his Lviv Scottish Book problem,
MathOverflow 388960) whether there are always admissible `u₁, …, u_m` such that
`θ_{u_m} ∘ ⋯ ∘ θ_{u₁}` has no fixed point on `∂K`.

This file treats the 3-cube `K3 = [-1,1]^3`, the unit ball of `ℓ∞³`. The cube has no non-extremal
basis (S. A. Bîsceanu's answer to MathOverflow 388960), so the strong version, with `m = n`
directions, fails for it.

## How the statements below encode the question

* `E`, `Admissible` and `Theta` are copied verbatim from the Left to Solve statement
  `statements/mo-389307.lean` (namespace `OMA.S_mo_389307`), whose header credits petepp2 (GitHub).
* `θ_u` is never defined as a function. `Theta K u x y` is a relation (read "`θ_u x = y`"). A
  composition of `m` chord maps is encoded by chains `x : Fin (m + 1) → E n` with `x 0 ∈ frontier K`
  and `Theta K (u k) (x k) (x (k + 1))` for each `k < m` (written `x k.castSucc` and `x k.succ`):
  each step picks `x (k + 1)` from the set `Theta K (u k) (x k)`. A chain is closed if `x m = x 0`
  (written `x (Fin.last m) = x 0`). The positive results say that every chain has `x m ≠ x 0`; the
  negative ones produce a closed chain.
* For an honestly admissible `u` and `x ∈ ∂K`, exactly one `y` satisfies `Theta K u x y`
  (`theta_existsUnique`), and it is the question's `θ_u x`. So for honestly admissible directions a
  chain from `x 0` is the orbit `x (k + 1) = θ_{u k} (x k)`, and "no closed chain" says that the
  composition `θ_{u (m - 1)} ∘ ⋯ ∘ θ_{u 0}` (`u 0` applied first) has no fixed point on `∂K`. This
  translation is read off `theta_existsUnique`; it is not itself a Lean theorem.
* `HonestAdmissible` is the question's admissibility: the text of the statement's `Admissible` with
  `Set.ncard` replaced by `Set.encard`. The statement's own `Admissible` is vacuous (last item of
  the next list).

## Main results (standard axioms only)

* **Theorem A, explicit form** (`honest_dirs5`, `no_closed_chain_dirs5`). The five directions
  `dirs5 = ![a, b, c, a, w]` with `a = (1,1,-2)`, `b = (1,-2,1)`, `c = (2,-1,-1)` and
  `w = (1,1,1)` (`a` is used twice) are honestly admissible, and every `Theta`-chain along them
  that starts on `∂K3` has `x 5 ≠ x 0`. Read through `theta_existsUnique`:
  `θ_w ∘ θ_a ∘ θ_c ∘ θ_b ∘ θ_a` has no fixed point on `∂K3`.
* **Theorem A, existential forms.** `cube_five`: there are `u : Fin 5 → E 3`, each honestly
  admissible and `Admissible`, with no closed chain (the statement does not name the directions;
  the proof's witness is `dirs5`). `cube_main_honest`: `main`'s conclusion for `K3` with
  `HonestAdmissible` in place of `Admissible`; `m` and `u` are existential (witness `m = 5`,
  `dirs5`), and `main`'s hypotheses on the body are not restated. `cube_main`: `main`'s hypotheses
  on the body, proved for `K3` (convex, compact, nonempty interior, symmetric; `2 ≤ 3` is
  omitted), together with `main`'s conclusion for `K3`, `m` existential as in `main` (witness
  `m = 5`). `cube_main` uses the statement's vacuous `Admissible`, so its conclusion already
  follows from `cube_main_m1_loophole` with `m = 1`; on its own it does not certify Theorem A.
* **Theorem B** (`cube_le_three`, `cube_not_three`, `closed_chain_of_unxrayed`). For every
  `m ≤ 3` and all honestly admissible `u : Fin m → E 3` a closed chain exists. Some sign pattern
  is, for every `i`, neither that of `u i` nor its opposite (`exists_free_pattern`: `m` directions
  exclude at most `2m ≤ 6` of the `8` patterns), and the vertex with that pattern is alone on each
  of its `u i`-lines (`alone_vert`; informally, no direction X-rays it), so the constant chain
  there is closed. This is Bîsceanu's vertex count, applied to any `m ≤ 3`. `vert` and the
  counting step `exists_free_pattern` follow `vert` and the lemma `good` of xor2k (GitHub) in
  `proofs/mo-388960.lean`, the Left to Solve disproof of the strong version for the sup-norm space
  of dimension 3 (lefttosolve2/open-math-agents, PR 72960).
* **Not formalized: `m = 4`.** A parity argument excludes it (each `θ_u` has degree `-1`, and a
  fixed-point-free self-map of `S²` has degree `-1`, so `m` must be odd); it needs Brouwer degree
  and is argued on paper only. Lean proves that no `m ≤ 3` works and that `m = 5` works; that five
  is the least number of chord maps for the cube also uses the paper argument.
* **Structural lemmas** (any dimension; no hypothesis on `K` beyond those listed):
  `theta_existsUnique` (above; `u` honestly admissible, `x ∈ ∂K`); `conj` (`θ_a` is an involution;
  `a` honestly admissible, and the start `x₃` of the step `x₃ → x₀` is assumed to lie in `∂K`);
  `block_last` (block lemma: if a linear functional kills every direction but the last, a closed
  chain has a degenerate last step); `closed_chain_iff_of_linearIndependent` (basis case: for
  linearly independent directions, a closed chain from `p` exists iff `p` is a boundary point
  alone on every line `p + ℝ uᵢ`); `closed_chain_of_orthogonal` and `closed_chain_of_span_ne_top`
  (directions must span; `K` convex, compact and nonempty, directions honestly admissible).
* **The statement's `Admissible` is vacuous** (`admissible_iff_ne_zero`, any convex `K`): it counts
  with `Set.ncard`, which is `0` on infinite sets, and the boundary points of a convex set on a
  line are at most two or infinitely many (`mid_in_frontier`), so it only says `u ≠ 0`. Under it
  one coordinate direction already satisfies `main`'s conclusion for the cube
  (`cube_main_m1_loophole`, `m = 1`), and so do the three coordinate directions
  (`cube_std_basis_loophole`, `m = 3`), although no coordinate direction is admissible in the
  question's sense (`stdBasis_not_honest`).

Checked with Lean 4.33.1 and Mathlib v4.33.1 (commit 0df444a3).

Proof of Theorem A, in brief. Let `x₀ → x₁ → ⋯ → x₅ = x₀` be a closed chain,
`x_{k+1} = x_k + t_k u_k`. Summing coordinates kills `a, b, c`, so `t₄ = 0` and `x₀` is alone on
its `w`-line. Both `a`-steps lie on the `a`-line through `x₀ = x₄`, which has at most two boundary
points, so `x₃ = x₁` (`conj`); then `t₁ b + t₂ c = 0` gives `t₁ = t₂ = 0`, and `x₁` is alone on
its `b`-line and on its `c`-line, which forces `x₁ = (s, s, z)` with `s = ±1` (`shadow_bc`).
Finally `x₀ = x₁ - t₀ a` must have one coordinate `1` and one `-1` (alone on the `w`-line); with
`|z| ≤ 1` this forces `t₀ = 0`, and then `x₀ = x₁`, alone on its `a`-line, is `±(1,1,1)`, which
has no such pair of coordinates. In `no_closed_chain_dirs5` the block and basis steps are
coordinate arithmetic; it does not call `block_last` or `closed_chain_iff_of_linearIndependent`.
-/

namespace OMA.S_mo_389307

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The direction `u` is admissible for `K`. -/
def Admissible {n : ℕ} (K : Set (E n)) (u : E n) : Prop :=
  u ≠ 0 ∧ ∀ x ∈ frontier K, {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.ncard ≤ 2

/-- `θ_u(x) = y`. -/
def Theta {n : ℕ} (K : Set (E n)) (u x y : E n) : Prop :=
  y ∈ frontier K ∧ (∃ t : ℝ, y = x + t • u) ∧
    (y ≠ x ∨ ∀ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) → z = x)

end OMA.S_mo_389307

namespace CubeChord

open OMA.S_mo_389307

/-! ## Part 1. General facts about `Theta` chains (any dimension, any set) -/

/-- Honest admissibility, the question's notion: `u ≠ 0`, and for every boundary point `x` the
boundary points on the line `x + ℝ u` number at most two, counted with `Set.encard` (which is `⊤`
on infinite sets). The text is the statement's `Admissible` with `ncard` replaced by `encard`. -/
def HonestAdmissible {n : ℕ} (K : Set (E n)) (u : E n) : Prop :=
  u ≠ 0 ∧ ∀ x ∈ frontier K, {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.encard ≤ 2

/-- Honest admissibility implies the statement's `Admissible` (for any set `K`). -/
theorem HonestAdmissible.admissible {n : ℕ} {K : Set (E n)} {u : E n}
    (h : HonestAdmissible K u) : Admissible K u := by
  refine ⟨h.1, fun x hx => ?_⟩
  have h2 : {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.encard ≤ ((2 : ℕ) : ℕ∞) := by
    simpa using h.2 x hx
  exact (Set.encard_le_coe_iff_finite_ncard_le.1 h2).2

/-- Every boundary point of `K` on the line `x + ℝ u` is `x` itself. `x` need not be a boundary
point; for `x ∈ frontier K` this is the degenerate case of `Theta` (`theta_self_iff`). -/
def Alone {n : ℕ} (K : Set (E n)) (u x : E n) : Prop :=
  ∀ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) → z = x

/-- A degenerate step `Theta K u x x` holds iff `x` is a boundary point alone on its `u`-line. -/
theorem theta_self_iff {n : ℕ} {K : Set (E n)} {u x : E n} :
    Theta K u x x ↔ x ∈ frontier K ∧ Alone K u x := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3.resolve_left (fun h => h rfl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ⟨0, by simp⟩, Or.inr h2⟩

theorem alone_neg {n : ℕ} {K : Set (E n)} {u x : E n} : Alone K (-u) x ↔ Alone K u x := by
  constructor
  · intro h z hz ht
    obtain ⟨t, ht⟩ := ht
    exact h z hz ⟨-t, by rw [ht]; simp⟩
  · intro h z hz ht
    obtain ⟨t, ht⟩ := ht
    exact h z hz ⟨-t, by rw [ht]; simp⟩

theorem line_inj {n : ℕ} {x u : E n} (hu : u ≠ 0) {s t : ℝ} (h : x + s • u = x + t • u) :
    s = t :=
  smul_left_injective ℝ hu (add_left_cancel h)

theorem encard_le_two_of_no_three {α : Type*} {S : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → False) : S.encard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
  · simp [hS]
  by_cases hb : ∃ b ∈ S, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hb
    have hsub : S ⊆ {a, b} := by
      intro c hc
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      exact h a ha b hb c hc (Ne.symm hba) (Ne.symm hne.1) (Ne.symm hne.2)
    calc S.encard ≤ ({a, b} : Set α).encard := Set.encard_le_encard hsub
      _ = 2 := Set.encard_pair (Ne.symm hba)
  · push Not at hb
    have hsub : S ⊆ {a} := fun c hc => hb c hc
    calc S.encard ≤ ({a} : Set α).encard := Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton a
      _ ≤ 2 := by norm_num

theorem false_of_three {α : Type*} {S : Set α} (hS : S.encard ≤ 2) {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    False := by
  have h3 : ({a, b, c} : Set α).encard = 3 :=
    Set.encard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsub : ({a, b, c} : Set α) ⊆ S := by
    intro y hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have := (Set.encard_le_encard hsub).trans hS
  rw [h3] at this
  norm_num at this

/-- Among three distinct reals one lies strictly between the other two. -/
theorem false_of_three_reals {P : ℝ → Prop}
    (key : ∀ p q r : ℝ, p < q → q < r → P p → P q → P r → False)
    {s1 s2 s3 : ℝ} (h1 : P s1) (h2 : P s2) (h3 : P s3) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3)
    (h23 : s2 ≠ s3) : False := by
  rcases lt_or_gt_of_ne h12 with a | a <;> rcases lt_or_gt_of_ne h13 with b | b <;>
    rcases lt_or_gt_of_ne h23 with c | c
  · exact key _ _ _ a c h1 h2 h3
  · exact key _ _ _ b c h1 h3 h2
  · linarith
  · exact key _ _ _ b a h3 h1 h2
  · exact key _ _ _ a b h2 h1 h3
  · linarith
  · exact key _ _ _ c b h2 h3 h1
  · exact key _ _ _ c a h3 h2 h1

/-- For an honestly admissible `u` and `x ∈ frontier K`, exactly one `y` satisfies
`Theta K u x y`. So on `frontier K` the relation `Theta K u` is the graph of a function, and that
`y` is the question's `θ_u x` (the other boundary point on the line, or `x` if there is none).
Lean never defines `θ_u` as a function; the chain theorems use the relation. -/
theorem theta_existsUnique {n : ℕ} {K : Set (E n)} {u x : E n} (hu : HonestAdmissible K u)
    (hx : x ∈ frontier K) : ∃! y, Theta K u x y := by
  by_cases hal : Alone K u x
  · exact ⟨x, theta_self_iff.2 ⟨hx, hal⟩, fun y hy => hal y hy.1 hy.2.1⟩
  · have hz : ∃ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) ∧ z ≠ x := by
      by_contra h
      push Not at h
      exact hal fun z hz ht => h z hz ht
    obtain ⟨z, hz, hzt, hzx⟩ := hz
    refine ⟨z, ⟨hz, hzt, Or.inl hzx⟩, fun y hy => ?_⟩
    have hyx : y ≠ x := hy.2.2.resolve_right hal
    by_contra hyz
    obtain ⟨t, ht⟩ := hzt
    obtain ⟨s, hs⟩ := hy.2.1
    exact false_of_three (hu.2 x hx) (a := x) (b := y) (c := z) ⟨hx, 0, by simp⟩ ⟨hy.1, s, hs⟩
      ⟨hz, t, ht⟩ (Ne.symm hyx) (Ne.symm hzx) hyz

/-- Conjugation: let `a` be honestly admissible, `x₀ → x₁` an `a`-step (`Theta K a x0 x1`) and
`x₃ → x₀` an `a`-step (`Theta K a x3 x0`) with `x₃ ∈ frontier K`. Then `x₃ = x₁` (`θ_a` is an
involution). The hypothesis `x₃ ∈ frontier K` is explicit because `Theta K a x3 x0` puts only its
target `x₀` on the boundary. -/
theorem conj {n : ℕ} {K : Set (E n)} {a x0 x1 x3 : E n} (ha : HonestAdmissible K a)
    (h0 : Theta K a x0 x1) (h3 : Theta K a x3 x0) (hx3 : x3 ∈ frontier K) : x3 = x1 := by
  obtain ⟨hx1, ⟨t1, ht1⟩, h0d⟩ := h0
  obtain ⟨hx0, ⟨t3, ht3⟩, h3d⟩ := h3
  have hS := ha.2 x0 hx0
  have m1 : x1 ∈ {y ∈ frontier K | ∃ t : ℝ, y = x0 + t • a} := ⟨hx1, t1, ht1⟩
  have m3 : x3 ∈ {y ∈ frontier K | ∃ t : ℝ, y = x0 + t • a} := ⟨hx3, -t3, by rw [ht3]; simp⟩
  have m0 : x0 ∈ {y ∈ frontier K | ∃ t : ℝ, y = x0 + t • a} := ⟨hx0, 0, by simp⟩
  by_cases hal : Alone K a x0
  · exact (hal x3 hx3 m3.2).trans (hal x1 hx1 m1.2).symm
  · have h01 : x1 ≠ x0 := h0d.resolve_right hal
    have h03 : x0 ≠ x3 := by
      rcases h3d with h | h
      · exact h
      · exfalso
        apply hal
        have hx03 : x0 = x3 := h x0 hx0 ⟨t3, ht3⟩
        rw [hx03]
        exact h
    by_contra h31
    exact false_of_three hS m0 m1 m3 (Ne.symm h01) h03 (Ne.symm h31)

/-- Telescoping along a chain. -/
theorem telescope {n : ℕ} : ∀ {m : ℕ} (x : Fin (m + 1) → E n) (d : Fin m → E n),
    (∀ i : Fin m, x i.succ = x i.castSucc + d i) → x (Fin.last m) = x 0 + ∑ i, d i
  | 0, x, d, _ => by simp
  | m + 1, x, d, h => by
    have ih := telescope (fun j : Fin (m + 1) => x j.castSucc) (fun i : Fin m => d i.castSucc)
      (fun i => by
        have hi := h i.castSucc
        rw [Fin.succ_castSucc] at hi
        exact hi)
    simp only [Fin.castSucc_zero] at ih
    rw [Fin.sum_univ_castSucc]
    have hl := h (Fin.last m)
    rw [Fin.succ_last] at hl
    rw [hl, ih]
    abel

theorem chain_steps {n m : ℕ} {K : Set (E n)} {u : Fin m → E n} {x : Fin (m + 1) → E n}
    (hx : ∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) :
    ∃ t : Fin m → ℝ, ∀ i, x i.succ = x i.castSucc + t i • u i := by
  choose t ht using fun i => (hx i).2.1
  exact ⟨t, ht⟩

/-- Basis case (as in the strong version, where the `m = n` directions form a basis): for linearly
independent directions `u` and any point `p`, a closed chain with `x 0 = p` and `x 0 ∈ frontier K`
exists iff `p` is a boundary point alone on every line `p + ℝ uᵢ`. No hypothesis on `K` and no
admissibility is assumed. -/
theorem closed_chain_iff_of_linearIndependent {n m : ℕ} {K : Set (E n)} {u : Fin m → E n}
    (hu : LinearIndependent ℝ u) (p : E n) :
    (∃ x : Fin (m + 1) → E n, x 0 = p ∧ x 0 ∈ frontier K ∧
      (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = x 0) ↔
    (p ∈ frontier K ∧ ∀ i, Alone K (u i) p) := by
  constructor
  · rintro ⟨x, rfl, hx0, hx, hcl⟩
    obtain ⟨t, ht⟩ := chain_steps hx
    have hsum := telescope x (fun i => t i • u i) ht
    rw [hcl] at hsum
    have hz : ∑ i, t i • u i = 0 := by simpa using hsum
    have ht0 : ∀ i, t i = 0 := Fintype.linearIndependent_iff.1 hu t hz
    have hconst : ∀ k : Fin (m + 1), x k = x 0 := by
      intro k
      induction k using Fin.induction with
      | zero => rfl
      | succ i ih => rw [ht i, ht0 i, zero_smul, add_zero, ih]
    refine ⟨hx0, fun i => ?_⟩
    have := hx i
    rw [hconst i.succ, hconst i.castSucc] at this
    exact (theta_self_iff.1 this).2
  · rintro ⟨hp, hal⟩
    exact ⟨fun _ => p, rfl, hp, fun i => theta_self_iff.2 ⟨hp, hal i⟩, rfl⟩

/-- Block lemma: let `f` be a linear functional with `f (u i) = 0` for every direction but the
last and `f (u (Fin.last m)) ≠ 0`. Then a closed chain `x 0 → ⋯ → x (m + 1) = x 0` has a
degenerate last step: `x m = x 0` (written `x (Fin.last m).castSucc`), and `x 0` is alone on its
line in the last direction. No hypothesis on `K` and no admissibility is assumed. -/
theorem block_last {n m : ℕ} {K : Set (E n)} {u : Fin (m + 1) → E n} {x : Fin (m + 2) → E n}
    (f : E n →ₗ[ℝ] ℝ) (hf : ∀ i : Fin m, f (u i.castSucc) = 0) (hlast : f (u (Fin.last m)) ≠ 0)
    (hx : ∀ i : Fin (m + 1), Theta K (u i) (x i.castSucc) (x i.succ))
    (hclosed : x (Fin.last (m + 1)) = x 0) :
    x (Fin.last m).castSucc = x 0 ∧ Alone K (u (Fin.last m)) (x 0) := by
  obtain ⟨t, ht⟩ := chain_steps hx
  have hsum := telescope x (fun i => t i • u i) ht
  rw [hclosed] at hsum
  have hz : ∑ i, t i • u i = 0 := by simpa using hsum
  have hf0 := congrArg f hz
  rw [map_sum, Fin.sum_univ_castSucc] at hf0
  simp only [map_smul, hf, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
    map_zero] at hf0
  have htl : t (Fin.last m) = 0 := by
    rcases mul_eq_zero.1 hf0 with h | h
    · exact h
    · exact absurd h hlast
  have hstep := ht (Fin.last m)
  rw [htl, zero_smul, add_zero, Fin.succ_last, hclosed] at hstep
  refine ⟨hstep.symm, ?_⟩
  have := hx (Fin.last m)
  rw [Fin.succ_last, hclosed, ← hstep] at this
  exact (theta_self_iff.1 this).2

/-- Span lemma: let `K` be convex, compact and nonempty, every `u i` honestly admissible, and
`ν ≠ 0` orthogonal to every `u i` (so the directions do not span). Then a closed chain with
`x 0 ∈ frontier K` exists (the proof takes the constant chain at a point where `⟪ν, ·⟫` is
maximal on `K`). -/
theorem closed_chain_of_orthogonal {n m : ℕ} {K : Set (E n)} (hKc : Convex ℝ K)
    (hK : IsCompact K) (hne : K.Nonempty) {u : Fin m → E n}
    (hu : ∀ i, HonestAdmissible K (u i)) {ν : E n} (hν : ν ≠ 0)
    (horth : ∀ i, inner ℝ ν (u i) = 0) :
    ∃ x : Fin (m + 1) → E n, x 0 ∈ frontier K ∧
      (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = x 0 := by
  have hcont : Continuous fun z : E n => inner ℝ ν z := continuous_const.inner continuous_id
  obtain ⟨p, hpK, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  have hmax' : ∀ z ∈ K, inner ℝ ν z ≤ inner ℝ ν p := fun z hz => isMaxOn_iff.1 hmax z hz
  have hfr : ∀ y ∈ K, inner ℝ ν y = inner ℝ ν p → y ∈ frontier K := by
    intro y hy hyv
    rw [hK.isClosed.frontier_eq]
    refine ⟨hy, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hint
    have hνpos : 0 < ‖ν‖ := norm_pos_iff.2 hν
    have hzb : y + (ε / (2 * ‖ν‖)) • ν ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp
      linarith
    have hz := hmax' _ (interior_subset (hball hzb))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz
    have : 0 < ε / (2 * ‖ν‖) * ‖ν‖ ^ 2 := by positivity
    linarith
  have hp : p ∈ frontier K := hfr p hpK rfl
  have hal : ∀ i, Alone K (u i) p := by
    intro i z hz hzt
    obtain ⟨t, ht⟩ := hzt
    by_contra hzp
    have hzK : z ∈ K := hK.isClosed.frontier_subset hz
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hzp
      rw [ht]
      simp
    have hwK : p + (t / 2) • u i ∈ K := by
      have := hKc hpK hzK (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      convert this using 1
      rw [ht]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hinner : inner ℝ ν (p + (t / 2) • u i) = inner ℝ ν p := by
      rw [inner_add_right, inner_smul_right, horth i, mul_zero, add_zero]
    have hwf := hfr _ hwK hinner
    have hu0 := (hu i).1
    refine false_of_three ((hu i).2 p hp) (a := p + (0 : ℝ) • u i) (b := p + (t / 2) • u i)
      (c := p + t • u i) ⟨by simpa using hp, 0, rfl⟩ ⟨hwf, t / 2, rfl⟩ ⟨ht ▸ hz, t, rfl⟩ ?_ ?_ ?_
    · intro h
      have := line_inj hu0 h
      apply ht0
      linarith
    · intro h
      have := line_inj hu0 h
      exact ht0 this.symm
    · intro h
      have := line_inj hu0 h
      apply ht0
      linarith
  exact ⟨fun _ => p, hp, fun i => theta_self_iff.2 ⟨hp, hal i⟩, rfl⟩

/-- Span lemma, subspace form: let `K` be convex, compact and nonempty (`K.Nonempty` is a
hypothesis) and every `u i` honestly admissible. If the `u i` do not span `E n`, a closed chain
with `x 0 ∈ frontier K` exists. -/
theorem closed_chain_of_span_ne_top {n m : ℕ} {K : Set (E n)} (hKc : Convex ℝ K)
    (hK : IsCompact K) (hne : K.Nonempty) {u : Fin m → E n}
    (hu : ∀ i, HonestAdmissible K (u i)) (hspan : Submodule.span ℝ (Set.range u) ≠ ⊤) :
    ∃ x : Fin (m + 1) → E n, x 0 ∈ frontier K ∧
      (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = x 0 := by
  have hbot : (Submodule.span ℝ (Set.range u))ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨ν, hν, hν0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine closed_chain_of_orthogonal hKc hK hne hu hν0 fun i => ?_
  exact (Submodule.mem_orthogonal' _ _).1 hν (u i) (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_openSegment_line {V : Type*} [AddCommGroup V] [Module ℝ V] (x u : V) {p q r : ℝ}
    (hpq : p < q) (hqr : q < r) : x + q • u ∈ openSegment ℝ (x + p • u) (x + r • u) := by
  have hrp : 0 < r - p := by linarith
  have h1 : (r - q) / (r - p) + (q - p) / (r - p) = 1 := by
    rw [← add_div]
    exact (div_eq_one_iff_eq hrp.ne').2 (by ring)
  have h2 : (r - q) / (r - p) * p + (q - p) / (r - p) * r = q := by
    field_simp
    ring
  refine ⟨(r - q) / (r - p), (q - p) / (r - p), div_pos (by linarith) hrp,
    div_pos (by linarith) hrp, h1, ?_⟩
  calc ((r - q) / (r - p)) • (x + p • u) + ((q - p) / (r - p)) • (x + r • u)
      = ((r - q) / (r - p) + (q - p) / (r - p)) • x
          + ((r - q) / (r - p) * p + (q - p) / (r - p) * r) • u := by
        simp only [smul_add, smul_smul, add_smul]
        abel
    _ = x + q • u := by rw [h1, h2, one_smul]

/-- In a convex set, if three boundary points lie on a line in this order, every point of the
line between the outer two is a boundary point. -/
theorem mid_in_frontier {n : ℕ} {K : Set (E n)} (hK : Convex ℝ K) {x u : E n} {p q r τ : ℝ}
    (hpq : p < q) (hqr : q < r) (hp : x + p • u ∈ frontier K) (hq : x + q • u ∈ frontier K)
    (hr : x + r • u ∈ frontier K) (hτ : τ ∈ Set.Ioo p r) : x + τ • u ∈ frontier K := by
  have hpc : x + p • u ∈ closure K := frontier_subset_closure hp
  have hrc : x + r • u ∈ closure K := frontier_subset_closure hr
  have hτc : x + τ • u ∈ closure K :=
    hK.closure.segment_subset hpc hrc
      (openSegment_subset_segment ℝ _ _ (mem_openSegment_line x u hτ.1 hτ.2))
  by_contra hnf
  have hint : x + τ • u ∈ interior K := by
    by_contra hni
    exact hnf ⟨hτc, hni⟩
  have hqi : x + q • u ∉ interior K := hq.2
  rcases lt_trichotomy τ q with h | h | h
  · exact hqi (hK.openSegment_interior_closure_subset_interior hint hrc
      (mem_openSegment_line x u h hqr))
  · apply hnf
    rw [h]
    exact hq
  · exact hqi (hK.openSegment_closure_interior_subset_interior hpc hint
      (mem_openSegment_line x u hpq h))

/-- The statement's `Admissible` is vacuous: for every convex `K` (no compactness, interior or
symmetry needed) and every `u`, `Admissible K u ↔ u ≠ 0`. `Set.ncard` is `0` on infinite sets, and
the boundary points of `K` on a line are at most two or infinitely many (`mid_in_frontier`). -/
theorem admissible_iff_ne_zero {n : ℕ} {K : Set (E n)} (hK : Convex ℝ K) (u : E n) :
    Admissible K u ↔ u ≠ 0 := by
  refine ⟨fun h => h.1, fun hu => ⟨hu, fun x hx => ?_⟩⟩
  by_cases hfin : {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.Finite
  · by_contra hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).1 (not_le.1 hlt)
    obtain ⟨ha', s1, rfl⟩ := ha
    obtain ⟨hb', s2, rfl⟩ := hb
    obtain ⟨hc', s3, rfl⟩ := hc
    have key : ∀ p q r : ℝ, p < q → q < r → x + p • u ∈ frontier K →
        x + q • u ∈ frontier K → x + r • u ∈ frontier K → False := by
      intro p q r hpq hqr hp hq hr
      apply hfin.not_infinite
      have hsub : (fun τ : ℝ => x + τ • u) '' Set.Ioo p r ⊆
          {y ∈ frontier K | ∃ t : ℝ, y = x + t • u} := by
        rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨mid_in_frontier hK hpq hqr hp hq hr hτ, τ, rfl⟩
      exact Set.Infinite.mono hsub
        (Set.Infinite.image (fun τ1 _ τ2 _ h => line_inj hu h) (Set.Ioo_infinite (hpq.trans hqr)))
    exact false_of_three_reals (P := fun s => x + s • u ∈ frontier K) key ha' hb' hc'
      (fun h => hab (by rw [h])) (fun h => hac (by rw [h])) (fun h => hbc (by rw [h]))
  · rw [Set.Infinite.ncard hfin]
    norm_num

/-- Exit point: a closed set whose trace on a line is bounded above is left through a frontier
point. -/
theorem exists_frontier_ge {n : ℕ} {K : Set (E n)} (hK : IsClosed K) {x u : E n} {s : ℝ}
    (hs : x + s • u ∈ K) (hb : BddAbove {t : ℝ | x + t • u ∈ K}) :
    ∃ t : ℝ, s ≤ t ∧ x + t • u ∈ frontier K := by
  have hcont : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have hTc : IsClosed {t : ℝ | x + t • u ∈ K} := hK.preimage hcont
  refine ⟨sSup {t : ℝ | x + t • u ∈ K}, le_csSup hb hs, ?_⟩
  have hmem : x + sSup {t : ℝ | x + t • u ∈ K} • u ∈ K := hTc.csSup_mem ⟨s, hs⟩ hb
  rw [hK.frontier_eq]
  refine ⟨hmem, fun hint => ?_⟩
  have hopen : IsOpen ((fun t : ℝ => x + t • u) ⁻¹' interior K) :=
    isOpen_interior.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hint
  have hin : sSup {t : ℝ | x + t • u ∈ K} + ε / 2 ∈
      Metric.ball (sSup {t : ℝ | x + t • u ∈ K}) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have h1 : sSup {t : ℝ | x + t • u ∈ K} + ε / 2 ∈ {t : ℝ | x + t • u ∈ K} :=
    show x + (sSup {t : ℝ | x + t • u ∈ K} + ε / 2) • u ∈ K from interior_subset (hball hin)
  have := le_csSup hb h1
  linarith

/-! ## Part 2. The cube `K3 = [-1,1]^3` -/

/-- The cube `{x : ∀ i, |x i| ≤ 1}`. -/
def K3 : Set (E 3) := {x | ∀ i, |x i| ≤ 1}

theorem mem_K3 {x : E 3} : x ∈ K3 ↔ ∀ i, |x i| ≤ 1 := Iff.rfl

theorem isClosed_K3 : IsClosed K3 := by
  have : K3 = ⋂ i, {x : E 3 | |x i| ≤ 1} := by
    ext x
    simp [K3]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem isOpen_box : IsOpen {x : E 3 | ∀ i, |x i| < 1} := by
  have : {x : E 3 | ∀ i, |x i| < 1} = ⋂ i, {x : E 3 | |x i| < 1} := by
    ext x
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem convex_K3 : Convex ℝ K3 := by
  intro x hx y hy a b ha hb hab
  rw [mem_K3] at hx hy ⊢
  intro i
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_le]
  constructor <;> nlinarith

theorem isCompact_K3 : IsCompact K3 := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_K3 ?_
  refine (Metric.isBounded_closedBall (x := (0 : E 3)) (r := 2)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  have h2 := abs_le.1 (hx 2)
  simp only [Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ Real.sqrt (2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

theorem zero_mem_interior_K3 : (0 : E 3) ∈ interior K3 := by
  refine interior_maximal (fun x hx i => (hx i).le) isOpen_box ?_
  intro i
  simp

theorem neg_mem_K3 : ∀ x ∈ K3, -x ∈ K3 := by
  intro x hx i
  rw [PiLp.neg_apply, abs_neg]
  exact hx i

theorem mem_frontier_K3 {x : E 3} : x ∈ frontier K3 ↔ x ∈ K3 ∧ ∃ i, |x i| = 1 := by
  rw [isClosed_K3.frontier_eq]
  constructor
  · rintro ⟨hx, hni⟩
    refine ⟨hx, ?_⟩
    by_contra hne
    push Not at hne
    apply hni
    have hlt : ∀ i, |x i| < 1 := fun i => lt_of_le_of_ne (hx i) (hne i)
    exact interior_maximal (fun y hy i => (hy i).le) isOpen_box hlt
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
    have hyb : x + (ε / 2 * x i) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs, abs_mul, hi, mul_one, abs_of_pos (by linarith)]
      linarith
    have hyi : (x + (ε / 2 * x i) • EuclideanSpace.single i (1 : ℝ)) i = x i + ε / 2 * x i := by
      simp
    have hyK := interior_subset (hball hyb) i
    rw [hyi, abs_le] at hyK
    rcases (abs_eq zero_le_one).1 hi with h | h
    · rw [h] at hyK
      linarith [hyK.2]
    · rw [h] at hyK
      linarith [hyK.1]

theorem K3_line_bdd {x u : E 3} (hx : x ∈ K3) (hu : u ≠ 0) :
    BddAbove {t : ℝ | x + t • u ∈ K3} := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext j
    simp [h j]
  refine ⟨2 / |u i|, fun t ht => ?_⟩
  have h1 := abs_le.1 (mem_K3.1 ht i)
  have h2 := abs_le.1 (hx i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  have hpos : 0 < |u i| := abs_pos.2 hi
  rw [le_div_iff₀ hpos]
  rcases le_or_gt 0 t with ht0 | ht0
  · rcases le_or_gt 0 (u i) with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      nlinarith
    · rw [abs_of_neg hu0]
      nlinarith
  · nlinarith [abs_nonneg (u i)]

/-- Chord lemma: along a direction with no zero coordinate, a point strictly between two points of
the cube lies in the open cube. -/
theorem chord_K3 {x u : E 3} (hu : ∀ i, u i ≠ 0) {t1 t2 t3 : ℝ} (h12 : t1 < t2) (h23 : t2 < t3)
    (h1 : x + t1 • u ∈ K3) (h3 : x + t3 • u ∈ K3) (i : Fin 3) : |(x + t2 • u) i| < 1 := by
  have a1 := abs_le.1 (mem_K3.1 h1 i)
  have a3 := abs_le.1 (mem_K3.1 h3 i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at a1 a3 ⊢
  rw [abs_lt]
  rcases lt_or_gt_of_ne (hu i) with hneg | hpos
  · have e1 := mul_lt_mul_of_neg_right h12 hneg
    have e2 := mul_lt_mul_of_neg_right h23 hneg
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
  · have e1 := mul_lt_mul_of_pos_right h12 hpos
    have e2 := mul_lt_mul_of_pos_right h23 hpos
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]

theorem honest_K3_of_coords {u : E 3} (hu : ∀ i, u i ≠ 0) : HonestAdmissible K3 u := by
  have hu0 : u ≠ 0 := fun h => hu 0 (by rw [h]; rfl)
  refine ⟨hu0, fun x hx => encard_le_two_of_no_three ?_⟩
  have key : ∀ p q r : ℝ, p < q → q < r → x + p • u ∈ frontier K3 →
      x + q • u ∈ frontier K3 → x + r • u ∈ frontier K3 → False := by
    intro p q r hpq hqr hp hq hr
    obtain ⟨-, i, hi⟩ := mem_frontier_K3.1 hq
    have := chord_K3 hu hpq hqr (mem_frontier_K3.1 hp).1 (mem_frontier_K3.1 hr).1 i
    linarith
  rintro a ⟨ha', s1, rfl⟩ b ⟨hb', s2, rfl⟩ c ⟨hc', s3, rfl⟩ hab hac hbc
  exact false_of_three_reals (P := fun s => x + s • u ∈ frontier K3) key ha' hb' hc'
    (fun h => hab (by rw [h])) (fun h => hac (by rw [h])) (fun h => hbc (by rw [h]))

theorem coords_of_honest_K3 {u : E 3} (h : HonestAdmissible K3 u) (i : Fin 3) : u i ≠ 0 := by
  intro hui
  have hu0 := h.1
  have hM : 0 < |u 0| + |u 1| + |u 2| + 1 := by positivity
  have hsu : ∀ j, 1 / (|u 0| + |u 1| + |u 2| + 1) * |u j| ≤ 1 := by
    intro j
    rw [div_mul_eq_mul_div, one_mul, div_le_one hM]
    fin_cases j <;> simp <;> linarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]
  set s : ℝ := 1 / (|u 0| + |u 1| + |u 2| + 1) with hs_def
  have hs : 0 < s := by positivity
  have hmem : ∀ t : ℝ, |t| ≤ s → EuclideanSpace.single i (1 : ℝ) + t • u ∈ frontier K3 := by
    intro t ht
    rw [mem_frontier_K3]
    refine ⟨fun j => ?_, i, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj
        simp [hui]
      · simp only [hj, if_false, zero_add, abs_mul]
        calc |t| * |u j| ≤ s * |u j| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
          _ ≤ 1 := hsu j
    · simp [hui]
  have hp0 := hmem 0 (by simp [hs.le])
  have hS := h.2 (EuclideanSpace.single i (1 : ℝ)) (by simpa using hp0)
  refine false_of_three hS
    (a := EuclideanSpace.single i (1 : ℝ) + (0 : ℝ) • u)
    (b := EuclideanSpace.single i (1 : ℝ) + s • u)
    (c := EuclideanSpace.single i (1 : ℝ) + (-s) • u)
    ⟨hp0, 0, rfl⟩ ⟨hmem s (by rw [abs_of_pos hs]), s, rfl⟩
    ⟨hmem (-s) (by rw [abs_neg, abs_of_pos hs]), -s, rfl⟩ ?_ ?_ ?_
  · intro h'
    have := line_inj hu0 h'
    linarith
  · intro h'
    have := line_inj hu0 h'
    linarith
  · intro h'
    have := line_inj hu0 h'
    linarith

/-- On the cube, honest admissibility means exactly: no zero coordinate. -/
theorem honest_K3_iff {u : E 3} : HonestAdmissible K3 u ↔ ∀ i, u i ≠ 0 :=
  ⟨fun h => coords_of_honest_K3 h, honest_K3_of_coords⟩

theorem exists_pos_mem_K3 {x u : E 3} (hx : x ∈ K3) (h : ∀ i, |x i| = 1 → x i * u i ≤ 0) :
    ∃ s : ℝ, 0 < s ∧ x + s • u ∈ K3 := by
  have hev : ∀ i, ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), |x i + s * u i| ≤ 1 := by
    intro i
    by_cases hi : |x i| = 1
    · have hk := h i hi
      have hpos : (0 : ℝ) < 2 / (|u i| + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
      obtain ⟨hs0, hs1⟩ := hs
      have hsu : s * |u i| ≤ 2 := by
        rw [lt_div_iff₀ (by positivity)] at hs1
        nlinarith [abs_nonneg (u i)]
      rcases (abs_eq zero_le_one).1 hi with h1 | h1
      · rw [h1] at hk ⊢
        have hu0 : u i ≤ 0 := by linarith
        rw [abs_of_nonpos hu0] at hsu
        rw [abs_le]
        constructor <;> nlinarith
      · rw [h1] at hk ⊢
        have hu0 : 0 ≤ u i := by linarith
        rw [abs_of_nonneg hu0] at hsu
        rw [abs_le]
        constructor <;> nlinarith
    · have hlt : |x i| < 1 := lt_of_le_of_ne (mem_K3.1 hx i) hi
      have hc : ContinuousAt (fun s : ℝ => |x i + s * u i|) 0 := by fun_prop
      have := hc.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simpa using hlt)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs => hs.le
  obtain ⟨s, hs, hs0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨s, hs0, fun i => ?_⟩
  simpa [PiLp.add_apply, PiLp.smul_apply] using hs i

theorem not_alone_of_pos {x u : E 3} (hx : x ∈ K3) (hu : u ≠ 0) {s : ℝ} (hs0 : 0 < s)
    (hs : x + s • u ∈ K3) : ¬ Alone K3 u x := by
  intro hal
  obtain ⟨t, hst, hfr⟩ := exists_frontier_ge isClosed_K3 hs (K3_line_bdd hx hu)
  have h := hal _ hfr ⟨t, rfl⟩
  have h0 : t • u = 0 := by simpa using h
  rcases smul_eq_zero.1 h0 with h1 | h1
  · linarith
  · exact hu h1

/-- Shadow points of the cube: for `x ∈ K3` and `u ≠ 0` (no admissibility assumed), `x` is alone on
its `u`-line iff some coordinate with `|x i| = 1` has `0 < x i * u i` and some coordinate with
`|x j| = 1` has `x j * u j < 0`. -/
theorem alone_K3_iff {x u : E 3} (hx : x ∈ K3) (hu : u ≠ 0) :
    Alone K3 u x ↔ (∃ i, |x i| = 1 ∧ 0 < x i * u i) ∧ (∃ j, |x j| = 1 ∧ x j * u j < 0) := by
  constructor
  · intro hal
    constructor
    · by_contra hne
      push Not at hne
      obtain ⟨s, hs0, hs⟩ := exists_pos_mem_K3 hx hne
      exact not_alone_of_pos hx hu hs0 hs hal
    · by_contra hne
      push Not at hne
      have hne' : ∀ j, |x j| = 1 → x j * (-u) j ≤ 0 := by
        intro j hj
        have := hne j hj
        rw [PiLp.neg_apply]
        linarith
      obtain ⟨s, hs0, hs⟩ := exists_pos_mem_K3 hx hne'
      exact not_alone_of_pos hx (neg_ne_zero.2 hu) hs0 hs (alone_neg.2 hal)
  · rintro ⟨⟨i, hi, hpi⟩, ⟨j, hj, hnj⟩⟩ z hz hzt
    obtain ⟨t, rfl⟩ := hzt
    have hzK := (mem_frontier_K3.1 hz).1
    have ai := abs_le.1 (mem_K3.1 hzK i)
    have aj := abs_le.1 (mem_K3.1 hzK j)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ai aj
    have ht1 : t ≤ 0 := by
      rcases (abs_eq zero_le_one).1 hi with h | h <;> rw [h] at hpi ai <;> nlinarith
    have ht2 : 0 ≤ t := by
      rcases (abs_eq zero_le_one).1 hj with h | h <;> rw [h] at hnj aj <;> nlinarith
    have : t = 0 := le_antisymm ht1 ht2
    rw [this, zero_smul, add_zero]

/-! ## Part 3. Theorem A: five directions suffice -/

/-- `a = (1, 1, -2)`. -/
def va : E 3 := !₂[1, 1, -2]
/-- `b = (1, -2, 1)`. -/
def vb : E 3 := !₂[1, -2, 1]
/-- `c = (2, -1, -1)`. -/
def vc : E 3 := !₂[2, -1, -1]
/-- `w = (1, 1, 1)`. -/
def vw : E 3 := !₂[1, 1, 1]

@[simp] theorem va0 : va 0 = 1 := by simp [va]
@[simp] theorem va1 : va 1 = 1 := by simp [va]
@[simp] theorem va2 : va 2 = -2 := by simp [va]
@[simp] theorem vb0 : vb 0 = 1 := by simp [vb]
@[simp] theorem vb1 : vb 1 = -2 := by simp [vb]
@[simp] theorem vb2 : vb 2 = 1 := by simp [vb]
@[simp] theorem vc0 : vc 0 = 2 := by simp [vc]
@[simp] theorem vc1 : vc 1 = -1 := by simp [vc]
@[simp] theorem vc2 : vc 2 = -1 := by simp [vc]
@[simp] theorem vw0 : vw 0 = 1 := by simp [vw]
@[simp] theorem vw1 : vw 1 = 1 := by simp [vw]
@[simp] theorem vw2 : vw 2 = 1 := by simp [vw]

theorem honest_va : HonestAdmissible K3 va := honest_K3_of_coords (by intro j; fin_cases j <;> simp)
theorem honest_vb : HonestAdmissible K3 vb := honest_K3_of_coords (by intro j; fin_cases j <;> simp)
theorem honest_vc : HonestAdmissible K3 vc := honest_K3_of_coords (by intro j; fin_cases j <;> simp)
theorem honest_vw : HonestAdmissible K3 vw := honest_K3_of_coords (by intro j; fin_cases j <;> simp)

/-- The five directions `a, b, c, a, w` (`a` is used twice). Step `k` of a chain goes along
`dirs5 k`, so `dirs5 0 = a` is applied first: `F = θ_w ∘ θ_a ∘ θ_c ∘ θ_b ∘ θ_a`. -/
def dirs5 : Fin 5 → E 3 := ![va, vb, vc, va, vw]

/-- Theorem A, admissibility: each of the five directions `dirs5 i` is honestly admissible for the
cube (so also `Admissible`, by `HonestAdmissible.admissible`). -/
theorem honest_dirs5 : ∀ i, HonestAdmissible K3 (dirs5 i) := by
  intro i
  fin_cases i
  exacts [honest_va, honest_vb, honest_vc, honest_va, honest_vw]

theorem coord_pos {v c : ℝ} (h : |v| = 1) (hp : 0 < v * c) (hc : 0 < c) : v = 1 := by
  rcases (abs_eq zero_le_one).1 h with h' | h'
  · exact h'
  · rw [h'] at hp
    linarith

theorem coord_pos' {v c : ℝ} (h : |v| = 1) (hp : 0 < v * c) (hc : c < 0) : v = -1 := by
  rcases (abs_eq zero_le_one).1 h with h' | h'
  · rw [h'] at hp
    linarith
  · exact h'

theorem coord_neg {v c : ℝ} (h : |v| = 1) (hp : v * c < 0) (hc : 0 < c) : v = -1 := by
  rcases (abs_eq zero_le_one).1 h with h' | h'
  · rw [h'] at hp
    linarith
  · exact h'

theorem coord_neg' {v c : ℝ} (h : |v| = 1) (hp : v * c < 0) (hc : c < 0) : v = 1 := by
  rcases (abs_eq zero_le_one).1 h with h' | h'
  · exact h'
  · rw [h'] at hp
    linarith

theorem va_ne : va ≠ 0 := honest_va.1
theorem vb_ne : vb ≠ 0 := honest_vb.1
theorem vc_ne : vc ≠ 0 := honest_vc.1
theorem vw_ne : vw ≠ 0 := honest_vw.1

/-- A point of the cube alone on both its `b`-line and its `c`-line lies on one of the two edges
`(1, 1, z)` and `(-1, -1, z)`. Only this direction is proved; it is all Theorem A needs. -/
theorem shadow_bc {x : E 3} (hx : x ∈ K3) (hb : Alone K3 vb x) (hc : Alone K3 vc x) :
    (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = -1 ∧ x 1 = -1) := by
  obtain ⟨⟨i, hi, hpi⟩, ⟨j, hj, hnj⟩⟩ := (alone_K3_iff hx vb_ne).1 hb
  obtain ⟨⟨k, hk, hpk⟩, ⟨l, hl, hnl⟩⟩ := (alone_K3_iff hx vc_ne).1 hc
  have Hi : x 0 = 1 ∨ x 1 = -1 ∨ x 2 = 1 := by
    fin_cases i
    · exact Or.inl (coord_pos hi hpi (by simp))
    · exact Or.inr (Or.inl (coord_pos' hi hpi (by simp)))
    · exact Or.inr (Or.inr (coord_pos hi hpi (by simp)))
  have Hj : x 0 = -1 ∨ x 1 = 1 ∨ x 2 = -1 := by
    fin_cases j
    · exact Or.inl (coord_neg hj hnj (by simp))
    · exact Or.inr (Or.inl (coord_neg' hj hnj (by simp)))
    · exact Or.inr (Or.inr (coord_neg hj hnj (by simp)))
  have Hk : x 0 = 1 ∨ x 1 = -1 ∨ x 2 = -1 := by
    fin_cases k
    · exact Or.inl (coord_pos hk hpk (by simp))
    · exact Or.inr (Or.inl (coord_pos' hk hpk (by simp)))
    · exact Or.inr (Or.inr (coord_pos' hk hpk (by simp)))
  have Hl : x 0 = -1 ∨ x 1 = 1 ∨ x 2 = 1 := by
    fin_cases l
    · exact Or.inl (coord_neg hl hnl (by simp))
    · exact Or.inr (Or.inl (coord_neg' hl hnl (by simp)))
    · exact Or.inr (Or.inr (coord_neg' hl hnl (by simp)))
  rcases Hi with h1 | h1 | h1 <;> rcases Hj with h2 | h2 | h2 <;> rcases Hk with h3 | h3 | h3 <;>
    rcases Hl with h4 | h4 | h4 <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr ⟨by linarith, by linarith⟩

/-- Theorem A, explicit form: every `Theta`-chain `x 0 → x 1 → ⋯ → x 5` along
`dirs5 = ![a, b, c, a, w]` that starts on `∂K3` has `x 5 ≠ x 0`. With `honest_dirs5` and
`theta_existsUnique`, this says that `θ_w ∘ θ_a ∘ θ_c ∘ θ_b ∘ θ_a` has no fixed point on `∂K3`. -/
theorem no_closed_chain_dirs5 : ∀ x : Fin (5 + 1) → E 3, x 0 ∈ frontier K3 →
    (∀ i : Fin 5, Theta K3 (dirs5 i) (x i.castSucc) (x i.succ)) → x (Fin.last 5) ≠ x 0 := by
  intro x hx0 hx hcl
  have h0 : Theta K3 va (x 0) (x 1) := hx 0
  have h1 : Theta K3 vb (x 1) (x 2) := hx 1
  have h2 : Theta K3 vc (x 2) (x 3) := hx 2
  have h3 : Theta K3 va (x 3) (x 4) := hx 3
  have h4 : Theta K3 vw (x 4) (x 5) := hx 4
  have hcl' : x 5 = x 0 := hcl
  obtain ⟨t0, e0⟩ := h0.2.1
  obtain ⟨t1, e1⟩ := h1.2.1
  obtain ⟨t2, e2⟩ := h2.2.1
  obtain ⟨t3, e3⟩ := h3.2.1
  obtain ⟨t4, e4⟩ := h4.2.1
  -- Block step: the coordinate sum (inner product with `(1,1,1)`) kills `a, b, c`.
  have c : ∀ j : Fin 3, x 5 j =
      x 0 j + t0 * va j + t1 * vb j + t2 * vc j + t3 * va j + t4 * vw j := by
    intro j
    rw [e4, e3, e2, e1, e0]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  rw [hcl'] at c0 c1 c2
  simp only [va0, va1, va2, vb0, vb1, vb2, vc0, vc1, vc2, vw0, vw1, vw2] at c0 c1 c2
  have ht4 : t4 = 0 := by linarith
  have hx54 : x 5 = x 4 := by rw [e4, ht4, zero_smul, add_zero]
  have hx40 : x 4 = x 0 := hx54.symm.trans hcl'
  have hw : Alone K3 vw (x 0) := by
    have h4' := h4
    rw [hx54, hx40] at h4'
    exact (theta_self_iff.1 h4').2
  -- Conjugation step: the two `a`-steps give `x 3 = x 1`.
  have h3' : Theta K3 va (x 3) (x 0) := by
    rw [← hx40]
    exact h3
  have h31 : x 3 = x 1 := conj honest_va h0 h3' h2.1
  -- Basis step: `b, c` are independent, so the middle steps are degenerate.
  have d : ∀ j : Fin 3, x 3 j = x 1 j + t1 * vb j + t2 * vc j := by
    intro j
    rw [e2, e1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  rw [h31] at d0 d1 d2
  simp only [vb0, vb1, vb2, vc0, vc1, vc2] at d0 d1 d2
  have ht1 : t1 = 0 := by linarith
  have hx21 : x 2 = x 1 := by rw [e1, ht1, zero_smul, add_zero]
  have hb : Alone K3 vb (x 1) := by
    have h1' := h1
    rw [hx21] at h1'
    exact (theta_self_iff.1 h1').2
  have hc : Alone K3 vc (x 1) := by
    have h2' := h2
    rw [hx21, h31] at h2'
    exact (theta_self_iff.1 h2').2
  have hx1K : x 1 ∈ K3 := (mem_frontier_K3.1 h0.1).1
  have hx0K : x 0 ∈ K3 := (mem_frontier_K3.1 hx0).1
  have hs := shadow_bc hx1K hb hc
  -- The `w`-shadow at `x 0`: a coordinate `1` and a coordinate `-1`.
  obtain ⟨⟨i, hi, hpi⟩, ⟨j, hj, hnj⟩⟩ := (alone_K3_iff hx0K vw_ne).1 hw
  have Hw1 : x 0 0 = 1 ∨ x 0 1 = 1 ∨ x 0 2 = 1 := by
    fin_cases i
    · exact Or.inl (coord_pos hi hpi (by simp))
    · exact Or.inr (Or.inl (coord_pos hi hpi (by simp)))
    · exact Or.inr (Or.inr (coord_pos hi hpi (by simp)))
  have Hw2 : x 0 0 = -1 ∨ x 0 1 = -1 ∨ x 0 2 = -1 := by
    fin_cases j
    · exact Or.inl (coord_neg hj hnj (by simp))
    · exact Or.inr (Or.inl (coord_neg hj hnj (by simp)))
    · exact Or.inr (Or.inr (coord_neg hj hnj (by simp)))
  have f0 : x 1 0 = x 0 0 + t0 := by rw [e0]; simp
  have f1 : x 1 1 = x 0 1 + t0 := by rw [e0]; simp
  have f2 : x 1 2 = x 0 2 - 2 * t0 := by rw [e0]; simp; ring
  have b2 := abs_le.1 (mem_K3.1 hx1K 2)
  have ht0 : t0 = 0 := by
    rcases hs with ⟨s0, s1⟩ | ⟨s0, s1⟩ <;> rcases Hw1 with w | w | w <;>
      rcases Hw2 with v | v | v <;> linarith [b2.1, b2.2]
  have hx10 : x 1 = x 0 := by rw [e0, ht0, zero_smul, add_zero]
  -- The first `a`-step is degenerate too: `x 0` is alone on its `a`-line.
  have ha : Alone K3 va (x 0) := by
    have h0' := h0
    rw [hx10] at h0'
    exact (theta_self_iff.1 h0').2
  obtain ⟨⟨i', hi', hpi'⟩, ⟨j', hj', hnj'⟩⟩ := (alone_K3_iff hx0K va_ne).1 ha
  have Ha1 : x 0 0 = 1 ∨ x 0 1 = 1 ∨ x 0 2 = -1 := by
    fin_cases i'
    · exact Or.inl (coord_pos hi' hpi' (by simp))
    · exact Or.inr (Or.inl (coord_pos hi' hpi' (by simp)))
    · exact Or.inr (Or.inr (coord_pos' hi' hpi' (by simp)))
  have Ha2 : x 0 0 = -1 ∨ x 0 1 = -1 ∨ x 0 2 = 1 := by
    fin_cases j'
    · exact Or.inl (coord_neg hj' hnj' (by simp))
    · exact Or.inr (Or.inl (coord_neg hj' hnj' (by simp)))
    · exact Or.inr (Or.inr (coord_neg' hj' hnj' (by simp)))
  rw [hx10] at hs
  rcases hs with ⟨s0, s1⟩ | ⟨s0, s1⟩
  · rcases Ha2 with a | a | a <;> rcases Hw2 with v | v | v <;> linarith
  · rcases Ha1 with a | a | a <;> rcases Hw1 with w | w | w <;> linarith

/-- **Theorem A**, with the directions existentially quantified: there are `u : Fin 5 → E 3`,
each honestly admissible and `Admissible`, with no closed chain on the cube (`m = 5` is fixed).
The statement does not name the directions (the proof's witness is `dirs5`); the explicit claim is
`honest_dirs5` with `no_closed_chain_dirs5`. -/
theorem cube_five :
    ∃ u : Fin 5 → E 3, (∀ i, HonestAdmissible K3 (u i)) ∧ (∀ i, Admissible K3 (u i)) ∧
      ∀ x : Fin (5 + 1) → E 3, x 0 ∈ frontier K3 →
        (∀ i : Fin 5, Theta K3 (u i) (x i.castSucc) (x i.succ)) → x (Fin.last 5) ≠ x 0 :=
  ⟨dirs5, honest_dirs5, fun i => (honest_dirs5 i).admissible, no_closed_chain_dirs5⟩

/-- `main`'s conclusion for the cube with `HonestAdmissible` in place of `Admissible`. `m` and `u`
are existentially quantified (the proof's witness is `m = 5`, `u = dirs5`), so the statement does
not say that `m = 5`. `main`'s hypotheses on the body are not restated; `cube_main` proves them
for `K3`, except `2 ≤ 3`. -/
theorem cube_main_honest :
    ∃ (m : ℕ) (u : Fin m → E 3), 1 ≤ m ∧ (∀ i, HonestAdmissible K3 (u i)) ∧
      ∀ x : Fin (m + 1) → E 3, x 0 ∈ frontier K3 →
        (∀ i : Fin m, Theta K3 (u i) (x i.castSucc) (x i.succ)) → x (Fin.last m) ≠ x 0 :=
  ⟨5, dirs5, by norm_num, honest_dirs5, no_closed_chain_dirs5⟩

/-- `main` at `n = 3`, `K = K3`, with the hypotheses proved rather than assumed: the first four
conjuncts say that `K3` is convex, compact, with nonempty interior and symmetric (`main`'s
hypothesis `2 ≤ n`, here `2 ≤ 3`, is omitted); the last is `main`'s conclusion for `K3`, with `m`
existentially quantified as in `main` (the proof's witness is `m = 5`, `u = dirs5`). It uses the
statement's `Admissible`, which is vacuous (`admissible_iff_ne_zero`), so its conclusion already
follows from `cube_main_m1_loophole` with `m = 1`. On its own it does not certify Theorem A; the
honest forms are `honest_dirs5` with `no_closed_chain_dirs5`, `cube_five` and `cube_main_honest`. -/
theorem cube_main :
    Convex ℝ K3 ∧ IsCompact K3 ∧ (interior K3).Nonempty ∧ (∀ x ∈ K3, -x ∈ K3) ∧
    ∃ (m : ℕ) (u : Fin m → E 3), 1 ≤ m ∧ (∀ i, Admissible K3 (u i)) ∧
      ∀ x : Fin (m + 1) → E 3, x 0 ∈ frontier K3 →
        (∀ i : Fin m, Theta K3 (u i) (x i.castSucc) (x i.succ)) → x (Fin.last m) ≠ x 0 :=
  ⟨convex_K3, isCompact_K3, ⟨0, zero_mem_interior_K3⟩, neg_mem_K3, 5, dirs5, by norm_num,
    fun i => (honest_dirs5 i).admissible, no_closed_chain_dirs5⟩

/-! ## Part 4. Theorem B: three directions never suffice -/

/-- The vertex with sign pattern `q`: coordinate `j` is `1` if `q j`, else `-1`. As `vert` in
xor2k's (GitHub) `proofs/mo-388960.lean` (Left to Solve, PR 72960). -/
def vert (q : Fin 3 → Bool) : E 3 := WithLp.toLp 2 (fun j => if q j then 1 else -1)

/-- The sign pattern of a direction: `pat u j` is true iff `0 < u j`. -/
noncomputable def pat (u : E 3) : Fin 3 → Bool := fun j => decide (0 < u j)

theorem vert_apply (q : Fin 3 → Bool) (j : Fin 3) : vert q j = if q j then 1 else -1 := rfl

theorem abs_vert (q : Fin 3 → Bool) (j : Fin 3) : |vert q j| = 1 := by
  rw [vert_apply]
  split_ifs <;> simp

theorem vert_mem_frontier (q : Fin 3 → Bool) : vert q ∈ frontier K3 :=
  mem_frontier_K3.2 ⟨fun j => (abs_vert q j).le, 0, abs_vert q 0⟩

/-- If `u` has no zero coordinate and the sign pattern `q` is neither `pat u` nor its opposite,
the vertex `vert q` is alone on its `u`-line (informally: the `u`-line through it does not X-ray
it, that is, does not enter the open cube). -/
theorem alone_vert {u : E 3} (hu : ∀ i, u i ≠ 0) {q : Fin 3 → Bool} (h1 : q ≠ pat u)
    (h2 : q ≠ fun j => !(pat u j)) : Alone K3 u (vert q) := by
  have hu0 : u ≠ 0 := fun h => hu 0 (by rw [h]; rfl)
  have hvK := (mem_frontier_K3.1 (vert_mem_frontier q)).1
  rw [alone_K3_iff hvK hu0]
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ pat u j := by
    by_contra h
    push Not at h
    exact h1 (funext h)
  obtain ⟨k, hk⟩ : ∃ k, q k ≠ !(pat u k) := by
    by_contra h
    push Not at h
    exact h2 (funext h)
  refine ⟨⟨k, abs_vert q k, ?_⟩, ⟨j, abs_vert q j, ?_⟩⟩
  · rw [vert_apply]
    rcases lt_or_gt_of_ne (hu k) with hneg | hpos
    · have hq : q k = false := by
        cases hqk : q k
        · rfl
        · exfalso
          apply hk
          rw [hqk]
          simp [pat, not_lt.2 hneg.le]
      rw [hq]
      simp only [Bool.false_eq_true, if_false]
      linarith
    · have hq : q k = true := by
        cases hqk : q k
        · exfalso
          apply hk
          rw [hqk]
          simp [pat, hpos]
        · rfl
      rw [hq]
      simp only [if_true]
      linarith
  · rw [vert_apply]
    rcases lt_or_gt_of_ne (hu j) with hneg | hpos
    · have hq : q j = true := by
        cases hqj : q j
        · exfalso
          apply hj
          rw [hqj]
          simp [pat, not_lt.2 hneg.le]
        · rfl
      rw [hq]
      simp only [if_true]
      linarith
    · have hq : q j = false := by
        cases hqj : q j
        · rfl
        · exfalso
          apply hj
          rw [hqj]
          simp [pat, hpos]
      rw [hq]
      simp only [Bool.false_eq_true, if_false]
      linarith

/-- For `m ≤ 3` and any patterns `p i`, some sign pattern `q` is, for every `i`, neither `p i` nor
its opposite: `m` patterns and their opposites cover at most `2m ≤ 6` of the `8` patterns (the
counting step of Bîsceanu's vertex count). The proof follows the counting lemma `good` of xor2k
(GitHub) in `proofs/mo-388960.lean` (Left to Solve, PR 72960). -/
theorem exists_free_pattern {m : ℕ} (hm : m ≤ 3) (p : Fin m → Fin 3 → Bool) :
    ∃ q : Fin 3 → Bool, ∀ i, q ≠ p i ∧ q ≠ fun j => !(p i j) := by
  classical
  let B : Finset (Fin 3 → Bool) :=
    Finset.univ.image (fun z : Fin m × Bool => if z.2 then p z.1 else fun j => !(p z.1 j))
  have hB : B.card ≤ 6 := by
    refine (Finset.card_image_le).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hU : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by
    simp [Finset.card_univ]
  obtain ⟨q, -, hq⟩ : ∃ q ∈ (Finset.univ : Finset (Fin 3 → Bool)), q ∉ B := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun q hq => hc q hq : (Finset.univ : Finset (Fin 3 → Bool)) ⊆ B)
    omega
  refine ⟨q, fun i => ⟨fun h => hq ?_, fun h => hq ?_⟩⟩
  · exact Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, by simp [h]⟩
  · exact Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, by simp [h]⟩

/-- X-ray form, any `m`: for honestly admissible `u : Fin m → E 3` and a sign pattern `q` that is,
for every `i`, neither `pat (u i)` nor its opposite (informally: a vertex X-rayed by none of the
directions), a closed chain with `x 0 ∈ frontier K3` exists (in the proof, the constant chain at
`vert q`). -/
theorem closed_chain_of_unxrayed {m : ℕ} {u : Fin m → E 3}
    (hu : ∀ i, HonestAdmissible K3 (u i)) (q : Fin 3 → Bool)
    (hq : ∀ i, q ≠ pat (u i) ∧ q ≠ fun j => !(pat (u i) j)) :
    ∃ x : Fin (m + 1) → E 3, x 0 ∈ frontier K3 ∧
      (∀ i : Fin m, Theta K3 (u i) (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = x 0 :=
  ⟨fun _ => vert q, vert_mem_frontier q, fun i => theta_self_iff.2
    ⟨vert_mem_frontier q, alone_vert (honest_K3_iff.1 (hu i)) (hq i).1 (hq i).2⟩, rfl⟩

/-- **Theorem B.** For every `m ≤ 3` (`m = 0` included) and all honestly admissible
`u : Fin m → E 3`, a closed chain with `x 0 ∈ frontier K3` exists, so the composition of the `m`
chord maps has a fixed point on `∂K3`. -/
theorem cube_le_three {m : ℕ} (hm : m ≤ 3) (u : Fin m → E 3)
    (hu : ∀ i, HonestAdmissible K3 (u i)) :
    ∃ x : Fin (m + 1) → E 3, x 0 ∈ frontier K3 ∧
      (∀ i : Fin m, Theta K3 (u i) (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = x 0 := by
  obtain ⟨q, hq⟩ := exists_free_pattern hm (fun i => pat (u i))
  exact closed_chain_of_unxrayed hu q hq

/-- Theorem B at `m = 3`, negated form: there is no `u : Fin 3 → E 3` with every `u i` honestly
admissible and every chain that starts on `∂K3` open (`x 3 ≠ x 0`). -/
theorem cube_not_three : ¬ ∃ u : Fin 3 → E 3, (∀ i, HonestAdmissible K3 (u i)) ∧
    ∀ x : Fin (3 + 1) → E 3, x 0 ∈ frontier K3 →
      (∀ i : Fin 3, Theta K3 (u i) (x i.castSucc) (x i.succ)) → x (Fin.last 3) ≠ x 0 := by
  rintro ⟨u, hu, hno⟩
  obtain ⟨x, hx0, hx, hcl⟩ := cube_le_three le_rfl u hu
  exact hno x hx0 hx hcl

/-! ## Part 5. The loophole in the statement's `Admissible` -/

/-- The standard basis `e₀, e₁, e₂`. -/
noncomputable def stdBasis : Fin 3 → E 3 := fun i => EuclideanSpace.single i 1

/-- On the cube the statement's `Admissible` only says `u ≠ 0`. -/
theorem admissible_K3_iff (u : E 3) : Admissible K3 u ↔ u ≠ 0 :=
  admissible_iff_ne_zero convex_K3 u

theorem stdBasis_apply (i k : Fin 3) : stdBasis i k = if k = i then 1 else 0 := by
  simp [stdBasis]

theorem stdBasis_ne (i : Fin 3) : stdBasis i ≠ 0 := by
  intro h
  have := stdBasis_apply i i
  rw [h] at this
  simp at this

/-- A coordinate direction is not honestly admissible for the cube: its line through the centre of
another face runs inside that face. -/
theorem stdBasis_not_honest (i : Fin 3) : ¬ HonestAdmissible K3 (stdBasis i) := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := by
    fin_cases i
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  apply honest_K3_iff.1 h k
  rw [stdBasis_apply, if_neg hk]

/-- No point of the cube is alone on a coordinate line. -/
theorem not_alone_stdBasis {x : E 3} (hx : x ∈ K3) (i : Fin 3) :
    ¬ Alone K3 (stdBasis i) x := by
  intro hal
  obtain ⟨⟨a, ha, hpa⟩, ⟨b, hb, hnb⟩⟩ := (alone_K3_iff hx (stdBasis_ne i)).1 hal
  rw [stdBasis_apply] at hpa hnb
  split_ifs at hpa with ha0
  · split_ifs at hnb with hb0
    · subst ha0
      subst hb0
      linarith
    · simp at hnb
  · simp at hpa

/-- Under the statement's `Admissible`, the three coordinate directions (`m = 3`, directions named
explicitly) are `Admissible` and no chain along them that starts on `∂K3` closes, although no
coordinate direction is admissible in the question's sense (`stdBasis_not_honest`); in that sense
three directions never suffice (`cube_le_three`). -/
theorem cube_std_basis_loophole : (∀ i, Admissible K3 (stdBasis i)) ∧
    ∀ x : Fin (3 + 1) → E 3, x 0 ∈ frontier K3 →
      (∀ i : Fin 3, Theta K3 (stdBasis i) (x i.castSucc) (x i.succ)) → x (Fin.last 3) ≠ x 0 := by
  refine ⟨fun i => (admissible_K3_iff _).2 (stdBasis_ne i), fun x hx0 hx hcl => ?_⟩
  have hli : LinearIndependent ℝ stdBasis := EuclideanSpace.orthonormal_single.linearIndependent
  have hal := ((closed_chain_iff_of_linearIndependent (K := K3) hli (x 0)).1
    ⟨x, rfl, hx0, hx, hcl⟩).2 0
  exact not_alone_stdBasis (mem_frontier_K3.1 hx0).1 0 hal

/-- Under the statement's `Admissible`, one direction already gives `main`'s conclusion for the
cube: there is `u : Fin 1 → E 3` (the proof uses `e₀`) with `Admissible` and no closed chain. With
`1 ≤ 1` this witnesses the conclusion of `cube_main` at `m = 1`. In the question's sense no `m ≤ 3`
works (`cube_le_three`) and `m = 5` does (`honest_dirs5`, `no_closed_chain_dirs5`); `m = 4` is
excluded only by the parity argument on paper. -/
theorem cube_main_m1_loophole : ∃ u : Fin 1 → E 3, (∀ i, Admissible K3 (u i)) ∧
    ∀ x : Fin (1 + 1) → E 3, x 0 ∈ frontier K3 →
      (∀ i : Fin 1, Theta K3 (u i) (x i.castSucc) (x i.succ)) → x (Fin.last 1) ≠ x 0 := by
  refine ⟨fun _ => stdBasis 0, fun _ => (admissible_K3_iff _).2 (stdBasis_ne 0),
    fun x hx0 hx hcl => ?_⟩
  have h0 : Theta K3 (stdBasis 0) (x 0) (x 1) := hx 0
  have hcl' : x 1 = x 0 := hcl
  rw [hcl'] at h0
  exact not_alone_stdBasis (mem_frontier_K3.1 hx0).1 0 (theta_self_iff.1 h0).2

end CubeChord

#print axioms CubeChord.cube_main
#print axioms CubeChord.cube_main_honest
#print axioms CubeChord.cube_five
#print axioms CubeChord.cube_le_three
#print axioms CubeChord.cube_not_three
#print axioms CubeChord.theta_existsUnique
#print axioms CubeChord.conj
#print axioms CubeChord.block_last
#print axioms CubeChord.closed_chain_iff_of_linearIndependent
#print axioms CubeChord.closed_chain_of_span_ne_top
#print axioms CubeChord.honest_K3_iff
#print axioms CubeChord.admissible_iff_ne_zero
#print axioms CubeChord.cube_main_m1_loophole
#print axioms CubeChord.cube_std_basis_loophole
-- Further theorems cited in the theorem map (Theorem A explicit form, Theorem B pieces, the
-- shadow criterion, the encoding, the span and vacuity lemmas, the loophole lemmas).
#print axioms CubeChord.honest_dirs5
#print axioms CubeChord.no_closed_chain_dirs5
#print axioms CubeChord.closed_chain_of_unxrayed
#print axioms CubeChord.exists_free_pattern
#print axioms CubeChord.alone_vert
#print axioms CubeChord.alone_K3_iff
#print axioms CubeChord.shadow_bc
#print axioms CubeChord.theta_self_iff
#print axioms CubeChord.closed_chain_of_orthogonal
#print axioms CubeChord.HonestAdmissible.admissible
#print axioms CubeChord.mid_in_frontier
#print axioms CubeChord.admissible_K3_iff
#print axioms CubeChord.stdBasis_not_honest
#print axioms CubeChord.not_alone_stdBasis
