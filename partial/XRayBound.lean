/-
Part of Following the Light (https://github.com/metavert-io/following-the-light):
the X-ray bound of the partial answer to MathOverflow 389307, written up in docs/mo-389307.md.
MIT License © 2026 Metavert LLC, except the definitions `E` and `Theta`, copied verbatim from
Left to Solve's statements/mo-389307.lean (Apache License 2.0; see NOTICE).
If you use this file, please cite: Jon Radoff, Following the Light (2026), https://doi.org/10.5281/zenodo.24730791.
-/
import Mathlib

/-!
# The X-ray bound for chord maps (§5 of the note: Lemma 5.1 and Proposition 5.2)

For a closed convex set `K ⊆ ℝⁿ` and honestly admissible directions `u₀, …, u_{m-1}`: if no closed
`Theta`-chain starts on `∂K` (that is, `θ_{u_{m-1}} ∘ ⋯ ∘ θ_{u₀}` has no fixed point), then every
boundary point `p` is X-rayed along some `uᵢ`: the line `p + ℝ uᵢ` meets `interior K`. Hence, for
a convex body, the number of distinct lines `ℝ uᵢ` is at least the X-ray number `X(K)`; this count
is not formalized here.

`E` and `Theta` are copied verbatim from the Left to Solve statement `statements/mo-389307.lean`
(namespace `OMA.S_mo_389307`), whose header credits petepp2 (GitHub);
`HonestAdmissible`, `Alone`, `theta_self_iff`, `line_inj` and `false_of_three` are copied from
`CubeTheorem.lean`. Only the two theorems at the end are new.
-/

namespace OMA.S_mo_389307

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `θ_u(x) = y`. -/
def Theta {n : ℕ} (K : Set (E n)) (u x y : E n) : Prop :=
  y ∈ frontier K ∧ (∃ t : ℝ, y = x + t • u) ∧
    (y ≠ x ∨ ∀ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) → z = x)

end OMA.S_mo_389307

namespace CubeChord

open OMA.S_mo_389307

/-- Honest admissibility: at most two boundary points on each line, counted with `encard`. -/
def HonestAdmissible {n : ℕ} (K : Set (E n)) (u : E n) : Prop :=
  u ≠ 0 ∧ ∀ x ∈ frontier K, {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.encard ≤ 2

/-- `x` is the only boundary point of `K` on the line `x + ℝ u` (the degenerate case of `Theta`). -/
def Alone {n : ℕ} (K : Set (E n)) (u x : E n) : Prop :=
  ∀ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) → z = x

theorem theta_self_iff {n : ℕ} {K : Set (E n)} {u x : E n} :
    Theta K u x x ↔ x ∈ frontier K ∧ Alone K u x := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3.resolve_left (fun h => h rfl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ⟨0, by simp⟩, Or.inr h2⟩

theorem line_inj {n : ℕ} {x u : E n} (hu : u ≠ 0) {s t : ℝ} (h : x + s • u = x + t • u) :
    s = t :=
  smul_left_injective ℝ hu (add_left_cancel h)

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

/-- Lemma 5.1, the implication used: a boundary point whose `u`-line misses the interior of `K`
(not X-rayed along `u`) is alone on that line, so `θ_u` fixes it. -/
theorem alone_of_not_xrayed {n : ℕ} {K : Set (E n)} (hKc : Convex ℝ K) (hKcl : IsClosed K)
    {u p : E n} (hu : HonestAdmissible K u) (hp : p ∈ frontier K)
    (hx : ∀ t : ℝ, p + t • u ∉ interior K) : Alone K u p := by
  intro z hz hzt
  obtain ⟨t, ht⟩ := hzt
  by_contra hzp
  have hzK : z ∈ K := hKcl.frontier_subset hz
  have hpK : p ∈ K := hKcl.frontier_subset hp
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hzp
    rw [ht]
    simp
  have hwK : p + (t / 2) • u ∈ K := by
    have := hKc hpK hzK (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    rw [ht]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hwf : p + (t / 2) • u ∈ frontier K := by
    rw [hKcl.frontier_eq]
    exact ⟨hwK, hx (t / 2)⟩
  have hu0 := hu.1
  refine false_of_three (hu.2 p hp) (a := p + (0 : ℝ) • u) (b := p + (t / 2) • u)
    (c := p + t • u) ⟨by simpa using hp, 0, rfl⟩ ⟨hwf, t / 2, rfl⟩ ⟨ht ▸ hz, t, rfl⟩ ?_ ?_ ?_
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

/-- Proposition 5.2 (X-ray bound), its first sentence for boundary points: if no closed chain
starts on `∂K`, every boundary point is X-rayed along one of the directions. -/
theorem xrayed_of_no_closed_chain {n m : ℕ} {K : Set (E n)} (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {u : Fin m → E n} (hu : ∀ i, HonestAdmissible K (u i))
    (hno : ∀ x : Fin (m + 1) → E n, x 0 ∈ frontier K →
      (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) → x (Fin.last m) ≠ x 0) :
    ∀ p ∈ frontier K, ∃ i, ∃ t : ℝ, p + t • u i ∈ interior K := by
  intro p hp
  by_contra h
  push Not at h
  have hal : ∀ i, Alone K (u i) p := fun i => alone_of_not_xrayed hKc hKcl (hu i) hp (h i)
  exact hno (fun _ => p) hp (fun i => theta_self_iff.2 ⟨hp, hal i⟩) rfl

end CubeChord

#print axioms CubeChord.alone_of_not_xrayed
#print axioms CubeChord.xrayed_of_no_closed_chain
