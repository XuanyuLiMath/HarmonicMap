module

public import HarmonicMap.SixSphere.SelfOCBlock
public import HarmonicMap.SixSphere.SelfHTExpansion
public import HarmonicMap.SixSphere.SelfBlockSum
public import HarmonicMap.SixSphere.SelfBlockLift
import HarmonicMap.SixSphere.SelfBlockEstimate
import HarmonicMap.SixSphere.SelfModeComplementBound
import HarmonicMap.SixSphere.SelfChainWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interaction of degrees two and three

III.5D.2 and III.5G.2 of `main.tex`. Lift both weights at once with
Parseval for the two normalized lowering projections.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem oc_block_outside {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {x y : Fin 3 → 𝓛} (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) p y)
    (w d e : ℝ) (hp : i + 1 < p) :
    selfBlockForm i p w d e x y = 0 := by
  have h := self_block_pair ha hx hy w d e
  rw [ite_eq_left rfl, self_block_absent a i p hx hp, self_mode_zero_left] at h
  exact h.symm

private theorem oc_mass (even : Bool) (x : Fin 3 → 𝓛) :
    let δ : ℝ := if even then 0.5 else 0
    0 ≤ selfBlockMass x - δ * ‖x 2‖ ^ 2 ∧ 0 ≤ selfBlockMass x + δ * ‖x 2‖ ^ 2 := by
  intro δ
  unfold selfBlockMass
  constructor <;> cases even <;> norm_num [δ] <;>
    linarith only [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]

private theorem oc_complement (even first : Bool) (u m h : ℝ) :
    (selfChainWeight 2 0 * |u - m|) ^ 2 = selfOCBlock even first 4 u m h := by
  rw [mul_pow, sq_abs, selfChainWeight, Real.sq_sqrt (by norm_num)]
  norm_num [selfOCBlock]

private theorem oc_one_block (even first : Bool) {a : 𝔽} {p : ℕ} (hp : p ≤ 3)
    {x : Fin 3 → 𝓛} (hx : selfBlockValid a 2 p x) (y : Fin 3 → 𝓛)
    (u m h : ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : selfOCBlock even first p u m h ≤ C) :
    let δ : ℝ := if even then 0.5 else 0
    |selfBlockForm 2 p (u - m) (m - h) (m + h) x y| ≤
      Real.sqrt C * Real.sqrt (selfBlockMass x - δ * ‖x 2‖ ^ 2) *
        Real.sqrt (selfBlockMass y + δ * ‖y 2‖ ^ 2) := by
  intro δ
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (oc_mass even x).1,
    Real.sq_sqrt (oc_mass even y).2, mul_assoc]
  refine (self_oc_block even first p hp u m h x y hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2).trans ?_
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (oc_mass even x).1 (oc_mass even y).2)

/-- Axis bound for the two-to-three pairing, including the two lowering masses. -/
theorem self_oc_bound {a : 𝔽} (ha : ‖a‖ = 1) (even first : Bool) (u m h : ℝ)
    {C : ℝ} (hC : ∀ p ≤ 4, selfOCBlock even first p u m h ≤ C)
    {b c : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 2)
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 3) :
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (b k))
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (c k))
    let δ : ℝ := if even then 0.5 else 0
    |selfModeInteraction ((u - m) • a) ((m - h) • a) ((m + h) • a) b c| ≤
      Real.sqrt C * Real.sqrt ((∑ k, ‖b k‖ ^ 2) - δ * ‖L‖ ^ 2) *
        Real.sqrt ((∑ k, ‖c k‖ ^ 2) + δ * ‖N‖ ^ 2) := by
  have hq : (selfChainWeight 2 0 * |u - m|) ^ 2 ≤ C :=
    (oc_complement even first u m h).trans_le (hC 4 le_rfl)
  have h₀ := (sq_nonneg _).trans hq
  have h₁ := Real.le_sqrt_of_sq_le hq
  obtain ⟨x, B, hx, hB, hBz, hBa, he, hm, hl⟩ :=
    self_ht_expansion ha (i := 1) (n := 5) (by decide) hb
  obtain ⟨y, D, hy, hD, hDz, hDa, he', hm', hl'⟩ :=
    self_ht_expansion ha (i := 2) (n := 5) (by decide) hc
  intro L N δ
  unfold L N
  rw [hm, hm', hl, hl', add_sub_right_comm, mul_sum, ← sum_sub_distrib,
    add_right_comm _ _ (δ * ∑ p ∈ range 5, ‖y p 2‖ ^ 2), mul_sum, ← sum_add_distrib,
    he, he', self_block_sum ha _ hx hy hB hBz hBa hD hDz hDa]
  refine self_block_estimate _ (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => (oc_mass even _).1)
    (fun _ _ => (oc_mass even _).2) ?_ ?_
  · intro p _
    rcases le_or_gt p 3 with hp | hp
    · exact oc_one_block even first hp (hx p) (y p) u m h h₀ (hC p (by omega))
    · rw [oc_block_outside ha (hx p) (hy p) _ _ _ hp, abs_zero]
      positivity
  · exact (self_mode_complement_bound ha hB hD hBz hDz (u - m) (m - h) (m + h)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))

end HarmonicMap
