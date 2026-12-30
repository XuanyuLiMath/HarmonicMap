module

public import HarmonicMap.SixSphere.SelfHTBlock
public import HarmonicMap.SixSphere.SelfHTExpansion
public import HarmonicMap.SixSphere.SelfBlockSum
public import HarmonicMap.SixSphere.SelfBlockExpansion
public import HarmonicMap.SixSphere.SelfBlockLift
import HarmonicMap.SixSphere.SelfBlockEstimate
import HarmonicMap.SixSphere.SelfModeComplementBound
import HarmonicMap.SixSphere.SelfChainWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted lifting of the degree-three estimate

III.5B.3 of `main.tex`. The lowering discount is expressed through the
normalized degree-two contraction, independently of the chosen axis.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Stated once for its uses here and in `SelfOCBound`. -/
theorem self_ht_block_outside {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {x y : Fin 3 → 𝓛} (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) p y)
    (w d e : ℝ) (hp : i + 1 < p) :
    selfBlockForm i p w d e x y = 0 := by
  have h := self_block_pair ha hx hy w d e
  rw [ite_eq_left rfl, self_block_absent a i p hx hp, self_mode_zero_left] at h
  exact h.symm

private theorem ht_mass (x : Fin 3 → 𝓛) : 0 ≤ selfBlockMass x - 0.375 * ‖x 2‖ ^ 2 := by
  unfold selfBlockMass
  linarith only [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]

private theorem ht_complement (u m h : ℝ) :
    (selfChainWeight 3 0 * |u - m|) ^ 2 = selfHTBlock 5 u m h := by
  rw [mul_pow, sq_abs, selfChainWeight, Real.sq_sqrt (by norm_num)]
  norm_num [selfHTBlock]

private theorem ht_one_block {a : 𝔽} {p : ℕ} (hp : p ≤ 4)
    {x : Fin 3 → 𝓛} (hx : selfBlockValid a 3 p x) (y : Fin 3 → 𝓛)
    (u m h : ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : selfHTBlock p u m h ≤ C) :
    |selfBlockForm 3 p (u - m) (m - h) (m + h) x y| ≤
      Real.sqrt C * Real.sqrt (selfBlockMass x - 0.375 * ‖x 2‖ ^ 2) *
        Real.sqrt (selfBlockMass y) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (ht_mass x),
    Real.sq_sqrt (self_block_mass_nonneg y), mul_assoc]
  exact (self_ht_block p hp u m h x y hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2).trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (ht_mass x) (self_block_mass_nonneg y)))

/-- A uniform squared bound on the six transverse blocks controls the angular
interaction with the same discount on the lowering mass. -/
theorem self_ht_bound {a : 𝔽} (ha : ‖a‖ = 1) (u m h : ℝ)
    {C : ℝ} (hC : ∀ p ≤ 5, selfHTBlock p u m h ≤ C)
    {b c : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 3)
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 4) :
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (b k))
    |selfModeInteraction ((u - m) • a) ((m - h) • a) ((m + h) • a) b c| ≤
      Real.sqrt C * Real.sqrt ((∑ k, ‖b k‖ ^ 2) - 0.375 * ‖L‖ ^ 2) *
        Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
  have hq : (selfChainWeight 3 0 * |u - m|) ^ 2 ≤ C :=
    (ht_complement u m h).trans_le (hC 5 le_rfl)
  have h₀ := (sq_nonneg _).trans hq
  have h₁ := Real.le_sqrt_of_sq_le hq
  obtain ⟨x, B, hx, hB, hBz, hBa, he, hm, hl⟩ :=
    self_ht_expansion ha (i := 2) (n := 6) (by decide) hb
  obtain ⟨y, D, hy, hD, hDz, hDa, he', hm'⟩ :=
    self_block_expansion ha (i := 4) (n := 6) (by decide) hc
  dsimp only
  rw [hm, hm', hl, add_sub_right_comm, mul_sum, ← sum_sub_distrib, he, he',
    self_block_sum ha _ hx hy hB hBz hBa hD hDz hDa]
  refine self_block_estimate _ (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => ht_mass _)
    (fun _ _ => self_block_mass_nonneg _) ?_ ?_
  · intro p _
    rcases le_or_gt p 4 with hp | hp
    · exact ht_one_block hp (hx p) (y p) u m h h₀ (hC p (by omega))
    · rw [self_ht_block_outside ha (hx p) (hy p) _ _ _ hp, abs_zero]
      positivity
  · exact (self_mode_complement_bound ha hB hD hBz hDz (u - m) (m - h) (m + h)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))

end HarmonicMap
