module

public import HarmonicMap.SixSphere.SelfOCThreeBlock
public import HarmonicMap.SixSphere.SelfHTExpansion
public import HarmonicMap.SixSphere.SelfBlockSum
public import HarmonicMap.SixSphere.SelfBlockLift
import HarmonicMap.SixSphere.SelfBlockEstimate
import HarmonicMap.SixSphere.SelfModeComplementBound
import HarmonicMap.SixSphere.SelfChainWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The interaction of degrees one and two

III.5E.1 of `main.tex`. Use both outer masses in the transverse
expansion to retain the extra cost on the tangential quadratic.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem oc_input (x : ℕ → Fin 3 → 𝓛) (a b c : ℝ) :
    a * (((∑ p ∈ range 4, selfBlockMass (x p)) + c) - ∑ p ∈ range 4, ‖x p 2‖ ^ 2) +
        b * (∑ p ∈ range 4, ‖x p 2‖ ^ 2) =
      (∑ p ∈ range 4, (a * (‖x p 0‖ ^ 2 + ‖x p 1‖ ^ 2) + b * ‖x p 2‖ ^ 2)) + a * c := by
  simp only [selfBlockMass, sum_add_distrib, ← mul_sum]
  ring

private theorem oc_output (y : ℕ → Fin 3 → 𝓛) (a b d c : ℝ) :
    a * (∑ p ∈ range 4, ‖y p 0‖ ^ 2) +
      b * (((∑ p ∈ range 4, selfBlockMass (y p)) + c) - (∑ p ∈ range 4, ‖y p 0‖ ^ 2)
        - ∑ p ∈ range 4, ‖y p 2‖ ^ 2) + d * (∑ p ∈ range 4, ‖y p 2‖ ^ 2) =
      (∑ p ∈ range 4, (a * ‖y p 0‖ ^ 2 + b * ‖y p 1‖ ^ 2 + d * ‖y p 2‖ ^ 2)) + b * c := by
  simp only [selfBlockMass, sum_add_distrib, ← mul_sum]
  ring

private theorem oc_normalize {D C a b x : ℝ} (hd : 0 < D) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : D * x ^ 2 ≤ C * a * b) :
    |x| ≤ Real.sqrt (C / D) * Real.sqrt a * Real.sqrt b := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha, Real.sq_sqrt hb,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
  exact h

private theorem oc_other {u m h r C LA WY WN : ℝ} (hLA : 0 < LA) (hWY : 0 < WY)
    (hWN : 0 < WN) (hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN)
    (hC : 0 ≤ C) (ht : selfOCThreeBlock 3 r u m h ≤ C)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    selfChainWeight 1 0 * |u - m| * Real.sqrt x * Real.sqrt y ≤
      Real.sqrt (C / (WY * LA)) * Real.sqrt (LA * x) * Real.sqrt (WN * y) := by
  have se : (selfChainWeight 1 0 * |u - m|) ^ 2 = 5 / 24 * (u - m) ^ 2 := by
    rw [mul_pow, sq_abs, selfChainWeight, Real.sq_sqrt (by norm_num)]
    norm_num
  have h₁ : WY * (5 / 24 * (u - m) ^ 2) ≤ C * WN := by
    refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 5 / 24 * (u - m) ^ 2)).trans ?_
    norm_num [selfOCThreeBlock] at ht
    linarith only [mul_le_mul_of_nonneg_right ht hWN.le]
  refine (le_abs_self _).trans (oc_normalize (mul_pos hWY hLA) hC
    (by positivity) (by positivity) ?_)
  rw [mul_pow, mul_pow, se, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith only [mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ LA * x * y by positivity)]

private theorem oc_weighted {a : 𝔽} (ha : ‖a‖ = 1) (r u m h : ℝ)
    {C LA LH WA WN WY : ℝ} (hC : 0 ≤ C)
    (ht : ∀ p ≤ 3, selfOCThreeBlock p r u m h ≤ C)
    (hLA : 0 < LA) (hLH : 0 < LH) (hWA : 0 < WA) (hWN : 0 < WN) (hWY : 0 < WY)
    (hA : WY ≤ (1.29 - 0.35 * r ^ 2) * WA) (hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN)
    (hh : LA ≤ (1 + 0.60 * r ^ 2) * LH)
    (p : ℕ) {x y : Fin 3 → 𝓛} (hx : selfBlockValid a 1 p x) (hy : selfBlockValid a 2 p y) :
    |selfBlockForm 1 p (u - m) (m - h) (m + h) x y| ≤
      Real.sqrt (C / (WY * LA)) *
        Real.sqrt (LA * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + LH * ‖x 2‖ ^ 2) *
        Real.sqrt (WA * ‖y 0‖ ^ 2 + WN * ‖y 1‖ ^ 2 + WY * ‖y 2‖ ^ 2) := by
  rcases le_or_gt p 2 with hp | hp
  · have hx₁ : p ≠ 1 → x 1 = 0 := by
      intro hn
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact hx.2.2.2.1 (by omega)
      · exact hx.2.2.1 h'
    have hx₂ : p ≠ 0 → x 2 = 0 := fun h' => hx.2.2.2.2 (by omega)
    apply oc_normalize (mul_pos hWY hLA) hC (by positivity) (by positivity)
    refine (self_oc_three_block p hp r u m h x y hx₁ hx₂ hLA hLH hWA hWN hWY hA hN hh).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ht p (by omega))
      (by positivity)) (by positivity)
  · have h₀ := self_block_pair ha hx hy (u - m) (m - h) (m + h)
    rw [ite_eq_left rfl, self_block_absent a 1 p hx hp, self_mode_zero_left] at h₀
    rw [← h₀, abs_zero]
    positivity

/-- The weighted (TM) estimate for one direction in (OC3).
The complement keeps the full weight of the tangential output. -/
theorem self_oc_three_bound {a : 𝔽} (ha : ‖a‖ = 1) (r u m h : ℝ)
    {C LA LH WA WN WY : ℝ} (hC : 0 ≤ C)
    (ht : ∀ p ≤ 3, selfOCThreeBlock p r u m h ≤ C)
    (hLA : 0 < LA) (hLH : 0 < LH) (hWA : 0 < WA) (hWN : 0 < WN) (hWY : 0 < WY)
    (hA : WY ≤ (1.29 - 0.35 * r ^ 2) * WA) (hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN)
    (hh : LA ≤ (1 + 0.60 * r ^ 2) * LH)
    {b c : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 1)
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 2) :
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (b k))
    let A := (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (c k))
    let Y := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (c k))
    let X := LA * ((∑ k, ‖b k‖ ^ 2) - ‖L‖ ^ 2) + LH * ‖L‖ ^ 2
    let Z := WA * ‖A‖ ^ 2 + WN * ((∑ k, ‖c k‖ ^ 2) - ‖A‖ ^ 2 - ‖Y‖ ^ 2) + WY * ‖Y‖ ^ 2
    |selfModeInteraction ((u - m) • a) ((m - h) • a) ((m + h) • a) b c| ≤
      Real.sqrt (C / (WY * LA)) * Real.sqrt X * Real.sqrt Z := by
  intro L A Y X Z
  obtain ⟨x, B, hx, hB, hBz, hBa, he, hm, hl⟩ :=
    self_ht_expansion ha (i := 0) (n := 4) (by decide) hb
  obtain ⟨y, D, hy, hD, hDz, hDa, he', hm', hl', hr'⟩ :=
    self_ht_expansion_outer ha (i := 1) (n := 4) (by decide) hc
  have ix := (congrArg₂ (fun v w => LA * (v - w) + LH * w) hm hl).trans
    (oc_input x LA LH _)
  have iy := (congrArg₂ (fun z w : ℝ × ℝ => WA * w.1 + WN * (z.1 - w.1 - w.2) +
    WY * w.2) (congrArg (fun v => (v, (0 : ℝ))) hm')
    (congrArg₂ Prod.mk hr' hl')).trans (oc_output y WA WN WY _)
  have ie := (congrArg₂ (selfModeInteraction ((u - m) • a) ((m - h) • a) ((m + h) • a))
    he he').trans (self_block_sum ha _ hx hy hB hBz hBa hD hDz hDa _ _ _)
  refine (congrArg (fun v => |v|) ie).trans_le (le_trans ?_
    (le_of_eq (congrArg₂ (fun v w => Real.sqrt (C / (WY * LA)) * Real.sqrt v *
      Real.sqrt w) ix.symm iy.symm)))
  refine self_block_estimate _ (Real.sqrt_nonneg _)
    (mul_nonneg hLA.le (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg hWN.le (sum_nonneg fun _ _ => sq_nonneg _))
    (fun _ _ => by positivity) (fun _ _ => by positivity) ?_ ?_
  · exact fun p _ => oc_weighted ha r u m h hC ht hLA hLH hWA hWN hWY hA hN hh p (hx p) (hy p)
  · exact (self_mode_complement_bound ha hB hD hBz hDz (u - m) (m - h) (m + h)).trans
      (oc_other hLA hWY hWN hN hC (ht 3 le_rfl)
        (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

end HarmonicMap
