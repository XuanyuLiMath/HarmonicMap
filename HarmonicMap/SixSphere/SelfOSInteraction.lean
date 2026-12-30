module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three mixed terms of the first harmonic

III.5F.1–2 of `main.tex`. Split the even symmetric component
around its prescribed diagonal. The height square on
that diagonal has integral 1/7.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_interaction_young (M N : 𝕄) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ^ 2 ≤ a * b) :
    2 * c * (M * Nᵀ).trace ≤ a * ‖M‖ ^ 2 + b * ‖N‖ ^ 2 := by
  have hp : (M * Nᵀ).trace ^ 2 ≤ ‖M‖ ^ 2 * ‖N‖ ^ 2 := by
    rw [self_ak_pair, self_ak_frobenius, self_ak_frobenius]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin 6 × Fin 6 => M p.1 p.2) (fun p => N p.1 p.2)
    simp only [Fintype.sum_prod_type] at hc
    exact hc
  have hq := mul_le_mul h hp (sq_nonneg _) (mul_nonneg ha hb)
  have he := self_xo_young (mul_nonneg ha (sq_nonneg ‖M‖)) (mul_nonneg hb (sq_nonneg ‖N‖))
    (c := -(2 * c * (M * Nᵀ).trace)) (by linarith only [hq])
  linarith only [he]

private theorem os_interaction_constant {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L) :
    5.4 * R * L ≤ 0.7104 * (R + L) * (7 * 0.544 * Real.sqrt (R * L)) := by
  have hs := Real.sq_sqrt (mul_nonneg hr hl)
  have h : 2 * Real.sqrt (R * L) ≤ R + L :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by linarith only [hs, sq_nonneg (R - L)])
  linarith only [hs, mul_nonneg hr hl,
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (R * L))]

/-- Pointwise payment in (4G.1) for both first harmonic terms, including (5F.1). -/
theorem self_os_interaction (S N A D S₀ : 𝕄) (t : ℝ) {δ R L B : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hb : 0 < B) (hb' : B ≤ 4.52)
    (hd : δ ^ 2 ≤ B) (hd' : δ ^ 2 ≤ 5.4 * R * L) :
    2 * δ * t * ((S * Aᵀ).trace + (N * Dᵀ).trace) ≤
      B * (t ^ 2 / 4) * ‖S‖ ^ 2 + 1.55 * ‖N‖ ^ 2 + 0.7104 * (R + L) * ‖S‖ ^ 2 +
        4 * δ ^ 2 / B * ‖A - S₀‖ ^ 2 + 2.92 * t ^ 2 * ‖D‖ ^ 2 +
        7 * 0.544 * Real.sqrt (R * L) * t ^ 2 * ‖S₀‖ ^ 2 := by
  have h₁ := os_interaction_young S S₀ (c := δ * t)
    (show 0 ≤ 0.7104 * (R + L) by positivity)
    (show 0 ≤ 7 * 0.544 * Real.sqrt (R * L) * t ^ 2 by positivity) (by
      linarith only [mul_le_mul_of_nonneg_right (hd'.trans (os_interaction_constant hr hl))
        (sq_nonneg t)])
  have h₂ := os_interaction_young S (A - S₀) (c := δ * t)
    (show 0 ≤ B * (t ^ 2 / 4) by positivity)
    (show 0 ≤ 4 * δ ^ 2 / B by positivity) (by
      rw [← mul_div_assoc _ (4 * δ ^ 2) B, le_div_iff₀ hb]
      exact le_of_eq (by ring))
  rw [transpose_sub, Matrix.mul_sub, trace_sub] at h₂
  have h₃ := os_interaction_young N D (c := δ * t)
    (show (0 : ℝ) ≤ 1.55 by norm_num) (show 0 ≤ 2.92 * t ^ 2 by positivity) (by
      linarith only [mul_le_mul_of_nonneg_right (hd.trans hb') (sq_nonneg t), sq_nonneg t])
  linarith only [h₁, h₂, h₃]

end HarmonicMap
