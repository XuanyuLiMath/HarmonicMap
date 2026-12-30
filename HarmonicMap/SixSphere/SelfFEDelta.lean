module

public import HarmonicMap.SixSphere.SelfFECollect
public import HarmonicMap.SixSphere.SelfZonalMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two changes in weighted mass

III.5C.1 of `main.tex`. In (ER), subtract the mass tail of the
projected profile. Only degree four contributes.
-/

public section

namespace HarmonicMap

private theorem fe_product : selfZonalA 4 * selfZonalD 4 = selfZonalC 2 * selfZonalC 3 := by
  have ha : 0 ≤ selfZonalA 4 * selfZonalD 4 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc : 0 ≤ selfZonalC 2 * selfZonalC 3 :=
    mul_nonneg (self_zonal_c_pos _).le (self_zonal_c_pos _).le
  apply (sq_eq_sq₀ ha hc).mp
  rw [mul_pow, mul_pow, self_zonal_a_sq, self_zonal_d_sq, self_zonal_c_sq, self_zonal_c_sq]
  norm_num

private theorem fe_change {F f : ℕ → ℝ} {b : ℝ} (h₂ : F 2 = Real.sqrt 3 / 4 * b)
    (hf : f 2 = 0) (h₄ : f 4 = F 4) :
    selfZonalH F 4 ^ 2 - selfZonalH f 4 ^ 2 =
      b ^ 2 / 44 - 2 * (Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3) * b * f 4 := by
  have hd : selfZonalD 4 ^ 2 = 4 / 33 := by rw [self_zonal_d_sq]; norm_num
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [selfZonalH, selfZonalH, show 4 - 2 = (2 : ℕ) by decide, hf, h₂, h₄,
    mul_zero, sub_zero, sub_sq, mul_pow (selfZonalD 4), mul_pow (Real.sqrt 3 / 4),
    div_pow, hr, hd, mul_assoc (Real.sqrt 3 / 4) (selfZonalC 2), ← fe_product]
  ring

/-- The exact low term and signed cross term of Δ in (5C.2). -/
theorem self_fe_delta {F f : ℕ → ℝ} {b S Δ : ℝ} (h₂ : F 2 = Real.sqrt 3 / 4 * b)
    (hf : f 2 = 0) (h : ∀ j, 4 ≤ j → f j = F j)
    (hΔ : HasSum (fun i => selfZonalH F (2 * i + 4) ^ 2) Δ)
    (hs : HasSum (fun i => selfZonalH f (2 * i + 4) ^ 2) S) :
    Δ = S + b ^ 2 / 44 - 2 * (Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3) * b * f 4 := by
  have hF := (hasSum_nat_add_iff' 1).mpr hΔ
  have hS := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hF hS
  have he : Δ - selfZonalH F 4 ^ 2 = S - selfZonalH f 4 ^ 2 := by
    refine hF.unique (hS.congr_fun fun i => ?_)
    rw [self_fe_difference h _ (by omega)]
  linarith only [he, fe_change h₂ hf (h 4 le_rfl)]

end HarmonicMap
