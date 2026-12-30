module

public import HarmonicMap.SixSphere.SelfWRFourCollect
public import HarmonicMap.SixSphere.SelfWRFourOdd
public import HarmonicMap.SixSphere.SelfWRFourEven
public import HarmonicMap.SixSphere.SelfWRFourPolynomial
import HarmonicMap.SixSphere.SelfWRFourProjection
import HarmonicMap.SixSphere.SelfWRSixProjection
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The six projected linear terms in (4B.2)

III.4B.6, `main.tex` lines 14445–14548. Apply the even and odd
projected estimates on the same signed height measure. The two
versions of the final weak quadratic remain available.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The linear part of (4B.2) on the three remainders. -/
theorem self_wr_four_projected (a : 𝔼) (ha : ‖a‖ = 1) (b v α Z : ℝ) (hα : α ^ 2 ≤ 0.10)
    {e η X : ℝ → ℝ} (he : ContinuousOn e (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1))
    (hx : ContinuousOn X (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 10 * v
    let R := selfWRSixR b Y
    let x := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - x t)
    let F := fun t => selfWRSixF b Y (x t)
    let A := fun t => selfWRSixA b Y (x t)
    let D := fun t => selfWRSixD b Y (x t)
    let U := fun t => selfWRU (x t)
    let C := fun t => selfWRFourC b Y (x t)
    let M := fun t => selfWRFourM b Y (x t)
    let G := fun t => selfWRFourG b Y (x t)
    let m := selfWRFourMoment b Y
    let l := α ^ 2
    let E := ∫ t, e t ^ 2 ∂ν
    let L := ∫ t, η t ^ 2 ∂ν
    let N := ∫ t, X t ^ 2 ∂ν
    let u := ∫ t, x t * r t * U t * η t ∂ν
    let J := ∫ t, x t * (r t * M t - m) ∂ν
    let K := ∫ t, t * (r t * M t - m) * X t ∂ν
    let w := ∫ t, t * G t * e t ∂ν
    let c := ∫ t, x t * C t * η t ∂ν
    let d := ∫ t, x t * (2 * C t * F t - D t) ∂ν
    let z₀ := ∫ t, t * r t * A t * e t ∂ν
    let ξ := v - 0.2 * b
    let Q := 18 * (ξ + b / 2) ^ 2 - 7.5 * ξ ^ 2 - 3.90 * b ^ 2
    let T := min (88 * v ^ 2) (70 * v ^ 2 - Q)
    (∫ t, t * e t ∂ν) = 0 → (∫ t, t * X t ∂ν) = 0 →
    (∫ t, η t ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 →
    -0.31 * l * R - l * T - 1.5 * L - 3.6 * R * E - 11 * N -
      (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤
      l * d + 2 * l * c + 2 * α * w + 2 * α * (K + Z * J) + 2 * Z * (α * u - z₀) := by
  intro ν Y R x r F A D U C M G m l E L N u J K w c d z₀ ξ Q T h₁ h₂ h₃ h₄
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hA, hM, hJ⟩ := self_wr_four_odd a ha b v
  obtain ⟨hU, hC⟩ := self_wr_four_even a ha b v
  obtain ⟨hd, hG⟩ := self_wr_four_polynomial a ha b v
  have ca : Continuous A := by unfold A selfWRSixA x; fun_prop
  have cf : Continuous F := by unfold F selfWRSixF x; fun_prop
  have cd : Continuous D := by unfold D selfWRSixD x; fun_prop
  have cu : Continuous U := by unfold U selfWRU x; fun_prop
  have cc : Continuous C := by unfold C selfWRFourC selfWRFourB x; fun_prop
  have cm : Continuous M := (cu.mul cf).sub ca
  have cg : Continuous G := (cc.mul cf).sub cd
  have cr : Continuous r := by unfold r x; fun_prop
  have ci : Continuous x := continuous_id.pow 2
  have hk : K = ∫ t, t * r t * M t * X t ∂ν := by
    have i₁ : Integrable (fun t => t * r t * M t * X t) ν :=
      self_pair_integrable a ha (by fun_prop)
    have i₂ : Integrable (fun t => t * X t) ν :=
      self_pair_integrable a ha (by fun_prop)
    calc
      _ = ∫ t, t * r t * M t * X t - m * (t * X t) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        ring
      _ = _ := by rw [integral_sub i₁ (i₂.const_mul m), integral_const_mul, h₂, mul_zero, sub_zero]
  refine self_wr_four_collect b v α Z E L N z₀ u J K w c d hE hL hN hα ?_ ?_ hJ ?_ ?_ ?_ hd
  · exact (self_wr_four_radius a ha ca.continuousOn he h₁).trans
      (mul_le_mul_of_nonneg_right hA hE)
  · exact (self_wr_six_projection a ha ((ci.mul cr).mul cu).continuousOn hη h₃ h₄).trans
      (mul_le_mul_of_nonneg_right hU hL)
  · rw [hk]
    exact (self_wr_four_radius a ha cm.continuousOn hx h₂).trans
      (mul_le_mul_of_nonneg_right hM hN)
  · exact (self_wr_four_projection a ha cg.continuousOn he h₁).trans
      (mul_le_mul_of_nonneg_right hG hE)
  · exact (self_wr_six_projection a ha (ci.mul cc).continuousOn hη h₃ h₄).trans
      (mul_le_mul_of_nonneg_right hC hL)

end HarmonicMap
