module

public import HarmonicMap.SixSphere.SelfLIWeight
public import HarmonicMap.SixSphere.SelfLIOperator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The four coefficient estimates of (EV4)

III.6B.1 and III.6C.2 of `main.tex`. Use the projection estimate in each
of the two input directions and its image under the fixed matrix.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Integrated trace and symmetric coefficients, before the trace and matrix factors. -/
theorem self_li_data (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽}
    (hf : ContinuousOn F (Icc (-1) 1)) (b v : 𝔽) (S : 𝕄) (hs : Sᵀ = S)
    (ht : S.trace = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let M := Real.sqrt (∫ t, ‖F t‖ ^ 2 ∂ν)
    let X := fun t => selfLIHB t * ⟪b, F t⟫
    let Y := fun t => selfLIHV t * ⟪v, F t⟫
    let U := fun t => selfLISB t * ⟪toEuclideanLin S b, F t⟫
    let V := fun t => selfLISV t * ⟪toEuclideanLin S v, F t⟫
    (∀ z : 𝔽, (∫ t, ⟪z, F t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪z, F t⟫ ∂ν) = 0) →
      Integrable X ν ∧ Integrable Y ν ∧ Integrable U ν ∧ Integrable V ν ∧
      |∫ t, X t ∂ν| ≤ 6.6 * (‖b‖ * M) ∧ |∫ t, Y t ∂ν| ≤ 36 * (‖v‖ * M) ∧
      |∫ t, U t ∂ν| ≤ 10.9 * (0.1203 * p * ‖b‖ * M) ∧
      |∫ t, V t ∂ν| ≤ 3.1 * (0.1203 * p * ‖v‖ * M) := by
  intro ν p M X Y U V ho
  obtain ⟨ix, hx⟩ := self_li_weight a ha hf b
    (-16.9921) 1090.8455 23.780825 (-0.406725) 283.05 (ho b).1 (ho b).2
  obtain ⟨iy, hy⟩ := self_li_weight a ha hf v
    37.6825 828.99925 (-84.56225) 0.2805 (-1625.625) (ho v).1 (ho v).2
  obtain ⟨iu, hu⟩ := self_li_weight a ha hf (toEuclideanLin S b)
    (-178.9921) 607.8455 (-300.219175) (-0.406725) 0
    (ho (toEuclideanLin S b)).1 (ho (toEuclideanLin S b)).2
  obtain ⟨iv, hv⟩ := self_li_weight a ha hf (toEuclideanLin S v)
    (-106.3175) 156.99925 (-84.56225) 0.2805 0
    (ho (toEuclideanLin S v)).1 (ho (toEuclideanLin S v)).2
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨ix, iy, iu, iv, hx.trans ?_, hy.trans ?_, hu.trans ?_, hv.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact mul_le_mul (by norm_num)
      (mul_le_mul_of_nonneg_right (self_li_operator S hs ht b) hM) (by positivity) (by norm_num)
  · exact mul_le_mul (by norm_num)
      (mul_le_mul_of_nonneg_right (self_li_operator S hs ht v) hM) (by positivity) (by norm_num)

end HarmonicMap
