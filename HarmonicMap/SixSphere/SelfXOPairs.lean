module

public import HarmonicMap.SixSphere.SelfXOProjectionPair
public import HarmonicMap.SixSphere.SelfXOBoundedPair
public import HarmonicMap.SixSphere.SelfXOPairSplit
public import HarmonicMap.SixSphere.SelfXOPairPrice
public import HarmonicMap.SixSphere.SelfXOCoefficients
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# The two weak errors in the low interaction

III.4D.2–3 of `main.tex`. Split off the strong quadratic
projection before Cauchy. The two orthogonalities in the even
profile and the first moment in the odd one yield the smaller
projected costs.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- All six pairings controlled by the two weak diagonal allowances. -/
theorem self_xo_pairs (a : 𝔼) (ha : ‖a‖ = 1)
    {U V : ℝ → 𝔽} (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    {e η : ℝ → ℝ} (he : ContinuousOn e (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1))
    (β Y : ℝ) {α : ℝ} (ha₀ : 0 ≤ α) (hl : α ^ 2 ≤ 0.10) (b v j : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := selfWRSixR β Y
    let K := 0.45 * β + 1.5 * (Y / 10)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    let ρ := 1 - 1.63 * α ^ 2
    let t := R / ρ
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let A := fun z => e z * (α * z * ⟪U z, j⟫ - w z * ⟪V z, j⟫)
    let B := fun z => η z * (α * z * ⟪V z, j⟫ - w z * ⟪U z, j⟫)
    R < ρ → (∫ z, z * e z ∂ν) = 0 → (∫ z, η z ∂ν) = 0 →
    (∫ z, (z ^ 2 - 1 / 7) * η z ∂ν) = 0 →
    0 ≤ 62.5 * (∫ z, A z ∂ν) + 62.5 * (∫ z, B z ∂ν) +
      13.6 * (1 - t) * (∫ z, e z ^ 2 ∂ν) + (7.324 - 2.17 * R) * (∫ z, η z ^ 2 ∂ν) +
      2.2 * χ * (∫ z, ‖g z‖ ^ 2 ∂ν) + 2.6 * χ * (∫ z, ‖V z‖ ^ 2 ∂ν) +
      0.30 * χ * ‖b‖ ^ 2 := by
  intro ν R K h w g ρ t χ A B hr hz h₀ hq
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have cw : ContinuousOn w (Icc (-1) 1) := by unfold w; fun_prop
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have hw (z : ℝ) (h₁ : z ∈ Icc (-1 : ℝ) 1) : |w z| ≤ 0.369 * Real.sqrt R :=
    (self_xo_coefficients β Y _ (sq_nonneg z)
      ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr h₁))).2.1
  have hx (z : ℝ) (h₁ : z ∈ Icc (-1 : ℝ) 1) : |z| ≤ 1 := abs_le.mpr h₁
  have cx : ContinuousOn (fun z : ℝ => z) (Icc (-1) 1) := continuousOn_id
  obtain ⟨hp, hp'⟩ := self_xo_projection_pair a ha β Y ⟪b, j⟫ ⟪v, j⟫ he hη hz h₀ hq
  have hA := self_xo_bounded_pair a ha he cx cg j zero_le_one hx
  have hC := self_xo_bounded_pair a ha he cw hv j (by positivity : 0 ≤ 0.369 * Real.sqrt R) hw
  have hD := self_xo_bounded_pair a ha hη cx hv j zero_le_one hx
  have hE := self_xo_bounded_pair a ha hη cw cg j (by positivity : 0 ≤ 0.369 * Real.sqrt R) hw
  have hB := hp.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b j) (by positivity))
  have hF := hp'.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b j) (by positivity))
  have hP := self_xo_pair_price ha₀ hl hR hr hA hB hC hD hE hF
  have h₁ : 0 ≤ ∫ z, e z ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ z, η z ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ ∫ z, ‖g z‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₄ : 0 ≤ ∫ z, ‖V z‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  dsimp only at hP
  rw [Real.sq_sqrt h₁, Real.sq_sqrt h₂, Real.sq_sqrt h₃, Real.sq_sqrt h₄] at hP
  obtain ⟨hX, hY⟩ := self_xo_pair_split a ha he hη cw hu hv b v j α
  unfold A B
  rw [hX, hY]
  exact hP

end HarmonicMap
