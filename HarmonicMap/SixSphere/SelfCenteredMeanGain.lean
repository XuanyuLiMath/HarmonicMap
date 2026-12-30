module

public import HarmonicMap.SixSphere.SelfZMean
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.EvenSums

/-!
# The mean contribution of the centered diagonal trial

III.1.14, `main.tex` lines 7992–8004. The weighted trace is zero, so
only the error term of (PM) enters the mean adjustment. Together with
the two mixed axis terms it uses 3.48 of the mean coefficient.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The mixed terms from (PM) and the two signs of the diagonal variation. -/
theorem self_centered_mixed {e q U : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hU : 0 ≤ U) :
    1.08 * √(e * (q + U)) + 0.651 * √(e * q) ≤ 3.48 * e + 0.219 * (q + U) := by
  have h : √(e * q) ≤ √(e * (q + U)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) he)
  rw [Real.sqrt_mul he, Real.sqrt_mul he] at h ⊢
  linarith only [h, Real.sq_sqrt he, Real.sq_sqrt (add_nonneg hq hU),
    sq_nonneg (6.96 * √e - 1.731 * √(q + U)), add_nonneg hq hU]

private theorem centered_mean_error {s t E Q T J : ℝ} (hs : 0.932 < s) (ht : 0 < t)
    (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hT : T ≤ 0.00475)
    (hj : J ^ 2 ≤ t * E * (t * Q) * (T / 7)) :
    t * (-(1.08 * √(E * Q))) ≤ 0.4 * (2 * 1.6 * (0 - 31.25 * √s * J)) / s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hc : 1600 * (T / 7) ≤ 1.08 ^ 2 * s := by linarith only [hT, hs]
  have herr : 40 * √s * J ≤ 1.08 * s * t * √(E * Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow (40 : ℝ), Real.sq_sqrt hs0.le, mul_pow, Real.sq_sqrt (mul_nonneg hE hQ)]
    linear_combination 1600 * s * hj + s * t ^ 2 * E * Q * hc
  rw [le_div_iff₀ hs0]
  linear_combination herr

/-- The centered diagonal contribution of (MR) in the fourth comparison. -/
theorem self_centered_mean_gain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (U : TestCoeffs) (hS : ∑ i, x i * U.p i = 0) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.00475) :
    let D := sixHarmonics u x
    let v := sphereAverage u
    let p := 13.5 - 4 * D.t
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + 391 / 261) / 7
    let MZ := 2 * 1.6 * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    D.t * (-(1.08 * √(D.eStar * (D.q 2 + D.U)))) ≤ 0.4 * MZ / D.s := by
  intro D v p W S R MZ
  have hs0 : 0 < firstHarmonicMass u := by linarith only [hs]
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hb : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
  have hmass : (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) = D.t * (D.q 2 + D.U) := by
    have hU := (reducedScalar_relations hu x hs0 ht).2.1
    change _ = (linkEnergy u - 6) * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U)
    rw [mul_add, sixHarmonics_q (by norm_num), mul_div_cancel₀ _ (sub_pos.mpr ht).ne', hU,
      (evenPart_mean hu).2]
    ring
  have hQ : 0 ≤ D.q 2 + D.U := by
    apply (mul_nonneg_iff_of_pos_left ht0).mp
    rw [← hmass]
    exact integral_nonneg fun _ => sq_nonneg _
  have hj := self_z_mean hu hF hs0 U
  dsimp only at hj
  rw [hmass, show ‖sphereAverage u‖ ^ 2 = D.t * D.eStar from hb] at hj
  rw [hS, mul_zero, zero_mul, zero_div, sub_zero] at hj
  unfold MZ S
  rw [hS, mul_zero, zero_mul, zero_div]
  exact centered_mean_error hs ht0 he hQ hT hj

end HarmonicMap
