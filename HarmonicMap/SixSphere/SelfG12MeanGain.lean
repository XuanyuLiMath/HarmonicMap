module

public import HarmonicMap.SixSphere.SelfZMean
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.EvenSums

/-!
# The diagonal mean cost for the six-axis comparison

III.1.20, `main.tex` lines 9128–9134. The weighted trace is nonnegative,
so the projection improvement from (PM) covers its contribution to
the mean pairing. Keep only the centered error.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_twelve_mean_error {s t E Q T J : ℝ} (hs : 0.932 < s) (ht : 0 < t)
    (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hT : T ≤ 0.00083)
    (hj : J ^ 2 ≤ t * E * (t * Q) * (T / 7)) :
    39.5 * √s * J ≤ 0.446 * s * t * √(E * Q) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hc : 39.5 ^ 2 * (T / 7) ≤ 0.446 ^ 2 * s := by linarith only [hT, hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (39.5 : ℝ), Real.sq_sqrt hs0.le, mul_pow, Real.sq_sqrt (mul_nonneg hE hQ)]
  linear_combination 39.5 ^ 2 * s * hj + s * t ^ 2 * E * Q * hc

private theorem g_twelve_mean_gain_scalar {s t E Q S T J : ℝ} (hs : 0.932 < s) (ht : 0 < t)
    (ht' : t < 1.8) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hT : T ≤ 0.00083)
    (hj : (J - √s * S * (t * E) / 7) ^ 2 ≤ t * E * (t * Q) * (T / 7)) :
    let p := 13.5 - 4 * t
    let R := 13.5 * (1 + 251 / 171) / 7
    t * (-0.446 * √(E * Q)) ≤
      0.4 * (2 * 1.58 * (37.5 * R * s * S * (t * E) / p - 31.25 * √s * J)) / s := by
  intro p R
  have hs0 : 0 < s := by linarith only [hs]
  have hp : 0 < p := by unfold p; linarith only [ht']
  have hp' : p ≤ 13.5 := by unfold p; linarith only [ht]
  have hg : 37.5 * R * s * S * (t * E) / 13.5 ≤ 37.5 * R * s * S * (t * E) / p :=
    div_le_div_of_nonneg_left (by unfold R; positivity) hp hp'
  have herr := g_twelve_mean_error hs ht hE hQ hT hj
  have hmain : (39.5 / 7) * s * S * (t * E) ≤
      1.264 * (37.5 * R * s * S * (t * E) / p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 1.264))
    have hc : 0 ≤ s * S * (t * E) := by positivity
    unfold R
    norm_num
    linarith only [hc]
  rw [le_div_iff₀ hs0]
  linear_combination hmain + herr + 39.5 / 7 * S * t * E * Real.sq_sqrt hs0.le

/-- The contribution of the selected diagonal trial to the mean cost. -/
theorem self_g_twelve_mean_gain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (U : TestCoeffs)
    (hS : 0 ≤ ∑ i, x i * U.p i) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.00083) :
    let D := sixHarmonics u x
    let v := sphereAverage u
    let p := 13.5 - 4 * D.t
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + 251 / 171) / 7
    let MZ := 2 * 1.58 * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    D.t * (-0.446 * √(D.eStar * (D.q 2 + D.U))) ≤ 0.4 * MZ / D.s := by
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
  unfold MZ
  rw [hb]
  exact g_twelve_mean_gain_scalar hs ht0 ht' he hQ hS hT hj

end HarmonicMap
