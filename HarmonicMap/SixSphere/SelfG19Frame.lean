module

public import HarmonicMap.SixSphere.SelfG19Trial
public import HarmonicMap.SixSphere.SelfG19Theta
public import HarmonicMap.SixSphere.SelfG19Reduction
public import HarmonicMap.SixSphere.SelfG17Zonal

/-!
# The final joint estimate in a matched frame

III.1.27, `main.tex` lines 10242–10411. Convert the quadratic
projection and zonal estimates to units of the first-harmonic mass.
-/

open Metric MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼

/-- The normalized inequality (G19) and its form in the original masses. -/
theorem self_g_nineteen_frame {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let D := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let n₀ := 3 / 16 * ‖b‖ ^ 2
    let Q := degreeMass u 2 / D.s
    let P := n₀ / D.s
    let B := ‖sphereAverage u‖ ^ 2 / D.s
    let W := D.z * D.U
    0.545 * v + 0.024 * ℓ + 6.45 * B + (0.50 + 2.17 * ℓ) * P +
      0.80 * (Q - P + W) < 0.03394 ∧
    0.545 * D.s * v + 0.024 * (D.s * ℓ) + 6.45 * ‖sphereAverage u‖ ^ 2 +
      (0.09375 + 0.406875 * ℓ) * ‖b‖ ^ 2 +
      0.80 * (degreeMass u 2 - n₀ + D.t * D.U) < 0.03394 * D.s := by
  intro D ℓ v b n₀ Q P B W
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz : 0 < D.z := div_pos ht0 hs0
  have hℓ : 0 ≤ ℓ := (frame_weights hF hs0).1 _
  have hu' := hu.toIsSmoothLink
  have hw₀ : D.w < 0.044 := by
    change D.w + 0.29 * v + 0.060 * ℓ < 0.044 at hw
    have hv₀ : 0 ≤ v := hv
    linarith only [hw, hv₀, hℓ]
  have hj := self_g_nineteen_trial hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw₀
  have heB : D.z * D.eStar = B := by
    change D.t / D.s * (D.B / D.t) = D.B / D.s
    field_simp
  have heQ : D.z * D.q 2 = Q := by
    change D.t / D.s * (degreeMass u 2 / D.t) = degreeMass u 2 / D.s
    field_simp
  have heZ : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    field_simp
  obtain ⟨hP, hQ⟩ := self_g_seventeen_zonal hu' e x hs0 ht
  have hp : P ≤ D.z * D.q 2 := (div_le_iff₀ hs0).mpr (by rw [mul_comm]; exact hP)
  have hq : D.z * D.q 2 ≤ 0.044 - 0.29 * v := by
    change D.w + 0.29 * v + 0.060 * ℓ < 0.044 at hw
    exact hQ.trans (by linarith only [hw, hℓ])
  have hθ : (0.247 + 0.70 * ℓ) * (D.z * D.q 2) - 0.105 * P ≤ D.θ * (D.z * D.q 2) := by
    rw [heQ]
    unfold Q P
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (self_g_nineteen_theta hu' hF hs0 ht h₆ hl hv') hs0.le
  have hB : 0 ≤ D.z * D.eStar := by
    rw [heB]
    exact div_nonneg (sq_nonneg _) hs0.le
  have hQ₀ : 0 ≤ D.z * D.q 2 := by
    rw [heQ]
    exact div_nonneg (degreeMass_nonneg _ _) hs0.le
  have hr := self_g_nineteen_reduction (U := D.U) hz hz'.le (spread_nonneg x) hd
    rfl hv hv' hℓ hl hB hze.le hQ₀ hq hp heZ hθ hj
  rw [heB, heQ] at hr
  refine ⟨hr, ?_⟩
  have h := mul_lt_mul_of_pos_right hr hs0
  change _ < 0.03394 * D.s
  unfold B P Q at h
  rw [show D.z = D.t / D.s from rfl] at h
  unfold n₀ at h ⊢
  convert h using 1
  field_simp
  ring

end HarmonicMap
