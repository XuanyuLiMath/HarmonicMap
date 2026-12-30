module

public import HarmonicMap.SixSphere.SelfG18J
public import HarmonicMap.SixSphere.SelfG18Decomposition
public import HarmonicMap.SixSphere.SelfG18Scalar
import HarmonicMap.SixSphere.EvenSums

/-!
# Refined joint estimate in a matched frame

III.1.26, `main.tex` lines 10141–10240. Both forms of (G18) use the
same reflected harmonics as the localized test.
-/

open Metric MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

local notation "μ" => sphereMeasure 𝔼

/-- The two versions of (G18), including the signs of the three masses. -/
theorem self_g_eighteen_frame {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
    (hw0 : (sixHarmonics u x).w < 0.066) :
    let D := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let n₀ := 3 / 16 * ‖b‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let A := 0.507 * D.s * v + 0.0315 * (D.s * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L := (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W
    0 ≤ n₀ ∧ 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ D.t * D.U = W ∧
      A + (0.55 + 2.41 * ℓ) * n₀ + L < 0.03460 * D.s ∧
      A + (0.103 + 0.451 * ℓ) * ‖b‖ ^ 2 + L < 0.03460 * D.s := by
  intro D ℓ v b n₀ n₁ n₂ W A L
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hx := (frame_weights hF hs0).1 (Fin.last 6)
  have hu' := hu.toIsSmoothLink
  obtain ⟨R, hr, he⟩ := self_axis_flip e (Fin.last 6)
  obtain ⟨S, hS, ha, hm⟩ := self_axis_pullback hr e
    (fun i => if Fin.last 6 = i then (-1 : ℝ) else 1) he
  obtain ⟨hM, hn₁, hn₂⟩ := self_g_eighteen_decomposition hu' e f he ha hS hm
  have hU : D.t * D.U = W := by
    rw [SixHarmonics.U, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [sixHarmonics_q (show 2 * i + 4 ≠ 1 by omega)]
    exact mul_div_cancel₀ _ ht0.ne'
  refine ⟨mul_nonneg (by norm_num) (sq_nonneg _), hn₁, hn₂, hU, ?_⟩
  have hj := self_g_eighteen_j hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw0
    he ha hS hm
  dsimp only at hj hM
  rw [hM] at hj
  have hr := (even_degree_identity (x := x) hu' hs0 ht).2.2.2.2
  have h := self_g_eighteen_scalar (div_pos ht0 hs0) hz'.le (spread_nonneg x) hx hl rfl hv hr hj
  unfold L
  rw [← hU]
  exact self_g_eighteen_unscale (B := ‖sphereAverage u‖ ^ 2) (M := n₁)
    (Q := degreeMass u 2) (W := D.U) hs0 ht0 hx (sq_nonneg ‖b‖) h

end HarmonicMap
