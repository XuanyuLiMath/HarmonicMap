module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.SixSphere.SelfWSeven
public import HarmonicMap.SixSphere.SelfAE
public import HarmonicMap.SixSphere.SelfAFXY
public import HarmonicMap.SixSphere.SelfJC
public import HarmonicMap.SixSphere.SelfAngularSplitBudget
public import HarmonicMap.SixSphere.SelfAxesMatched
public import HarmonicMap.SixSphere.SelfAdjacentMatched
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SelfTwoBThreeScalar
import HarmonicMap.SixSphere.SelfWSMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The original comparison in the given singular frame

III.4G.4 of `main.tex`. Recover (2B.3) with the same frame as the
weak and strong estimates. The mixed integral uses the two coordinates
of the weak moments in that frame.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The fixed-frame comparison, with the partial isometry used in the mixed term. -/
theorem self_ws_initial {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hα₀ : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hℓ : x (Fin.last 6) < 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044)
    (hz : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010) :
    ∃ T : 𝔼 →L[ℝ] 𝔼, T (e (Fin.last 6)) = 0 ∧
      (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
      let M₀ := 75 * Real.pi / 256
      let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
      let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
      let α₇ := α (Fin.last 6)
      let n := e (Fin.last 6)
      let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
      let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
      let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
      let m := π₀ (sphereAverage u)
      let b := π₀ B₀
      let v := m + (0.2 : ℝ) • b
      let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
      let h := 0.69 * β - 3.5 * (Y / 10)
      let K := 0.45 * β + 1.5 * (Y / 10)
      let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
      let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
      let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α₇ * z
      let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
      let w₀ := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
      let c := fun z => 62.5 * (α₇ * z - w z)
      let Zf := fun ξ : 𝔼 => (⟪ξ, n⟫ : ℝ)
      let τ := fun ξ => (⟪u ξ, T (G j)⟫ : ℝ)
      let kf := fun ξ => 1 + 0.10 * Zf ξ ^ 2
      let u₁ := fun ξ => kf ξ • T ξ
      let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * Zf ξ ^ 2
      let Wf := fun ξ => 6.25 * kf ξ * ⟪ξ, G j⟫ - ⟪ξ, G j⟫ *
        (3 * gradInner (homExt u) (homExt u₁) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
          ⟪u ξ, conformalField u₁ (G j) ξ⟫
      let Rf := fun ξ => 2 * 0.10 * w₀ ξ ^ 2 * Wf ξ
      let Af := fun ξ => c (Zf ξ) * w₀ ξ * τ ξ + 2 * ⟪ξ, G j⟫ * w₀ ξ * d (Zf ξ)
      let H₀ := 396203 / 5600 - 9226893 / 409600 * Real.pi
      (-H₀) + selfTrialDifference u e f α₇ + selfWeakCorrection u e f α₇ +
        (∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ) - 9.14 * ‖j‖ ^ 2 + (selfStrongTerms u e f).1 +
        (selfStrongTerms u e f).2 + selfSpreadCorrection u e f S₀ ≤ 0 := by
  let D := sixHarmonics u x
  have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs₀
  have ht₀ : D.t ≤ 0.388 * D.s := ((div_lt_iff₀ hs₀).mp hz).le
  have heq : D.B / D.s = D.z * D.eStar := by
    change D.B / D.s = D.t / D.s * (D.B / D.t)
    have ht' : 0 < D.t := sub_pos.mpr ht
    field_simp
  have hB : D.B ≤ 0.010 * D.s := ((div_lt_iff₀ hs₀).mp (heq.trans_lt hze)).le
  obtain ⟨T, ht₁, ht₂, hT, hf, he, he', hn, -, -, -, -, hD⟩ :=
    self_w_seven hu e f (α (Fin.last 6)) (hA _)
  refine ⟨T, hT, he, ?_⟩
  intro M₀ ρ₀ S₀ α₇ n B₀ π₀ β Y m b v G h K Λ w d j w₀ c Zf τ kf u₁ dk Wf Rf Af H₀
  obtain ⟨-, -, -, -, -, hAE⟩ := self_ae hu e f T ht₁ ht₂ hT hf α₇
  obtain ⟨hj, hnorm, -, -, -, hr⟩ :=
    self_adjacent_matched hu.toIsSmoothLink hu.harmonic e f T he hT
  obtain ⟨-, -, hs'', -, -, hxy⟩ := self_af_xy hu e f T hT hf hn α₇ _ hj
  have hc := self_jc hu.toIsSmoothLink hu.harmonic e f α x hA hA' hα₀ (self_axis_sq hF hA)
    h7 hs ht₀ hB (hx _) hℓ.le hv hv' hw T hf he' _ hj
  rw [hnorm] at hc
  have hk := (self_axes_matched hu.toIsSmoothLink hA).2.2.2.2
  have hi := self_two_b_three_scalar hD hAE hs'' hxy hc hr hk
  have hm : _ = ∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ := self_ws_mixed hu.toIsSmoothLink e f T α₇ j
  rw [← hm]
  exact le_trans hi.2 hi.1

end HarmonicMap
