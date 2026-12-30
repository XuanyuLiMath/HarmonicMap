module

public import HarmonicMap.SixSphere.SelfHBShift
public import HarmonicMap.SixSphere.SelfHDMean
public import HarmonicMap.SixSphere.SelfHJMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfSCProfiles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The shifted even mean with the quadratic interaction

III.5H.1 of `main.tex`. Restore the even mean densities in (SC3)
and retain the multiplier pairing of (6A.1) on the left. The two
losses on the right are written in the original coordinates of (XO).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hj_shift_add {L A B C W K D E F : ℝ} (I : ℝ)
    (h : L ≤ A + B + (C + (W + K)) - D - E - F) :
    L + I ≤ A + B + (C + (I + W + K)) - D - E - F := by linarith only [h]

/-- The even shift with the original retained residuals and the mixed angular density. -/
theorem self_hj_shift {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {d : ℝ} (hp : 0.01 ≤ d) (α q l R : ℝ) (T₀ : 𝕄) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
    let v := m + (0.2 : ℝ) • b
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let p := fun t => F t - P t
    let g := fun t => X t - (21 / 4 * t * s t) • b
    let Fs := fun t => ∫ η : 𝕋, J (u (Z t η)) ∂σ
    let Us := fun t => (2 : ℝ)⁻¹ • (Fs t + Fs (-t))
    let Db := fun t : ℝ => (1 - t ^ 2)⁻¹ - 1.45
    let ηs := fun t => Us t - (Db t • b + v)
    let Δ := ∫ t, (1 - t ^ 2) * ‖ηs t‖ ^ 2 ∂ν
    let fs := fun t => Us t - ((2.625 * t ^ 2 - 0.575) • b + v)
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let q₀ := fun t w => J (u (Z t w)) - w
    let d₀ := fun t w => J (conformalField u a (Z t w))
    let U₀ := fun t w => (1 / 2 : ℝ) • (q₀ t w + (1 : ℝ) • q₀ (-t) w)
    let U₁ := fun t w => (1 / 2 : ℝ) • (d₀ t w - (1 : ℝ) • d₀ (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U₀ t η k)
    let x' := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U₁ t η k)
    let Y₀ := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x t k)‖ ^ 2
    let Y₁ := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x' t k)‖ ^ 2
    let K := fun t => (26 + 5.28 * s t) * Y₀ t + 5.5 * Y₁ t
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let E := ∫ t, ‖g t‖ ^ 2 / s t ∂ν
    let M := ∫ t, ‖p t‖ ^ 2 ∂ν
    (α - d) * E + (2.2 - q - 15.25 * l * R) * M +
      14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) +
      (4.138 + selfFEValue d) * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ -
      0.065 * ‖j‖ ^ 2 +
      (∫ t, 2 * Real.sqrt (s t) *
        (∫ η : 𝕋, selfAKTheta T₀ η * ⟪F t, degreePart 5 2 (U₀ t) η⟫ ∂σ) ∂ν) ≤
      (∫ t, selfHDMean (U₀ t) (U₁ t) t ∂ν) + α * E +
      ((selfStrongTerms u e f).1 + ((∫ t, selfHDMixed (U₀ t) t T₀ ∂ν) + ∫ t, K t ∂ν)) -
      9.14 * ‖j‖ ^ 2 - (6 * Δ + (q + 15.25 * l * R) * (∫ t, ‖fs t‖ ^ 2 ∂ν)) -
      ((∫ t, (2 + 10 * s t) * ‖p t‖ ^ 2 ∂ν) + 12 * (∫ t, ‖U t‖ ^ 2 ∂ν)) := by
  intro B a ν s Z J m b V G N H F X C I Y D v P p g Fs Us Db ηs Δ fs j q₀ d₀ U₀ U₁ x x'
    Y₀ Y₁ K U T E M
  let W := fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
    0.14025 * s t ^ 3) * ⟪F t, Y t⟫
  let L := fun t => 2 * Real.sqrt (s t) *
    (∫ η : 𝕋, selfAKTheta T₀ η * ⟪F t, degreePart 5 2 (U₀ t) η⟫ ∂σ)
  let Q := fun t => selfHDMixed (U₀ t) t T₀
  obtain ⟨-, iq, he⟩ := self_hd_mean_even hu e f T₀
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hi : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  have iw : Integrable W ν := by
    obtain ⟨cF, -, cY, -⟩ := self_sc_profiles hu e f
    have cw : ContinuousOn (fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
        0.14025 * s t ^ 3)) (Icc (-1) 1) := by unfold s; fun_prop
    exact self_pair_integrable a ha (cw.mul (cF.inner (𝕜 := ℝ) cY))
  have eq : (∫ t, selfHDMixed (U₀ t) t T₀ ∂ν) = (∫ t, L t ∂ν) + ∫ t, W t ∂ν := by
    have h : (∫ t, L t ∂ν) = (∫ t, Q t ∂ν) - ∫ t, W t ∂ν := by
      rw [← integral_sub (show Integrable Q ν from iq) iw]
      apply integral_congr_ae
      filter_upwards [hi] with t ht
      exact eq_sub_iff_add_eq.mpr (he t ht).2.symm
    exact (eq_sub_iff_add_eq.mp h).symm
  have em : (∫ t, selfHDMean (U₀ t) (U₁ t) t ∂ν) =
      ∫ t, selfFEForm selfWRBc t ‖X t‖ ‖F t‖ ∂ν := by
    apply integral_congr_ae
    filter_upwards [hi] with t ht
    exact (he t ht).1
  have hf : Δ = (∫ t, s t * ‖F t - (m + ((s t)⁻¹ - 5 / 4) • b)‖ ^ 2 ∂ν) ∧
      (∫ t, ‖fs t‖ ^ 2 ∂ν) = M := self_hj_mean_even hu e f
  rw [eq, em, hf.1, hf.2]
  exact hj_shift_add (∫ t, L t ∂ν) (self_hb_shift hu e f hp α q l R)

end HarmonicMap
