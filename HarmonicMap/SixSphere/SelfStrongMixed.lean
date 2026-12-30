module

public import HarmonicMap.SixSphere.SelfStrongSum
public import HarmonicMap.SixSphere.SelfStrongConstant
public import HarmonicMap.SixSphere.SelfStrongLinear
public import HarmonicMap.SixSphere.SelfStrongWeak
public import HarmonicMap.SixSphere.SelfStrongProjection
public import HarmonicMap.SixSphere.SelfStrongRotation
public import HarmonicMap.SixSphere.SelfStrongCross
import HarmonicMap.SixSphere.SelfMeanGradient
import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Calculus.Continuity
import Mathlib.Tactic.Ring

/-!
# The mixed term of the strong correction

III.2B.1, `main.tex` lines 10862–10883 and 10934–10988. Write the
strong direction as c on the source and T c on the target. In ambient
coordinates the factors r g₀ and r ωⱼ are τ and f respectively.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Formulas (AF) and (XY) before subtracting the cost. -/
theorem self_strong_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b c : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ))
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ho : ∀ ξ, ⟪T ξ, b⟫ = (0 : ℝ))
    (hn : ∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2) (d α Λ h K : ℝ) :
    let b₀ : ℝ := 0.10
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T c⟫ : ℝ)
    let D := fun ξ => gradInner (homExt u) (homExt v) ξ
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let E := fun ξ => (⟪u ξ, conformalField v c ξ⟫ : ℝ)
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    let Y := fun ξ => w ξ • b
    let Z := fun ξ => z ξ • b
    let U := fun ξ => f ξ • u ξ
    let C := fun _ : 𝔼 => T c
    let J := fun ξ => C ξ - U ξ
    let A := fun g => arrayColumn (d := 6) u g 0 b
    let V := fun ξ => v ξ - Y ξ + (-d) • u ξ + α • Z ξ
    let F := conformalField u a
    let H := reducedBilin (d := 6) 6 (hShift 6) u
    let B := shiftedJacobiBilin (hShift 6) u
    let S := fun ξ => -75 * d * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * f ξ * τ ξ)
    let X := fun ξ => 62.5 * (α * z ξ - w ξ) * y ξ * p ξ +
      2 * f ξ * y ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K - (3.5 + 7 * Λ) * α * z ξ) +
      2 * 0.10 * y ξ ^ 2 * (6.25 * k ξ * f ξ - f ξ * (3 * D ξ - dk ξ * τ ξ) - E ξ)
    Integrable (fun ξ : 𝕊 => S ξ) μ ∧ Integrable (fun ξ : 𝕊 => X ξ) μ ∧
      2 * (H V ((0.68 : ℝ) • T) J 0 + 0.10 * B (A v) (A J) + (α * Λ / 2.25) * B (A J) F) =
        (∫ ξ : 𝕊, S ξ ∂μ) + ∫ ξ : 𝕊, X ξ ∂μ := by
  intro b₀ z f k v dk τ p D y E w Y Z U C J A V F H B S X
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ := (self_trial_gradient a ha b₀).1
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul (contDiffOn_homExt_clm T)
  have ho' (ξ : 𝔼) : ⟪v ξ, b⟫ = (0 : ℝ) := by
    simp only [v, real_inner_smul_left, ho, mul_zero]
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := (self_mean_gradient a ha h K).1
  have hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ := hw.smul contDiffOn_const
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ :=
    (contDiffOn_homExt_inner_left c).smul hu.contDiffOn
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cf : Continuous (fun ξ : 𝕊 => f ξ) := continuous_subtype_val.inner continuous_const
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous (fun ξ : 𝕊 => y ξ) := cu.inner continuous_const
  have cp : Continuous (fun ξ : 𝕊 => p ξ) := cu.inner continuous_const
  have ct : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
  have cD : Continuous (fun ξ : 𝕊 => D ξ) :=
    (continuousOn_gradInner hu.contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cE : Continuous (fun ξ : 𝕊 => E ξ) :=
    cu.inner (continuous_sphere_restrict (contDiffOn_homExt_conformalField hv c).continuousOn)
  obtain ⟨iS, iX, he⟩ := self_strong_sum cz cf cy ct cp cD cE d α Λ h K
  refine ⟨iS, iX, Eq.trans ?_ he⟩
  have ha₁ : H V ((0.68 : ℝ) • T) J 0 + 0.10 * B (A v) (A J) + (α * Λ / 2.25) * B (A J) F =
      H V ((0.68 : ℝ) • T) C 0 -
        (H v 0 U 0 - H Y 0 U 0 + 0.68 * H 0 T U 0 - d * H u 0 U 0 + α * H Z 0 U 0) +
        0.10 * (B (A v) (A C) - B (A v) (A U)) - (α * Λ / 2.25) * B (A U) F :=
    self_strong_cross hu hharm hv hY hU a b (T c) T 0.68 d α 0.10 (α * Λ / 2.25)
  have hG : H V ((0.68 : ℝ) • T) C 0 =
      ∫ ξ : 𝕊, -37.5 * d * p ξ + 31.25 * (k ξ * τ ξ + (α * z ξ - w ξ) * y ξ) * p ξ ∂μ :=
    (self_strong_constant hu hharm a b c ha hc T hn ho b₀ 0.68 d α hw).2
  have hB : B (A v) (A C) =
      ∫ ξ : 𝕊, 6.25 * (k ξ * τ ξ * p ξ + y ξ ^ 2 * (k ξ * f ξ)) ∂μ := by
    refine (self_strong_rotation hu hharm _ b (T c) hb (ho c) hv ho').trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [v, real_inner_smul_right, self_strong_inner a c hc T hn,
      show hShift 6 = 6.25 by norm_num [hShift]]
    rfl
  obtain ⟨hu₀, hZ, hT'⟩ := self_strong_linear hu hharm a b c hc T
  obtain ⟨hw₀, hF⟩ := self_strong_weak hu hharm a b c ha hc h K
  obtain ⟨hR, hQ⟩ := self_strong_projection hu hharm a b c ha hb hc T hT ho b₀
  rw [ha₁, hG, hB]
  unfold H B A F Z Y U v f w k z
  rw [hR, hw₀, hT', hu₀, mul_zero, sub_zero, hZ, hQ, hF]

end HarmonicMap
