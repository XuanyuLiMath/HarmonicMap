module

public import HarmonicMap.SixSphere.SelfTrialMatched
public import HarmonicMap.SixSphere.SelfTrialForms
public import HarmonicMap.SixSphere.SelfTrialLinear
public import HarmonicMap.SixSphere.SelfTrialProjection
public import HarmonicMap.SixSphere.SelfTrialHeight
public import HarmonicMap.SixSphere.SelfTrialAxial
public import HarmonicMap.SixSphere.SelfTrialCross
public import HarmonicMap.SixSphere.SelfTrialMixed
public import HarmonicMap.SixSphere.SelfTargetMoments
import HarmonicMap.Link.ArrayLinear
import HarmonicMap.Sphere.FirstMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Evaluation of the matched seven-column test

III.2A.4, `main.tex` lines 10735–10818. This is the ambient formula
before subtracting the comparison value. The target identity removes
the weighted axial current, using the same bases in every pairing.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem trial_seventh (a d α m G K J L : ℝ) (hm : m ≠ 0) (hm' : m ^ 2 = 1.1)
    (hJ : K = (1 + 0.10 / 4) * J + 0.10 / 4 * L) :
    let Λ : ℝ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
    let β := α * Λ / (9 / 4 * m)
    let V := d * (13.5 + 6 * Λ / 1.1)
    2 * α * (-5 * K + a * (2.25 * J) - d * (13.5 * (α / 7))) +
      β ^ 2 * (2.25 * G) + 2 * β * (m * (2.25 * K) - d / m * (6 * 2.25 * (α / 7))) =
      -α ^ 2 * (2 * V / 7 - Λ ^ 2 * G / (1.1 * 2.25)) -
        2 * α * (2.25 * a * 0.10 / (4 + 0.10) * L) := by
  intro Λ β V
  have h : 2 * β * (m * (2.25 * K) - d / m * (6 * 2.25 * (α / 7))) =
      2 * α * (Λ * K - d * (6 * Λ / 1.1) * (α / 7)) := by
    unfold β
    rw [← hm']
    field_simp
    ring
  have h' : β ^ 2 * (2.25 * G) = α ^ 2 * (Λ ^ 2 * G / (1.1 * 2.25)) := by
    unfold β
    rw [div_pow, mul_pow (9 / 4 : ℝ), hm']
    ring
  rw [h, h', hJ]
  unfold V Λ
  ring

/-- Evaluation of (2A.4) with the weak singular value as amplitude. -/
theorem self_trial_evaluated {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : ℝ)
    (hα : firstHarmonic u (e (Fin.last 6)) = α • f (Fin.last 6)) :
    ∃ T : 𝔼 →L[ℝ] 𝔼,
      (∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) ∧
      (∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc) ∧
      T (e (Fin.last 6)) = 0 ∧ T.adjoint (f (Fin.last 6)) = 0 ∧
      (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
      (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) ∧
      (∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2) ∧
      (∀ ξ, ⟪T ξ, f (Fin.last 6)⟫ = 0) ∧
      let e₇ := e (Fin.last 6)
      let a : ℝ := 0.68
      let d : ℝ := 1.69
      let m := Real.sqrt 1.1
      let Λ : ℝ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
      let β := α * Λ / (9 / 4 * m)
      let k := fun ξ : 𝔼 => 1 + 0.10 * ⟪ξ, e₇⟫ ^ 2
      let v := fun ξ => k ξ • T ξ
      let b := f (Fin.last 6)
      let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
      let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
      let V := arrayColumn (d := 6) u v 0 b
      let P := arrayColumn (d := 6) u u 0 b
      let F := conformalField u e₇
      let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
      let h := hShift 6
      let H := shiftedJacobiForm h u
      let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
      let z := fun ξ => (⟪ξ, e₇⟫ : ℝ)
      let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
      let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
      let G := ∫ ξ : 𝕊, ‖F ξ‖ ^ 2 ∂μ
      let E := linkEnergy u
      let R := currentPairing (d := 6) u (fun ξ => T ξ) T
      let D := fun ξ => 5.25 * k ξ ^ 2 - 4 * 0.10 * z ξ ^ 2 * k ξ +
        4 * 0.10 ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2)
      let Q := fun ξ => D ξ * τ ξ ^ 2 + k ξ ^ 2 * (‖T.adjoint (u ξ)‖ ^ 2 - R ξ)
      let J := fun ξ => (1 - z ξ ^ 2) * D ξ
      let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * z ξ ^ 2
      let Y := fun ξ => (⟪F ξ, b⟫ : ℝ)
      let L := fun ξ => 2 * (1 - z ξ ^ 2) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
        2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
      let c := d ^ 2 / 11
      let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
      let V₇ := d * (13.5 + 6 * Λ / 1.1)
      0 ≤ S ∧ S =
        ((∫ ξ : 𝕊, J ξ + 6 * k ξ ^ 2 ∂μ) + 5 * (∫ ξ : 𝕊, Q ξ ∂μ) +
          0.10 * ((∫ ξ : 𝕊, Q ξ ∂μ) + ∫ ξ : 𝕊, y ξ ^ 2 * (J ξ + 6 * k ξ ^ 2) ∂μ) +
          4.5 * a * (∫ ξ : 𝕊, k ξ * R ξ ∂μ)) +
        (12.5 * d ^ 2 + 225 / 16 * a ^ 2) -
        (C₀ * (E - 25 / 4) + 2.25 * a ^ 2 * G) -
        c * (∫ ξ : 𝕊, 3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2 ∂μ) -
        2 * d * ((∫ ξ : 𝕊, (37.5 * k ξ - 4 * dk ξ) * τ ξ ∂μ) +
          a * (13.5 * ∫ ξ : 𝕊, τ ξ ∂μ)) -
        α ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25) -
          ∫ ξ : 𝕊, (5 + 26.25 * z ξ ^ 2) * y ξ ^ 2 ∂μ) +
        2 * α * (5 * (∫ ξ : 𝕊, z ξ * (5.25 * k ξ + 2 * 0.10 * (1 - z ξ ^ 2)) *
          τ ξ * y ξ ∂μ) - 2.25 * a * 0.10 / (4 + 0.10) * ∫ ξ : 𝕊, z ξ * L ξ ∂μ) := by
  obtain ⟨T, ht, ht', he, hf, he', hf', hn, ho, htest⟩ := self_trial_matched hu e f α
  refine ⟨T, ht, ht', he, hf, he', hf', hn, ho, ?_⟩
  intro e₇ a d m Λ β k v b Z A V P F W h H S z τ y G E R D Q J dk Y L c C₀ V₇
  obtain ⟨-, -, hs, hS⟩ := htest
  refine ⟨hs, hS.trans ?_⟩
  have h₁ := hu.toIsSmoothLink
  have h₂ := hu.harmonic
  have ha : ‖e₇‖ = 1 := e.norm_eq_one _
  have hb : ‖b‖ = 1 := f.norm_eq_one _
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ := (self_trial_gradient e₇ ha 0.10).1
  obtain ⟨-, hr, hv⟩ := self_trial_forms h₁ h₂ e₇ b ha hb T he hn ho 0.10
  obtain ⟨htu, huz, htt, hF⟩ := self_trial_linear h₁ h₂ e f T he he'
  obtain ⟨hvu, hvt⟩ := self_trial_cross h₁ h₂ e₇ ha T he 0.10
  obtain ⟨htz, hvf, hpf⟩ := self_trial_axial h₁ h₂ e₇ b T k hk
  have hvz := self_trial_mixed h₁ h₂ e₇ b ha T he ho 0.10
  have hz := self_trial_height h₁ h₂ e₇ b ha hb
  have hp := self_trial_projection h₁ h₂ b hb
  have huu := reducedTrace_self h₁ h₂ 6 (hShift 6)
  have hzy : (∫ ξ : 𝕊, ⟪(ξ : 𝔼), e₇⟫ * ⟪u ξ, b⟫ ∂μ) = α / 7 := by
    rw [sphere_integral_inner_mul_inner hu.contDiffOn e₇ b, hα, real_inner_smul_left]
    change α * ⟪b, b⟫ / _ = _
    rw [real_inner_self_eq_norm_sq, hb]
    norm_num
  have hm : m ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1.1)).ne'
  have hm' : m ^ 2 = 1.1 := Real.sq_sqrt (by norm_num)
  have hx := trial_seventh a d α m G _ _ _ hm hm'
    (self_target_moments h₁ h₂ e₇ b ha T he 0.10).1
  dsimp only at hvz hz hp hx
  rw [hr, htt, huu, hz, hvt, hvu, htu, hvz, htz, huz, hv, hp, hF, hvf, hpf, hzy]
  rw [show hShift 6 = 25 / 4 by norm_num [hShift]]
  unfold C₀ c V₇ E
  linear_combination hx

end HarmonicMap
