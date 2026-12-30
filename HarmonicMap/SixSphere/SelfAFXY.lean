module

public import HarmonicMap.SixSphere.SelfStrongArray
public import HarmonicMap.SixSphere.SelfStrongMixed
import HarmonicMap.SixSphere.SelfMeanGradient
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The strong mean correction

III.2B.1, `main.tex` lines 10824–10883. Given the frame in (W7), start
at the corrected sum of (AE). The two contributions (AF) and (XY)
are written as whole-sphere integrals with the cost still explicit.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The corrected test is admissible and its form changes by (AF) and (XY) less its cost.
Here j is the strong vector in the source frame and T j is its target representative. -/
theorem self_af_xy {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (hT : T (e (Fin.last 6)) = 0) (hf : T.adjoint (f (Fin.last 6)) = 0)
    (hn : ∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2)
    (α : ℝ) (j : 𝔼) (hj : ⟪e (Fin.last 6), j⟫ = (0 : ℝ)) :
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let c : ℝ := 0.68
    let d : ℝ := 1.69
    let b₀ : ℝ := 0.10
    let m := Real.sqrt 1.1
    let Λ : ℝ := 5 - (9 / 4) * c / (1 + b₀ / 4)
    let β := α * Λ / (9 / 4 * m)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let Z := fun ξ => z ξ • b
    let V := arrayColumn (d := 6) u v 0 b
    let P₇ := arrayColumn (d := 6) u u 0 b
    let W := fun ξ => m • V ξ + (-d / m) • P₇ ξ + β • conformalField u a ξ
    let H := shiftedJacobiForm (hShift 6) u
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let μy := ∫ ξ : 𝕊, y ξ ∂μ
    let by₀ := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
    let vy := μy + 0.2 * by₀
    let h := 0.69 * by₀ - 3.5 * vy
    let K := 0.45 * by₀ + 1.5 * vy
    let w := fun ξ => h + q ξ * K
    let Y := fun ξ => w ξ • b
    let A' := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ - Y ξ) (c • T)
    let S' := (∑ i : Fin 6, H (A' (f i.castSucc))) + H W
    let g := fun ξ : 𝔼 => (⟪ξ, j⟫ : ℝ)
    let J := fun ξ => T j - g ξ • u ξ
    let J₇ := arrayColumn (d := 6) u J 0 b
    let A'' := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ - Y ξ - J ξ) (c • T)
    let W' := fun ξ => W ξ - m • J₇ ξ
    let S'' := (∑ i : Fin 6, H (A'' (f i.castSucc))) + H W'
    let cost := reducedTrace (d := 6) 6 (hShift 6) u J 0 + 0.10 * H J₇
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T j⟫ : ℝ)
    let D := fun ξ => gradInner (homExt u) (homExt v) ξ
    let E := fun ξ => (⟪u ξ, conformalField v j ξ⟫ : ℝ)
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let S := fun ξ => -75 * d * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * g ξ * τ ξ)
    let X := fun ξ => 62.5 * (α * z ξ - w ξ) * y ξ * p ξ +
      2 * g ξ * y ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K - (3.5 + 7 * Λ) * α * z ξ) +
      2 * 0.10 * y ξ ^ 2 * (6.25 * k ξ * g ξ - g ξ * (3 * D ξ - dk ξ * τ ξ) - E ξ)
    (∀ i : Fin 6, IsLinkVariation u (A'' (f i.castSucc))) ∧
      IsLinkVariation u W' ∧ 0 ≤ S'' ∧
      Integrable (fun ξ : 𝕊 => S ξ) μ ∧ Integrable (fun ξ : 𝕊 => X ξ) μ ∧
      S' - S'' = (∫ ξ : 𝕊, S ξ ∂μ) + (∫ ξ : 𝕊, X ξ ∂μ) - cost := by
  intro a b c d b₀ m Λ β z y k v Z V P₇ W H q μy by₀ vy h K w Y A' S' g J J₇
    A'' W' S'' cost τ p D E dk S X
  have hs := hu.toIsSmoothLink
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hb : ‖b‖ = 1 := f.norm_eq_one _
  have ho (ξ : 𝔼) : ⟪T ξ, b⟫ = (0 : ℝ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show T.adjoint b = 0 from hf,
      inner_zero_right]
  have hm : m ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1.1)).ne'
  have hm₂ : m ^ 2 - 1 = 0.10 := by
    unfold m
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.1)]
    norm_num
  have hβ : β * m = α * Λ / 2.25 := by
    unfold β
    field_simp
    ring
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ :=
    (self_trial_gradient a ha b₀).1.smul (contDiffOn_homExt_clm T)
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := (self_mean_gradient a ha h K).1
  have hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ := hw.smul contDiffOn_const
  let v' := fun ξ => v ξ - Y ξ
  have hv' : ContDiffOn ℝ ∞ (homExt v') {0}ᶜ := hv.sub hY
  have hJ : ContDiffOn ℝ ∞ (homExt J) {0}ᶜ :=
    contDiffOn_const.sub ((contDiffOn_homExt_inner_left j).smul hs.contDiffOn)
  have hV : arrayColumn (d := 6) u v' 0 b = V := by
    have he := arrayColumn_add_smul u v Y 0 0 (-1) b
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at he
    have hy : arrayColumn (d := 6) u Y 0 b = 0 := by
      funext ξ
      simp only [Y, arrayColumn, conformalField, map_zero, zero_apply, Pi.zero_apply,
        real_inner_smul_right, smul_smul, mul_comm (w ξ), sub_self, add_zero]
    simpa only [hy, Pi.zero_apply, sub_zero] using he
  let x := fun ξ => v' ξ + (-d) • u ξ + α • Z ξ
  let x' := fun ξ => v ξ + (-d) • u ξ + α • Z ξ - Y ξ
  have hx : x = x' := by
    funext ξ
    unfold x x' v'
    module
  let R := reducedBilin (d := 6) 6 (hShift 6) u
  let B := shiftedJacobiBilin (hShift 6) u
  let F := conformalField u a
  have hraw := self_strong_array hu hv' hJ f a T hf c d α m β hm
  dsimp only at hraw
  rw [hV, hm₂, hβ] at hraw
  obtain ⟨iS, iX, he⟩ := self_strong_mixed hs hu.harmonic a b j ha hb hj T hT ho hn d α Λ h K
  have hmix : 2 * (R x (c • T) J 0 + 0.10 * B V J₇ + (α * Λ / 2.25) * B J₇ F) =
      (∫ ξ : 𝕊, S ξ ∂μ) + ∫ ξ : 𝕊, X ξ ∂μ := he
  let A₀ := fun t : 𝔼 → 𝔼 => arrayColumn (d := 6) u t (c • T)
  let A₁ := fun t : 𝔼 → 𝔼 => A₀ (fun ξ => t ξ - J ξ)
  let S₀ := fun t => (∑ i : Fin 6, H (A₀ t (f i.castSucc))) + H W
  let S₁ := fun t => (∑ i : Fin 6, H (A₁ t (f i.castSucc))) + H W'
  change (∀ i : Fin 6, IsLinkVariation u (A₁ x (f i.castSucc))) ∧
    IsLinkVariation u W' ∧ 0 ≤ S₁ x ∧ S₀ x - S₁ x =
      2 * (R x (c • T) J 0 + 0.10 * B V J₇ + (α * Λ / 2.25) * B J₇ F) - cost at hraw
  rw [hmix, hx] at hraw
  exact ⟨hraw.1, hraw.2.1, hraw.2.2.1, iS, iX, hraw.2.2.2⟩

end HarmonicMap
