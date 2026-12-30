module

public import HarmonicMap.SixSphere.SelfTrialArray
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Subtracting the weak mean rotation from the trial array

III.2B.1, `main.tex` lines 10832–10845 and 10855–10860. The rotation
vanishes in the seventh column. The correction to that column in (2A.4)
therefore cancels when the two traces are subtracted.
-/

open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Expand the unscaled trial pairing against an arbitrary smooth rotation. -/
theorem self_mean_array_cross {u v Z Y : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ)
    (hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ) (T : 𝔼 →L[ℝ] 𝔼) (a d α h : ℝ) :
    let K := reducedBilin (d := 6) 6 h u
    K (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T) Y 0 =
      K v 0 Y 0 + a * K 0 T Y 0 - d * K u 0 Y 0 + α * K Z 0 Y 0 := by
  intro K
  have h₀ : ContDiffOn ℝ ∞ (homExt (0 : 𝔼 → 𝔼)) {0}ᶜ := contDiffOn_const
  have h₁ : ContDiffOn ℝ ∞ (homExt fun ξ => v ξ + (-d) • u ξ) {0}ᶜ :=
    hv.add (hu.contDiffOn.const_smul (-d))
  have e₁ := reducedBilin_add_smul_left hu.contDiffOn 6 h α h₁ hZ hY (a • T) 0 0
  have e₂ := reducedBilin_add_smul_left hu.contDiffOn 6 h (-d) hv hu.contDiffOn hY (a • T) 0 0
  have e₃ := reducedBilin_add_smul_left hu.contDiffOn 6 h a hv h₀ hY 0 T 0
  simp only [Pi.zero_apply, smul_zero, zero_add, add_zero] at e₁ e₂ e₃
  unfold K
  rw [e₁, e₂, e₃]
  ring

/-- The array after the first subtraction is admissible and its loss is the
polarization in (AE), with the four mixed entries displayed separately. -/
theorem self_mean_array {u v : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (e₇ : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T.adjoint (f (Fin.last 6)) = 0)
    (a d α m β : ℝ) (hm : m ≠ 0) {w : 𝔼 → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) :
    let b := f (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
    let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
    let V := arrayColumn (d := 6) u v 0 b
    let P := arrayColumn (d := 6) u u 0 b
    let F := conformalField u e₇
    let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
    let h := hShift 6
    let H := shiftedJacobiForm h u
    let _B := shiftedJacobiBilin h u
    let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
    let Y := fun ξ => w ξ • b
    let Yc := arrayColumn (d := 6) u Y 0
    let A' := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ - Y ξ) (a • T)
    let S' := (∑ i : Fin 6, H (A' (f i.castSucc))) + H W
    let K := reducedBilin (d := 6) 6 h u
    Yc b = 0 ∧ (∀ i : Fin 6, IsLinkVariation u (A' (f i.castSucc))) ∧
      IsLinkVariation u W ∧ 0 ≤ S' ∧
      S - S' = 2 * (K v 0 Y 0 + a * K 0 T Y 0 - d * K u 0 Y 0 + α * K Z 0 Y 0) -
        reducedTrace (d := 6) 6 h u Y 0 := by
  intro b Z A V P F W h H _B S Y Yc A' S' K
  let X := fun ξ => v ξ + (-d) • u ξ + α • Z ξ
  let R := reducedTrace (d := 6) 6 h u
  have hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ :=
    (contDiffOn_homExt_inner_left e₇).smul contDiffOn_const
  have hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ := hw.smul contDiffOn_const
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    (hv.add (hu.contDiffOn.const_smul (-d))).add (hZ.const_smul α)
  have hX' : ContDiffOn ℝ ∞ (homExt fun ξ => X ξ - Y ξ) {0}ᶜ := hX.sub hY
  have hW : IsLinkVariation u W := (self_trial_array hu hv f e₇ T hT a d α m β hm).2.1
  have hYb : Yc b = 0 := by
    funext ξ
    simp only [Yc, Y, arrayColumn, conformalField, map_zero, zero_apply, Pi.zero_apply,
      real_inner_smul_right, smul_smul, mul_comm (w ξ), sub_self, add_zero]
  have hb : A' b = A b := by
    have he := arrayColumn_add_smul u X Y (a • T) 0 (-1) b
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at he
    change A' b = fun ξ => A b ξ - Yc b ξ at he
    simpa only [hYb, Pi.zero_apply, sub_zero] using he
  obtain ⟨-, -, hs⟩ := self_trial_replace hu f hX (a • T) hW
  obtain ⟨hi, hn, hs'⟩ := self_trial_replace hu f hX' (a • T) hW
  refine ⟨hYb, hi, hW, hn, ?_⟩
  change S = R X (a • T) - H (A b) + H W at hs
  change S' = R (fun ξ => X ξ - Y ξ) (a • T) - H (A' b) + H W at hs'
  have ht := reducedTrace_add_smul hu.contDiffOn 6 h (-1) hX hY (a • T) 0
  simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at ht
  have hc : K X (a • T) Y 0 =
      K v 0 Y 0 + a * K 0 T Y 0 - d * K u 0 Y 0 + α * K Z 0 Y 0 :=
    self_mean_array_cross hu.toIsSmoothLink hv hZ hY T a d α h
  rw [hs, hs', hb, ← hc]
  unfold R K
  rw [ht]
  ring

end HarmonicMap
