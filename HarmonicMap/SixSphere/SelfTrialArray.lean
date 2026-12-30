module

public import HarmonicMap.SixSphere.SelfTrialReplace
public import HarmonicMap.SixSphere.SelfTrialColumn
public import HarmonicMap.SixSphere.SelfTrialTrace
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Stability with reciprocal scalings and the axial correction

III.2A.3–4, `main.tex` lines 10604–10629 and 10772–10818. The seventh
column of the height rotation vanishes. Scaling the two remaining
terms reciprocally preserves their mixed entry.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Keep the unscaled trace and isolate all effects of the weak column. -/
theorem self_trial_array {u v : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (e₇ : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T.adjoint (f (Fin.last 6)) = 0)
    (a d α m β : ℝ) (hm : m ≠ 0) :
    let b := f (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
    let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
    let V := arrayColumn (d := 6) u v 0 b
    let P := arrayColumn (d := 6) u u 0 b
    let F := conformalField u e₇
    let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
    let h := hShift 6
    let H := shiftedJacobiForm h u
    let B := shiftedJacobiBilin h u
    let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
    (∀ i : Fin 6, IsLinkVariation u (A (f i.castSucc))) ∧ IsLinkVariation u W ∧
      0 ≤ S ∧ S = reducedTrace (d := 6) 6 h u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T) +
        (m ^ 2 - 1) * H V + (d ^ 2 / m ^ 2 - d ^ 2) * H P + β ^ 2 * H F +
        2 * β * (m * B V F - d / m * B P F) := by
  intro b Z A V P F W h H B S
  have hs := hu.toIsSmoothLink
  have hV : IsLinkVariation u V := arrayColumn_isLinkVariation hs hv 0 b
  have hP : IsLinkVariation u P := arrayColumn_isLinkVariation hs hu.contDiffOn 0 b
  have hF : IsLinkVariation u F := conformalField_isLinkVariation hs e₇
  have hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ :=
    (contDiffOn_homExt_inner_left e₇).smul contDiffOn_const
  have hc : ContDiffOn ℝ ∞ (homExt fun ξ => v ξ + (-d) • u ξ + α • Z ξ) {0}ᶜ :=
    (hv.add (hu.contDiffOn.const_smul (-d))).add (hZ.const_smul α)
  obtain ⟨hW, hW'⟩ := self_trial_column hs hV hP hF h m (-d / m) β
  obtain ⟨hi, hS, he⟩ := self_trial_replace hu f hc (a • T) hW
  refine ⟨hi, hW, hS, he.trans ?_⟩
  have hA : A b = fun ξ => V ξ + (-d) • P ξ := by
    funext ξ
    change T.adjoint b = 0 at hT
    simp only [A, V, P, Z, arrayColumn, conformalField, map_smulₛₗ,
      conj_trivial, smul_apply, map_zero, zero_apply, hT, smul_zero,
      inner_add_right, real_inner_smul_right]
    module
  have hA' : H (A b) = H V + 2 * (-d) * B V P + (-d) ^ 2 * H P := by
    unfold B
    rw [hA, shiftedJacobiBilin_comm h u V P]
    exact shiftedJacobiForm_add_smul h (-d) hu.contDiffOn hP.1 hV.1
  change H W = m ^ 2 * H V + (-d / m) ^ 2 * H P + β ^ 2 * H F +
    2 * m * (-d / m) * B V P + 2 * β * (m * B V F + (-d / m) * B P F) at hW'
  let R := reducedTrace (d := 6) 6 h u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
  change R - H (A b) + H W = _
  rw [hA', hW', show 2 * m * (-d / m) = 2 * -d by rw [mul_assoc, mul_div_cancel₀ _ hm]]
  unfold R
  ring

end HarmonicMap
