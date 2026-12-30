module

public import HarmonicMap.SixSphere.SelfTrialArray
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Polarization with the strong correction

III.2B.1, `main.tex` lines 10830–10883. The reciprocal scaling of the
projection cancels from the adjustment. Its mixed entry is unchanged.
-/

open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Loss for one further rotation of the same scaled test. -/
theorem self_strong_array {u v j : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hj : ContDiffOn ℝ ∞ (homExt j) {0}ᶜ)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (e₇ : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T.adjoint (f (Fin.last 6)) = 0)
    (a d α m β : ℝ) (hm : m ≠ 0) :
    let b := f (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
    let X := fun ξ => v ξ + (-d) • u ξ + α • Z ξ
    let A := arrayColumn (d := 6) u X (a • T)
    let V := arrayColumn (d := 6) u v 0 b
    let J := arrayColumn (d := 6) u j 0 b
    let P := arrayColumn (d := 6) u u 0 b
    let F := conformalField u e₇
    let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
    let A' := arrayColumn (d := 6) u (fun ξ => X ξ - j ξ) (a • T)
    let W' := fun ξ => W ξ - m • J ξ
    let h := hShift 6
    let H := shiftedJacobiForm h u
    let B := shiftedJacobiBilin h u
    let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
    let S' := (∑ i : Fin 6, H (A' (f i.castSucc))) + H W'
    let K := reducedBilin (d := 6) 6 h u
    let R := reducedTrace (d := 6) 6 h u
    (∀ i : Fin 6, IsLinkVariation u (A' (f i.castSucc))) ∧
      IsLinkVariation u W' ∧ 0 ≤ S' ∧ S - S' =
        2 * (K X (a • T) j 0 + (m ^ 2 - 1) * B V J + β * m * B J F) -
          (R j 0 + (m ^ 2 - 1) * H J) := by
  intro b Z X A V J P F W A' W' h H B S S' K R
  let v' := fun ξ => v ξ - j ξ
  have hv' : ContDiffOn ℝ ∞ (homExt v') {0}ᶜ := hv.sub hj
  have hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ :=
    (contDiffOn_homExt_inner_left e₇).smul contDiffOn_const
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    (hv.add (hu.contDiffOn.const_smul (-d))).add (hZ.const_smul α)
  have hV : IsLinkVariation u V := arrayColumn_isLinkVariation hu.toIsSmoothLink hv 0 b
  have hJ : IsLinkVariation u J := arrayColumn_isLinkVariation hu.toIsSmoothLink hj 0 b
  have hF : IsLinkVariation u F := conformalField_isLinkVariation hu.toIsSmoothLink e₇
  have he : (fun ξ => v' ξ + (-d) • u ξ + α • Z ξ) = fun ξ => X ξ - j ξ := by
    funext ξ
    unfold X v'
    module
  have hj' : arrayColumn (d := 6) u v' 0 b = fun ξ => V ξ - J ξ := by
    have hh := arrayColumn_add_smul u v j 0 0 (-1) b
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at hh
    exact hh
  have hw : (fun ξ => m • (V ξ - J ξ) + (-d / m) • P ξ + β • F ξ) = W' := by
    funext ξ
    unfold W' W
    module
  obtain ⟨-, -, -, hs⟩ := self_trial_array hu hv f e₇ T hT a d α m β hm
  have hh := self_trial_array hu hv' f e₇ T hT a d α m β hm
  dsimp only at hh
  rw [he, hj', hw] at hh
  obtain ⟨hi, hw', hn, hs'⟩ := hh
  refine ⟨hi, hw', hn, ?_⟩
  have h₁ := reducedTrace_add_smul hu.contDiffOn 6 h (-1) hX hj (a • T) 0
  have h₂ := shiftedJacobiForm_add_smul h (-1) hu.contDiffOn hJ.1 hV.1
  have h₃ := shiftedJacobiBilin_add_smul_left h (-1) hu.contDiffOn hV.1 hJ.1 hF.1
  simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at h₁
  simp only [neg_one_smul, ← sub_eq_add_neg] at h₂ h₃
  rw [shiftedJacobiBilin_comm h u J V] at h₂
  change S = R X (a • T) + (m ^ 2 - 1) * H V + (d ^ 2 / m ^ 2 - d ^ 2) * H P +
    β ^ 2 * H F + 2 * β * (m * B V F - d / m * B P F) at hs
  change S' = R (fun ξ => X ξ - j ξ) (a • T) + (m ^ 2 - 1) * H (fun ξ => V ξ - J ξ) +
    (d ^ 2 / m ^ 2 - d ^ 2) * H P + β ^ 2 * H F +
    2 * β * (m * B (fun ξ => V ξ - J ξ) F - d / m * B P F) at hs'
  rw [hs, hs']
  unfold R K H B
  rw [h₁, h₂, h₃]
  ring

end HarmonicMap
