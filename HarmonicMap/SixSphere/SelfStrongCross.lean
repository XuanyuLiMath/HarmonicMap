module

public import HarmonicMap.SixSphere.SelfMeanArray
public import HarmonicMap.SixSphere.SelfStrongCurrent
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Decomposing the mixed term of the strong correction

III.2B.1, `main.tex` lines 10862–10883 and 10934–10955. Expand
the projection contribution and use the vanishing axial current.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The three mixed pairings, with the seventh-column weights still symbolic. -/
theorem self_strong_cross {u v Y U : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ)
    (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) (a b j : 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (l d α γ t : ℝ) :
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • b
    let X := fun ξ => v ξ - Y ξ + (-d) • u ξ + α • Z ξ
    let C := fun _ : 𝔼 => j
    let J := fun ξ => C ξ - U ξ
    let h := hShift 6
    let K := reducedBilin (d := 6) 6 h u
    let B := shiftedJacobiBilin h u
    let A := fun g => arrayColumn (d := 6) u g 0 b
    let F := conformalField u a
    K X (l • T) J 0 + γ * B (A v) (A J) + t * B (A J) F =
      K X (l • T) C 0 -
        (K v 0 U 0 - K Y 0 U 0 + l * K 0 T U 0 - d * K u 0 U 0 + α * K Z 0 U 0) +
        γ * (B (A v) (A C) - B (A v) (A U)) - t * B (A U) F := by
  intro Z X C J h K B A F
  have hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ :=
    (contDiffOn_homExt_inner_left a).smul contDiffOn_const
  have hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ := contDiffOn_const
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    ((hv.sub hY).add (hu.contDiffOn.const_smul (-d))).add (hZ.const_smul α)
  have h₁ : K X (l • T) J 0 = K X (l • T) C 0 - K X (l • T) U 0 := by
    have e := reducedBilin_add_smul_left hu.contDiffOn 6 h (-1) hC hU hX 0 0 (l • T)
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg, neg_one_mul] at e
    unfold K
    rw [reducedBilin_comm, reducedBilin_comm _ _ _ X C, reducedBilin_comm _ _ _ X U]
    exact e
  have h₂ : K X (l • T) U 0 =
      K v 0 U 0 - K Y 0 U 0 + l * K 0 T U 0 - d * K u 0 U 0 + α * K Z 0 U 0 := by
    have hV : ContDiffOn ℝ ∞ (homExt fun ξ => v ξ - Y ξ) {0}ᶜ := hv.sub hY
    refine (self_mean_array_cross hu hV hZ hU T l d α h).trans ?_
    have e := reducedBilin_add_smul_left hu.contDiffOn 6 h (-1) hv hY hU 0 0 0
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg, neg_one_mul] at e
    unfold K
    rw [e]
  have ha : A J = fun ξ => A C ξ - A U ξ := by
    have e := arrayColumn_add_smul u C U 0 0 (-1) b
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at e
    exact e
  have hc : IsLinkVariation u (A C) := arrayColumn_isLinkVariation hu hC 0 b
  have hp : IsLinkVariation u (A U) := arrayColumn_isLinkVariation hu hU 0 b
  have hr : IsLinkVariation u (A v) := arrayColumn_isLinkVariation hu hv 0 b
  have hf : IsLinkVariation u F := conformalField_isLinkVariation hu a
  have h₃ : B (A v) (A J) = B (A v) (A C) - B (A v) (A U) := by
    have e := shiftedJacobiBilin_add_smul_left h (-1) hu.contDiffOn hc.1 hp.1 hr.1
    simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at e
    unfold B
    rw [shiftedJacobiBilin_comm, ha, e, shiftedJacobiBilin_comm h u (A C),
      shiftedJacobiBilin_comm h u (A U)]
  have h₄ : B (A J) F = -B (A U) F := by
    have e := shiftedJacobiBilin_add_smul_left h (-1) hu.contDiffOn hc.1 hp.1 hf.1
    have he : shiftedJacobiBilin h u (A C) F = 0 := self_strong_current hu hharm a b j
    simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg, he, zero_sub] at e
    rw [ha]
    exact e
  rw [h₁, h₂, h₃, h₄]
  ring

end HarmonicMap
