module

public import HarmonicMap.SixSphere.SelfJCRotation
public import HarmonicMap.SixSphere.SelfJCRemainder
public import HarmonicMap.SixSphere.SelfJCProjection
import HarmonicMap.SixSphere.MatchedTest
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong correction cost before diagonalization

III.2B.2, `main.tex` lines 11042–11068. Keep the three entries of
the scaled form together. The target vector j corresponds to the
source vector c in the matched frame.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The form of the difference of two rotations with one rescaled column. -/
theorem self_jc_difference {u C U : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ) (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (b : 𝔼) (γ : ℝ) :
    let h := hShift 6
    let A := fun g => arrayColumn (d := 6) u g 0 b
    let Q := fun g => reducedTrace (d := 6) 6 h u g 0 + γ * shiftedJacobiForm h u (A g)
    Q (fun ξ => C ξ - U ξ) = Q C + Q U -
      2 * (reducedBilin (d := 6) 6 h u C 0 U 0 + γ * shiftedJacobiBilin h u (A C) (A U)) := by
  intro h A Q
  have hv : IsLinkVariation u (A C) := arrayColumn_isLinkVariation hu hC 0 b
  have hw : IsLinkVariation u (A U) := arrayColumn_isLinkVariation hu hU 0 b
  have ha : A (fun ξ => C ξ - U ξ) = fun ξ => A C ξ - A U ξ := by
    have e := arrayColumn_add_smul u C U 0 0 (-1) b
    simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at e
    exact e
  have hr := reducedTrace_add_smul hu.contDiffOn 6 h (-1) hC hU 0 0
  have he := shiftedJacobiForm_add_smul h (-1) hu.contDiffOn hw.1 hv.1
  simp only [smul_zero, add_zero, neg_one_smul, ← sub_eq_add_neg] at hr
  simp only [neg_one_smul, ← sub_eq_add_neg] at he
  rw [shiftedJacobiBilin_comm] at he
  unfold Q
  rw [hr, ha, he]
  ring

/-- Diagonal cost bound, with the two matched-frame norm identities made explicit. -/
theorem self_jc_loss {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (b c j : 𝔼) (hb : ‖b‖ = 1) (hj : ⟪j, b⟫ = (0 : ℝ))
    (hn : ‖j‖ ^ 2 = ‖c‖ ^ 2)
    (hA : ‖(firstHarmonic u).adjoint j‖ ^ 2 = ‖firstHarmonic u c‖ ^ 2)
    (ht : linkEnergy u - 6 ≤ 0.388 * firstHarmonicMass u)
    (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.010 * firstHarmonicMass u) :
    let J := fun ξ : 𝔼 => j - (⟪ξ, c⟫ : ℝ) • u ξ
    let s := firstHarmonicMass u
    let l := ‖(firstHarmonic u).adjoint b‖ ^ 2
    let k := 12.23929 + 38.407 * (1 - s) + 0.20028 * s + 0.13215 * l
    let h := hShift 6
    reducedTrace (d := 6) 6 h u J 0 +
        0.10 * shiftedJacobiForm h u (arrayColumn (d := 6) u J 0 b) ≤
      k * ‖c‖ ^ 2 + 5.725 * ‖firstHarmonic u c‖ ^ 2 -
        76.25 * ⟪j, firstHarmonic u c⟫ / 7 := by
  intro J s l k h
  let C := fun _ : 𝔼 => j
  let U := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ) • u ξ
  have hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ := contDiffOn_const
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ :=
    (contDiffOn_homExt_inner_left c).smul hu.contDiffOn
  have hd := self_jc_difference hu hC hU b 0.10
  obtain ⟨hr, he⟩ := self_jc_rotation hu hharm b c j hb hj
  have hm := self_jc_remainder hu b j hb hj
  have hp := self_jc_projection hu hharm b c hb
  dsimp only at hd hm hp
  let n := 1 - s
  have hD := min_le_right (5.44 * n) (3.8 * n + 4.2 * ‖sphereAverage u‖ ^ 2)
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖c‖)
  have h₂ := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖c‖)
  have h₃ := mul_le_mul_of_nonneg_right hD (sq_nonneg ‖c‖)
  have h₄ := mul_nonneg (sq_nonneg ‖(firstHarmonic u).adjoint b‖) (sq_nonneg ‖c‖)
  unfold C U at hd
  rw [hn] at hr
  rw [hn, hA] at hm
  unfold n s at h₃
  unfold J k h l s
  linarith only [hd, hr, he, hm, hp, h₁, h₂, h₃, h₄, sq_nonneg ‖c‖]

end HarmonicMap
