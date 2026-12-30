module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The radial terms of the mixed rotation

III.4G.4 of `main.tex`, (4C.4) and (XY3a). Pair opposite heights to
recover the product of the original angular means and the unsplit square.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem ws_radial_balance (a : 𝔼) (α : ℝ) {F G H J K L M N : ℝ → ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := fun z => -2 * α * F z + 2 * α * G z + H z + 2 * J z - K z -
      (L z - M z + 2 * α * N z)
    Integrable F ν → Integrable G ν → Integrable H ν → Integrable J ν →
    Integrable K ν → Integrable L ν → Integrable M ν → Integrable N ν →
    (∀ z, W (-z) = -W z) →
    -2 * α * (∫ z, F z ∂ν) + 2 * α * (∫ z, G z ∂ν) + (∫ z, H z ∂ν) +
      2 * (∫ z, J z ∂ν) - (∫ z, K z ∂ν) =
    (∫ z, L z ∂ν) - (∫ z, M z ∂ν) + 2 * α * (∫ z, N z ∂ν) := by
  intro ν W iF iG iH iJ iK iL iM iN hW
  have hw : (∫ z, W z ∂ν) = 0 := by
    apply CharZero.eq_neg_self_iff.mp
    rw [← integral_neg]
    exact ((self_angular_reflect a).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding W).symm.trans
        (integral_congr_ae (ae_of_all _ hW))
  have i₁ : Integrable (fun z => -2 * α * F z + 2 * α * G z) ν :=
    (iF.const_mul _).add (iG.const_mul _)
  have i₂ : Integrable (fun z => -2 * α * F z + 2 * α * G z + H z) ν := i₁.add iH
  have i₃ : Integrable (fun z => -2 * α * F z + 2 * α * G z + H z + 2 * J z) ν :=
    i₂.add (iJ.const_mul _)
  have i₄ : Integrable (fun z => -2 * α * F z + 2 * α * G z + H z + 2 * J z - K z) ν :=
    i₃.sub iK
  have i₅ : Integrable (fun z => L z - M z) ν := iL.sub iM
  have i₆ : Integrable (fun z => L z - M z + 2 * α * N z) ν := i₅.add (iN.const_mul _)
  unfold W at hw
  rw [integral_sub i₄ i₆, integral_sub i₃ iK, integral_add i₂ (iJ.const_mul _),
    integral_add i₁ iH, integral_add (iF.const_mul _) (iG.const_mul _),
    integral_add i₅ (iN.const_mul _), integral_sub iL iM] at hw
  simp only [integral_const_mul] at hw
  exact sub_eq_zero.mp hw

/-- Reassemble the even and odd radial costs for the two angular means. -/
theorem self_ws_radial (a : 𝔼) (ha : ‖a‖ = 1) {g y : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1)) (β Y α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let A := fun z : ℝ => selfWRSixA β Y (z ^ 2)
    let U := fun z : ℝ => selfWRU (z ^ 2)
    let f := fun z => (y z + y (-z)) / 2
    let O := fun z => (y z - y (-z)) / 2
    let H := fun z => (g (-z) - g z) / 2
    let Hₑ := fun z => 1 - (g z + g (-z)) / 2
    let D := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let B := fun z : ℝ => selfWRFourB β Y (z ^ 2)
    (-2) * α * (∫ z, r z * z * U z * y z ∂ν) + 2 * α * (∫ z, r z * z * U z * Hₑ z * O z ∂ν) +
      (∫ z, -D z * O z ^ 2 + 2 * α * z * B z * f z * O z +
        2 * r z * H z * (α * z * U z * f z - A z * O z) ∂ν) +
      2 * (∫ z, r z * A z * (1 - Hₑ z) * f z ∂ν) - (∫ z, D z * f z ^ 2 ∂ν) =
    (∫ z, 2 * r z * ((A z - α * z * U z) * (g z * y z)) ∂ν) - (∫ z, D z * y z ^ 2 ∂ν) +
      2 * α * (∫ z, z * B z * (f z * O z) ∂ν) := by
  intro ν r A U f O H Hₑ D B
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hy' := hy.comp' continuous_neg.continuousOn hm
  have hg' := hg.comp' continuous_neg.continuousOn hm
  have hf : ContinuousOn f (Icc (-1) 1) := (hy.add hy').div_const 2
  have ho : ContinuousOn O (Icc (-1) 1) := (hy.sub hy').div_const 2
  have hh : ContinuousOn H (Icc (-1) 1) := (hg'.sub hg).div_const 2
  have he : ContinuousOn Hₑ (Icc (-1) 1) := continuousOn_const.sub ((hg.add hg').div_const 2)
  have hr : Continuous r := by unfold r; fun_prop
  have ha' : Continuous A := by unfold A selfWRSixA; fun_prop
  have hu : Continuous U := by unfold U selfWRU; fun_prop
  have hd : Continuous D := by unfold D selfWRSixD; fun_prop
  have hb : Continuous B := by unfold B selfWRFourB; fun_prop
  apply ws_radial_balance a α
  rotate_left 8
  · intro z
    simp only [r, A, U, f, O, H, Hₑ, D, B, neg_neg, neg_sq]
    ring
  all_goals apply self_pair_integrable a ha; fun_prop

end HarmonicMap
