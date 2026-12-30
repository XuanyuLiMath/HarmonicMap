module

public import HarmonicMap.SixSphere.SelfJCWeighted
public import HarmonicMap.SixSphere.SelfJCEnergy
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The height-weighted energy of the last component

III.2B.2, `main.tex` lines 11034–11042. Subtract the weighted gap
from the Dirichlet energy and restore the scale of the strong vector.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The energy bound for an arbitrary direction, including the zero vector. -/
theorem self_jc_scaled {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (b c : 𝔼) (hb : ‖b‖ = 1) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let n := 1 - firstHarmonicMass u
    let l := ‖(firstHarmonic u).adjoint b‖ ^ 2
    (∫ ξ : 𝕊, ⟪(ξ : 𝔼), c⟫ ^ 2 * gradNormSq (homExt y) ξ ∂μ) ≤
      ‖c‖ ^ 2 * (linkEnergy u - 6 + 5 * ‖sphereAverage u‖ ^ 2 + n + l / 7) := by
  intro y n l
  by_cases hc : c = 0
  · simp [hc]
  let a := ‖c‖⁻¹ • c
  have ha : ‖a‖ = 1 := norm_smul_inv_norm hc
  have he : ‖c‖ • a = c := by
    unfold a
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_smul]
  let G := fun ξ : 𝕊 => gradNormSq (homExt y) ξ
  let T := fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ ^ 2 * G ξ
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cg : Continuous G :=
    (continuousOn_gradNormSq hy).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cz : Continuous (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have iG := integrable_sphere_of_continuous 6 _ cg
  have iT : Integrable T μ := integrable_sphere_of_continuous 6 _ ((cz.pow 2).mul cg)
  have hsub : (∫ ξ : 𝕊, (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) * G ξ ∂μ) =
      (∫ ξ, G ξ ∂μ) - ∫ ξ, T ξ ∂μ := by
    simp only [sub_mul, one_mul]
    exact integral_sub iG iT
  have hw := self_jc_weighted hu b a ha
  have hE := self_jc_energy hu b hb
  dsimp only at hw hE
  have h₀ : (∫ ξ, T ξ ∂μ) ≤
      linkEnergy u - 6 + 5 * ‖sphereAverage u‖ ^ 2 + n + l / 7 := by
    unfold n l
    unfold G y at hsub
    linarith only [hw, hE, hsub]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀ (sq_nonneg ‖c‖))
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hξ : ⟪(ξ : 𝔼), c⟫ = ‖c‖ * ⟪(ξ : 𝔼), a⟫ := by
    rw [← real_inner_smul_right, he]
  simp only [T, G, hξ, mul_pow, mul_assoc]

end HarmonicMap
