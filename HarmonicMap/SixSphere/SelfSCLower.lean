module

public import HarmonicMap.SixSphere.SelfAKEvenMeridian
public import HarmonicMap.SixSphere.SelfFEProfiles
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# The normalized degree-two coordinate

III.5C.3 of `main.tex`. Reflect the first moment before taking the lowering
projection. The same normalization applies to the weighted derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽


private theorem sc_to_vector {F X : ℝ → 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1))
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Icc (-1) 1))
    (hf : ∀ i, ∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (X t i / (1 - t ^ 2)) t) :
    ContinuousOn F (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt F ((1 - t ^ 2)⁻¹ • X t) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.toContinuousLinearMap
  refine ⟨L.continuous.comp_continuousOn (f := fun t i => F t i) (continuousOn_pi.mpr hF),
    L.continuous.comp_continuousOn (f := fun t i => X t i) (continuousOn_pi.mpr hX), ?_⟩
  intro t ht
  have h : HasDerivAt (fun z i => F z i) (fun i => (1 - t ^ 2)⁻¹ * X t i) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    rw [← div_eq_inv_mul]
    exact hf i t ht
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- Regularity and normalization of the even lowering projection of degree two. -/
theorem self_sc_lower {F X G H : ℝ → 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1))
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Icc (-1) 1))
    (hf : ∀ i, ∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (X t i / (1 - t ^ 2)) t)
    (cG : ContinuousOn G (Icc (-1) 1)) (cH : ContinuousOn H (Icc (-1) 1))
    (dg : ∀ t ∈ Ioo (-1) 1, HasDerivAt G ((1 - t ^ 2)⁻¹ • H t) t) :
    let A := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let B := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • A t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • B t - X t)
    ContinuousOn F (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ContinuousOn Y (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      (∀ t, (1 / 6 : ℝ) • (F t + Real.sqrt 5 • Y t) = A t) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t := by
  intro A B Y D
  obtain ⟨cF, cX, df⟩ := sc_to_vector hF hX hf
  obtain ⟨ca, cb, _, da⟩ := self_ak_even_meridian cG cH dg
  refine ⟨cF, cX, ((ca.const_smul (6 : ℝ)).sub cF).const_smul (Real.sqrt 5)⁻¹,
    ((cb.const_smul (6 : ℝ)).sub cX).const_smul (Real.sqrt 5)⁻¹,
    fun t => ?_, fun t ht => ?_⟩
  · unfold Y
    rw [smul_inv_smul₀ (by norm_num : Real.sqrt 5 ≠ 0), add_comm (F t), sub_add_cancel,
      smul_smul]
    norm_num
  · refine ((((da t ht).const_smul (6 : ℝ)).sub (df t ht)).const_smul
      (Real.sqrt 5)⁻¹).congr_deriv ?_
    unfold D
    rw [smul_comm (6 : ℝ), ← smul_sub, smul_comm]

end HarmonicMap
