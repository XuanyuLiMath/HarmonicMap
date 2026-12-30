module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The first three interactions of the averages

III.4D.2–3 of `main.tex`. Reflect the two angular means together.
The odd and even weak errors each pair with a different combination
of the two strong profiles. The remaining product keeps its sign.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Parity resolution of the first integral in (XO). -/
theorem self_xo_parity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : 𝔼) (ha : ‖a‖ = 1) {y w P : ℝ → ℝ} {F : ℝ → E}
    (hy : ContinuousOn y (Icc (-1) 1)) (hw : ContinuousOn w (Icc (-1) 1))
    (hp : ContinuousOn P (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    (he : ∀ t, w (-t) = w t) (α : ℝ) (j : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let V := fun z => (2 : ℝ)⁻¹ • (F z - F (-z))
    let η := fun z => (y z + y (-z)) / 2 - P z
    let e := fun z => (y z - y (-z)) / 2 - α * z
    let A := fun z => e z * (α * z * ⟪U z, j⟫ - w z * ⟪V z, j⟫)
    let B := fun z => η z * (α * z * ⟪V z, j⟫ - w z * ⟪U z, j⟫)
    let C := fun z => α ^ 2 * z ^ 2 * ⟪U z, j⟫ - w z * P z * ⟪U z, j⟫ +
      α * (P z - w z) * z * ⟪V z, j⟫
    (∫ z, (α * z - w z) * y z * ⟪F z, j⟫ ∂ν) =
      (∫ z, A z ∂ν) + (∫ z, B z ∂ν) + ∫ z, C z ∂ν := by
  intro ν U V η e A B C
  let T := fun z => (α * z - w z) * y z * ⟪F z, j⟫
  let G := fun z => A z + B z + C z
  have it : Integrable T ν := self_pair_integrable a ha (by unfold T; fun_prop)
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have cy : ContinuousOn (fun z => y (-z)) (Icc (-1) 1) := hy.comp' continuous_neg.continuousOn hn
  have cf : ContinuousOn (fun z => F (-z)) (Icc (-1) 1) := hf.comp' continuous_neg.continuousOn hn
  have cu : ContinuousOn U (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ)⁻¹)).smul (hf.add cf)
  have cv : ContinuousOn V (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ)⁻¹)).smul (hf.sub cf)
  have cη : ContinuousOn η (Icc (-1) 1) := ((hy.add cy).div_const 2).sub hp
  have ce : ContinuousOn e (Icc (-1) 1) :=
    ((hy.sub cy).div_const 2).sub ((continuousOn_const (c := α)).mul continuousOn_id)
  have iA : Integrable A ν := self_pair_integrable a ha (by unfold A; fun_prop)
  have iB : Integrable B ν := self_pair_integrable a ha (by unfold B; fun_prop)
  have iC : Integrable C ν := self_pair_integrable a ha (by unfold C; fun_prop)
  have iAB : Integrable (fun z => A z + B z) ν := iA.add iB
  have hν : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  have ir : Integrable (fun z => T (-z)) ν := hν.integrable_comp_of_integrable it
  have ht : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  rw [← integral_add iA iB, ← integral_add iAB iC]
  refine (self_pair_mean (H := G) it ir rfl ht ?_).2.symm
  refine ae_of_all _ fun z => ?_
  simp only [G, A, B, C, T, U, V, η, e, he, real_inner_smul_left, inner_add_left,
    inner_sub_left]
  ring

end HarmonicMap
