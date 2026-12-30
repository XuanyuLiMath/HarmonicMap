module

public import HarmonicMap.SixSphere.SelfLLCoordinate
public import HarmonicMap.SixSphere.SelfLLSum
public import HarmonicMap.SixSphere.SelfLHMem
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Hilbert space version of (EV5)

III.6B.2 of `main.tex`. The two low modes of the angular
profile belong to the same finite dimensional subspace as
the profile. Sum in an orthonormal basis of that subspace.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The bound (EV5) for all the coordinates of a single angular column. -/
theorem self_ll_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) (hm' : ∀ t, D t ∈ V)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    {C L k τ b : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hw : 0 < selfLKW L b) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := fun t => selfLLForm C L k b t (‖f t‖ ^ 2) (‖D t‖ ^ 2)
    Integrable Z ν ∧ selfLLBound ν C L k τ b f ≤
      (∫ t, Z t ∂ν) + 14 * τ * ‖selfLHQ ν f‖ ^ 2 := by
  intro ν Z
  let e := stdOrthonormalBasis ℝ V
  have hs (x : E) (hx : x ∈ V) : ‖x‖ ^ 2 = ∑ i, ⟪x, (e i : E)⟫ ^ 2 :=
    (e.sum_sq_inner_left ⟨x, hx⟩).symm
  have hi (x y : E) (hx : x ∈ V) (hy : y ∈ V) :
      ⟪x, y⟫ = ∑ i, ⟪x, (e i : E)⟫ * ⟪y, (e i : E)⟫ := by
    refine (e.sum_inner_mul_inner ⟨x, hx⟩ ⟨y, hy⟩).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg (⟪x, (e i : E)⟫ * ·) (real_inner_comm _ _)
  have hq : selfLHQ ν f ∈ V := (self_lh_mem V a ha hf hm).2
  have hc (j : ℕ) : selfLLCoeff ν f j ∈ V := self_ll_mem V a ha hf hm j
  have h (i : Fin (Module.finrank ℝ V)) :=
    self_ll_coordinate (C := C) a ha hf hD he hd hk ht hb hw (e i : E)
  unfold Z
  simp_rw [fun t => hs _ (hm t), fun t => hs _ (hm' t), self_ll_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).2.1), ?_⟩
  unfold selfLLBound
  simp_rw [hs _ (hc 0), hs _ (hc 2), hi _ _ (hc 0) (hc 2), fun t => hs _ (hm t), hs _ hq]
  rw [integral_finsetSum _ (fun i _ => (h i).1), integral_finsetSum _ (fun i _ => (h i).2.1)]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2.2

end HarmonicMap
