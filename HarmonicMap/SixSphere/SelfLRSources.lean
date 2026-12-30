module

public import HarmonicMap.SixSphere.SelfLRMass
public import HarmonicMap.SixSphere.SelfLRJoin
public import HarmonicMap.SixSphere.SelfLRPrice

/-!
# Completing the two sources on a single angular column

III.6B.3 of `main.tex`. The constant and quadratic coefficients
use the inverse of the full low block. Degree four uses D.
On the complement only the reserve r is charged to the fixed
source, so the signed cross term has just three coordinates.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The lower bound from (EV10), the signed term of (FL2) and the input to (EV7). -/
theorem self_lr_sources (a : 𝔼) (ha : ‖a‖ = 1) {u v x : ℝ → E}
    (hu : ContinuousOn u (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1))
    {A P Z D L B r : ℝ} (h : selfLQBlock A P Z D L B r) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (-selfLRFixed ν A P Z D r u) / 4 +
      (∫ t, ⟪v t, selfLRStar ν A P Z D u t⟫ ∂ν) - selfLRVariable ν L B v / 4 ≤
    selfLPColumn ν A P Z D x + (∫ t, ⟪u t, x t⟫ ∂ν) + (∫ t, ⟪v t, x t⟫ ∂ν) := by
  intro ν
  let U := selfLLCoeff ν u
  let V := selfLLCoeff ν v
  let X := selfLLCoeff ν x
  have hl := h.1.trans_le h.2.1
  have hr := h.2.2.1
  have hd := h.2.2.2.1
  have hg := self_lr_poly a ha hv (selfLRZero A P Z (U 0) (U 2))
    (selfLRTwo A P Z (U 0) (U 2)) (selfLRFour D (U 4))
  have h₀ := self_lr_price h (U 0) (U 2) (V 0) (V 2) (X 0) (X 2)
  have h₂ := self_lr_four hl ((le_add_of_nonneg_right hr.le).trans hd) (U 4) (V 4) (X 4)
  have ht := self_lr_tail a ha (self_lr_tail_continuous ν hu) (self_lr_tail_continuous ν hv)
    (self_lr_tail_continuous ν hx) hl hr hd
  exact self_lr_join (self_lr_form a ha hx A P Z D) (self_lr_radial_pair a ha hu hx)
    (self_lr_radial_pair a ha hv hx) hg (self_lr_mass a ha hv) h₀ h₂ ht rfl

end HarmonicMap
