module

public import P2.AngularFrame
public import P2.Stub_AxisDeps

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- `⟨e_i, ξ⟩² / |V ξ|²` is integrable (frame coordinate form of D4). -/
theorem frame_integrable_c2_div_sq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2) (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i ^ 2 / firstLength x η ^ 2)).mpr
    (integrable_coordSq_div_firstLengthSq hxnn hx0 hx1 hx2 i)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  show (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6)) ^ 2
    = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
  rw [e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

/-- `⟨e_i, ξ⟩² / |V ξ|` is integrable (frame coordinate form of D4). -/
theorem frame_integrable_c2_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖) (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i ^ 2 / firstLength x η)).mpr
    (integrable_coordSq_div_firstLength hxnn hx0 hx1 hx2 i)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  show (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6))
    = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
  rw [e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

/-- `⟨e_i, ξ⟩ ⟨e_j, ξ⟩ / |V ξ|` is integrable (frame coordinate form of D4). -/
theorem frame_integrable_cc_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i j : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
      (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i * η j / firstLength x η)).mpr
    (axis_mul_div_integrable hxnn hx0 hx1 hx2 i j)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  show (e.repr (ξ : 𝔼 6)) i * (e.repr (ξ : 𝔼 6)) j / firstLength x (e.repr (ξ : 𝔼 6))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
  rw [e.repr_apply_apply, e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

end HarmonicMap
