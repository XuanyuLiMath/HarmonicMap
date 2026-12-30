module

public import HarmonicMap.Sphere.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular displacement matrix entries

III.2A.1, `main.tex` lines 10468–10499. Subtract the contribution
of the position vector from a weighted first moment. The radius is
moved inside the integral, so no division is needed at the poles.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem angular_coordinate_pair (i j : Fin 6) :
    (∫ η : 𝕋, (η : 𝔽) i * (η : 𝔽) j ∂σ) = (if i = j then 1 else 0) / 6 := by
  have h := sphere_inner_moment 5 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  simpa only [EuclideanSpace.single, PiLp.single_apply, eq_comm, Nat.cast_ofNat,
    show (5 : ℝ) + 1 = 6 by norm_num] using h

private theorem angular_entry_slice (i j : Fin 6) (p : 𝕋 → ℝ) (r : ℝ)
    (hi : Integrable (fun η : 𝕋 => r * (η : 𝔽) j * p η) σ) :
    r * (6 * ∫ η, (p η - (η : 𝔽) i) * (η : 𝔽) j ∂σ) =
      6 * (∫ η : 𝕋, r * (η : 𝔽) j * p η ∂σ) - (if i = j then 1 else 0) * r := by
  have hc (k : Fin 6) : Continuous (fun η : 𝕋 => (η : 𝔽) k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hj : Integrable (fun η : 𝕋 => r * ((η : 𝔽) i * (η : 𝔽) j)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul ((hc i).mul (hc j)))
  have h (η : 𝕋) : r * ((p η - (η : 𝔽) i) * (η : 𝔽) j) =
      r * (η : 𝔽) j * p η - r * ((η : 𝔽) i * (η : 𝔽) j) := by ring
  rw [mul_left_comm, ← integral_const_mul,
    integral_congr_ae (Filter.Eventually.of_forall h), integral_sub hi hj,
    integral_const_mul, angular_coordinate_pair]
  ring

/-- The weighted entry of the displacement matrix from a matched first moment. -/
theorem self_angular_entry (ν : Measure ℝ) [IsFiniteMeasure ν]
    (r : ℝ → ℝ) (ir : Integrable r ν) (i j : Fin 6)
    (p : ℝ → 𝕋 → ℝ) (α : ℝ)
    (hi : Integrable (fun t : ℝ × 𝕋 => r t.1 * (t.2 : 𝔽) j * p t.1 t.2) (ν.prod σ))
    (hm : (∫ z, ∫ η : 𝕋, r z * (η : 𝔽) j * p z η ∂σ ∂ν) =
      if i = j then α / 7 else 0) :
    let M := fun z => (6 : ℝ) * ∫ η, (p z η - (η : 𝔽) i) * (η : 𝔽) j ∂σ
    Integrable (fun z => r z * M z) ν ∧
      (∫ z, r z * M z ∂ν) = if i = j then 6 * α / 7 - (∫ z, r z ∂ν) else 0 := by
  intro M
  let F := fun z => ∫ η : 𝕋, r z * (η : 𝔽) j * p z η ∂σ
  let δ : ℝ := if i = j then 1 else 0
  have hF : Integrable F ν := hi.integral_prod_left
  have he : (fun z => r z * M z) =ᵐ[ν] fun z => 6 * F z - δ * r z := by
    filter_upwards [hi.prod_right_ae] with z hz
    exact angular_entry_slice i j (p z) (r z) hz
  refine ⟨((hF.const_mul 6).sub (ir.const_mul δ)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub (hF.const_mul 6) (ir.const_mul δ),
    integral_const_mul, integral_const_mul]
  unfold F δ
  rw [hm]
  split <;> ring

end HarmonicMap
