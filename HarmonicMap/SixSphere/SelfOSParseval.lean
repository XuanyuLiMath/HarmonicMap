module

public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts
import Mathlib.Probability.Moments.Covariance

/-!
# The positive-degree strong pairing

III.4G.4 of `main.tex`, (4G.1). Summing the scalar covariances removes
the vector means from the angular pairing.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Parseval for the two vector fields after removing angular degree zero. -/
theorem self_os_parseval {b c : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (hc : Continuous fun η : 𝕋 => c η) :
    let B := fun n k => harmonicProj 5 n (fun η : 𝕋 => b η k)
    let C := fun n k => harmonicProj 5 n (fun η : 𝕋 => c η k)
    HasSum (fun i : ℕ => ∑ k, ⟪B (i + 1) k, C (i + 1) k⟫)
      (∫ η : 𝕋, ⟪b η - (∫ ω : 𝕋, b ω ∂σ), c η - (∫ ω : 𝕋, c ω ∂σ)⟫ ∂σ) := by
  intro B C
  have coord {f : 𝔽 → 𝔽} (hf : Continuous fun η : 𝕋 => f η) (k : Fin 6) :
      Continuous (fun η : 𝕋 => f η k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hf
  have mean {f : 𝔽 → 𝔽} (hf : Continuous fun η : 𝕋 => f η) (k : Fin 6) :
      (∫ η : 𝕋, f η ∂σ) k = ∫ η : 𝕋, f η k ∂σ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (integrable_sphere_of_continuous 5 _ hf)).symm
  have hi (k : Fin 6) : Integrable (fun η : 𝕋 =>
      (c η k - (∫ ω : 𝕋, c ω k ∂σ)) * (b η k - (∫ ω : 𝕋, b ω k ∂σ))) σ :=
    integrable_sphere_of_continuous 5 _
      (((coord hc k).sub continuous_const).mul ((coord hb k).sub continuous_const))
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mean hb, mean hc]
  rw [integral_finsetSum univ fun k _ => hi k]
  refine hasSum_sum (s := univ) fun k _ => ?_
  have mb := memLp_of_continuous_sphere (coord hb k)
  have mc := memLp_of_continuous_sphere (coord hc k)
  have he : (∫ η : 𝕋, (c η k - (∫ ω : 𝕋, c ω k ∂σ)) * (b η k - (∫ ω : 𝕋, b ω k ∂σ)) ∂σ) =
      (∫ η : 𝕋, c η k * b η k ∂σ) - (∫ η : 𝕋, c η k ∂σ) * (∫ η : 𝕋, b η k ∂σ) :=
    ProbabilityTheory.covariance_eq_sub mc mb
  rw [he]
  exact (self_delta_pair mc mb).congr_fun fun _ => real_inner_comm _ _

end HarmonicMap
