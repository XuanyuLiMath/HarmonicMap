module

public import HarmonicMap.Sphere.CurrentOperator
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix of the degree-one angular projection

III.2A.1, `main.tex` lines 10465–10496. Test each scalar projection
against the coordinate functions on the five-sphere. Their second moments
give the factor six, and the normalized trace is the radial pairing.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem angular_linear_row {f : 𝕋 → ℝ} (hf : MemLp f 2 σ) :
    harmonicProj 5 1 f =ᵐ[σ] fun η =>
      ∑ j, (6 * ∫ ξ, f ξ * (ξ : 𝔽) j ∂σ) * (η : 𝔽) j := by
  obtain ⟨P, hP, -, hP'⟩ := exists_harmonicPoly_of_mem (harmonicProj_mem 5 1 f)
  obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 5 P hP
  have he : harmonicProj 5 1 f =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫ :=
    hP'.trans (Filter.Eventually.of_forall fun η => ha η)
  have hc (j : Fin 6) : a j = 6 * ∫ ξ, f ξ * (ξ : 𝔽) j ∂σ := by
    let v : 𝔽 := EuclideanSpace.single j 1
    have hv : MemLp (fun η : 𝕋 => ⟪(η : 𝔽), v⟫) 2 σ :=
      (memLp_top_inner_sphere 5 v).mono_exponent le_top
    have hm : hv.toLp _ ∈ sphericalHarmonic 5 1 := by
      rw [sphericalHarmonic_one_eq]
      exact Submodule.subset_span ⟨v, hv.coeFn_toLp⟩
    have h : ⟪harmonicProj 5 1 f, hv.toLp _⟫ = ⟪hf.toLp f, hv.toLp _⟫ := by
      rw [harmonicProj_of_ae_eq hf.coeFn_toLp.symm, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hm]
    rw [inner_eq_integral_of_aeeq _ _ he hv.coeFn_toLp, sphere_inner_moment,
      inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hv.coeFn_toLp] at h
    simp only [v, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
    rw [show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num] at h
    exact ((div_eq_iff (by norm_num : (6 : ℝ) ≠ 0)).mp h).trans (mul_comm _ _)
  refine he.trans (Filter.Eventually.of_forall fun η => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hc]

/-- The angular first harmonic is multiplication by the matrix of first moments.
Its scalar part is the average pairing with the angular unit vector. -/
theorem self_angular_linear {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    (degreePart 5 1 b =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽)) ∧
      M.trace / 6 = ∫ η, ⟪(η : 𝔽), b η⟫ ∂σ := by
  intro M
  have hc (i : Fin 6) : Continuous fun η : 𝕋 => b η i :=
    (EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp hb
  constructor
  · have hm (i : Fin 6) : MemLp (fun η : 𝕋 => b η i) 2 σ :=
      (hc i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    filter_upwards [ae_all_iff.mpr (fun i => angular_linear_row (hm i))] with η hη
    ext i
    exact hη i
  · have hi (i : Fin 6) : Integrable (fun η : 𝕋 => b η i * (η : 𝔽) i) σ :=
      integrable_sphere_of_continuous 5 _ ((hc i).mul
        ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.mul_sum,
      mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)]

end HarmonicMap
