module

public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Ring

/-!
# The trace of the first angular matrix

III.5A.1–2 of `main.tex`. The displacement contributes one to
the negative normalized trace. Its constant part disappears from
the corresponding weighted meridian derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem ak_trace_integral (g : Fin 6 → 𝕋 → ℝ) (hg : ∀ i, Continuous (g i)) :
    selfAKTrace (Matrix.of (fun i j : Fin 6 => 6 * ∫ η, g i η * (η : 𝔽) j ∂σ)) =
      -(∫ η, ∑ i, g i η * (η : 𝔽) i ∂σ) := by
  have hi (i : Fin 6) : Integrable (fun η => g i η * (η : 𝔽) i) σ :=
    integrable_sphere_of_continuous 5 _ ((hg i).mul
      ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [selfAKTrace, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ← Finset.mul_sum]
  ring

/-- Both trace formulas for the matched first angular coefficients, including the poles. -/
theorem self_ak_trace_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) :
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i⟫ * (η : 𝔽) j ∂σ)
    ∀ z ∈ Icc (-1 : ℝ) 1,
      selfAKTrace (M z) = (∫ η : 𝕋, 1 - ∑ i, ⟪u (F z η), f i⟫ * (η : 𝔽) i ∂σ) ∧
      selfAKTrace (D z) = -(∫ η : 𝕋, ∑ i, ⟪conformalField u a (F z η), f i⟫ * (η : 𝔽) i ∂σ) := by
  intro F M D z hz
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B a h ha
  have c : Continuous (fun η : 𝕋 => u (F z η)) :=
    self_aw_slice (g := fun t η => u (F t η)) cu hz
  have c' : Continuous (fun η : 𝕋 => conformalField u a (F z η)) :=
    self_aw_slice (g := fun t η => conformalField u a (F t η)) cd hz
  let g := fun i (η : 𝕋) => (⟪u (F z η), f i⟫ : ℝ) - (η : 𝔽) i
  have hg (i) : Continuous (g i) :=
    (c.inner (𝕜 := ℝ) (continuous_const (y := f i))).sub
      ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  refine ⟨(ak_trace_integral g hg).trans ?_, ak_trace_integral
    (fun i η => ⟪conformalField u a (F z η), f i⟫) (fun i => c'.inner continuous_const)⟩
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [g, sub_mul, ← sq, Finset.sum_sub_distrib, ← EuclideanSpace.real_norm_sq_eq,
    mem_sphere_zero_iff_norm.mp η.2, one_pow, neg_sub]

end HarmonicMap
