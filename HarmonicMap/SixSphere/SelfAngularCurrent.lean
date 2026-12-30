module

public import HarmonicMap.Sphere.CurrentOperator

/-!
# Symmetry of the angular current operator

III.2A.2, `main.tex` lines 10527–10547. The rotation generators
are skew adjoint. Interchanging the two component indices makes
the matrix of generators self-adjoint.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem current_components {U V : 𝔽 → 𝔽}
    (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) (hv : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
    Integrable (fun η : 𝕋 => ⟪U η, currentOperator V η⟫) σ ∧
      (∫ η, ⟪U η, currentOperator V η⟫ ∂σ) =
        ∑ i, ∑ j, ∫ η, U η i * angularDeriv i j (fun y => V y j) η ∂σ := by
  have h (i j : Fin 6) : Integrable (fun η : 𝕋 =>
      U η i * angularDeriv i j (fun y => V y j) η) σ :=
    integrable_mul_angularDeriv i j
      (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ) hu)
      (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hv)
  have hp (η : 𝔽) : ⟪U η, currentOperator V η⟫ =
      ∑ i, ∑ j, U η i * angularDeriv i j (fun y => V y j) η := by
    simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  simp only [hp]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

/-- The current form is symmetric on smooth strong vector fields. -/
theorem self_angular_current {U V : 𝔽 → 𝔽}
    (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) (hv : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
    Integrable (fun η : 𝕋 => ⟪U η, currentOperator V η⟫) σ ∧
      (∫ η, ⟪U η, currentOperator V η⟫ ∂σ) =
        ∫ η, ⟪V η, currentOperator U η⟫ ∂σ := by
  refine ⟨(current_components hu hv).1, ?_⟩
  rw [(current_components hu hv).2, (current_components hv hu).2, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [integral_mul_angularDeriv j i (f := fun y => U y j) (g := fun y => V y i)
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hu)
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ) hv), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [angularDeriv]
  ring

end HarmonicMap
