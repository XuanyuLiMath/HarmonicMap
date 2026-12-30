module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.SixSphere.SelfModeDivergence
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# Contraction of the angular current

III.2C.1, `main.tex` lines 11243–11284. Contracting the rotations with
the position vector leaves the trace of the derivative, since the
radial derivative of a degree-zero extension vanishes.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

variable {B : 𝔽 → 𝔽} {y : 𝔽 → ℝ}

/-- The trace of the angular derivative is the radial component of the current. -/
theorem self_mode_trace (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (η : 𝕋) :
    (∑ i, (⟪fderiv ℝ (homExt B) η (EuclideanSpace.basisFun (Fin 6) ℝ i),
      EuclideanSpace.basisFun (Fin 6) ℝ i⟫ : ℝ)) = ⟪(η : 𝔽), currentOperator B η⟫ := by
  have hη := mem_sphere_zero_iff_norm.mp η.2
  have hD := hasFDerivAt_homExt_sphere (d := 5) hB η.2
  conv_rhs =>
    simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_mul]
    rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let g := fun w => B w j
  let D := fderiv ℝ (homExt g) η
  have hr : ∑ i, (η : 𝔽) i * D (EuclideanSpace.single i 1) = 0 := by
    have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
      contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hB
    exact (sum_coord_smul_conformalField g η).trans
      (fderiv_homExt_apply_self_eq_zero hg (ne_of_mem_sphere η.2 one_ne_zero))
  have hd : D = (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).comp (fderiv ℝ (homExt B) η) :=
    ((EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).hasFDerivAt.comp (η : 𝔽) hD).fderiv
  symm
  calc
    _ = ∑ i, ((η : 𝔽) i ^ 2 * D (EuclideanSpace.single j 1) -
        (η : 𝔽) j * ((η : 𝔽) i * D (EuclideanSpace.single i 1))) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [angularDeriv, D, g]
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hr, sum_coord_sq, hη, one_pow,
        one_mul, mul_zero, sub_zero, hd]
      simp only [EuclideanSpace.basisFun_apply, inner_single_coord,
        ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]

/-- Equation (2C.2) for a smooth pointwise eigenfield of the angular current. -/
theorem self_mode_divergence_current (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (ρ : ℝ)
    (he : ∀ η : 𝕋, currentOperator B η = ρ • B η) :
    (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) =
      (5 - ρ) * ∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * y η ∂σ := by
  apply self_mode_divergence_eigen hB hy ρ
  intro η
  rw [self_mode_trace hB η, he η, real_inner_smul_right]

end HarmonicMap
