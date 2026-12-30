module

public import HarmonicMap.SixSphere.SelfMultiplierOperator
public import HarmonicMap.SixSphere.SelfMultiplierNorm

/-!
# The quadratic multiplier on the full angular tail

III.4E.1, `main.tex` lines 15108–15155. The spectral estimate for
the trace-free matrix bounds multiplication on the angular L² space,
so it applies to all remaining degrees together.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized quadratic multiplier costs at most √20 times the angular mass. -/
theorem self_wj_tail (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    (R : 𝓛) :
    |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * R η * R η ∂σ| ≤
      Real.sqrt 20 * ‖R‖ ^ 2 := by
  have hf := self_multiplier_memLp T R
  let X := hf.toLp _
  have he : ⇑X =ᵐ[σ] fun η => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * R η :=
    hf.coeFn_toLp
  have hx : ‖X‖ ≤ Real.sqrt 20 * ‖R‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he] with η hη
    have hu : ‖(η : 𝔽)‖ = 1 := mem_sphere_zero_iff_norm.mp η.2
    have h := self_multiplier_operator T hs ht hn η
    rw [hu, one_pow, mul_one] at h
    rw [hη, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, one_mul]
    exact Real.le_sqrt_of_sq_le h
  rw [← inner_eq_integral_of_aeeq X R he Filter.EventuallyEq.rfl, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm X R).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end HarmonicMap
