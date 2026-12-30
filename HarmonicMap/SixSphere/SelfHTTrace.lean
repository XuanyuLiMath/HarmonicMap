module

public import HarmonicMap.SixSphere.SelfHTTraceTest
public import HarmonicMap.SixSphere.SelfModeTrace
public import HarmonicMap.SixSphere.SelfModeFormIntegral
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Positivity

/-!
# The angular trace estimate in (HT)

III.5B.2 of `main.tex`. The axial component of the field has the same
vanishing low modes. This permits testing the projected trace directly.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The axial component has norm bounded by the angular norm times the axis length. -/
theorem self_ht_axis_norm (d : 𝔽) (b : Fin 6 → 𝓛) :
    ‖selfModeAxis d b‖ ^ 2 ≤ ‖d‖ ^ 2 * ∑ k, ‖b k‖ ^ 2 := by
  unfold selfModeAxis
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => ‖d k‖) (fun k => ‖b k‖)
  simpa only [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- L² norm of an angular field computed on its six representatives. -/
theorem self_ht_mass {B : 𝔽 → 𝔽} {b : Fin 6 → 𝓛}
    (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) :
    (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) = ∑ k, ‖b k‖ ^ 2 := by
  have hm (k) : MemLp (fun η : 𝕋 => B η k) 2 σ := (Lp.memLp (b k)).ae_eq (hb k)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun k _ => (hm k).integrable_sq]
  refine sum_congr rfl fun k _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hb k) (hb k)]
  simp only [sq]

/-- Trace pairing on the angular tail. The direction is constant on this latitude. -/
theorem self_ht_trace {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0) (d : 𝔽) :
    (∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt B) η (EuclideanSpace.basisFun (Fin 6) ℝ i),
      EuclideanSpace.basisFun (Fin 6) ℝ i⟫ : ℝ)) * ⟪B η, d⟫ ∂σ) ^ 2 ≤
      1.25 * (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) *
        (‖d‖ ^ 2 * ∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) := by
  have h (k : Fin 6) : MemLp (fun η : 𝕋 => B η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_sphere_restrict hB.continuousOn))
  let b := fun k => (h k).toLp _
  have hb' (k) : ⇑(b k) =ᵐ[σ] fun η => B η k := (h k).coeFn_toLp
  have hT (n : ℕ) (hn : n < 4) :
      (sphericalHarmonic 5 n).starProjection (selfModeAxis d b) = 0 := by
    have hp (k) : (sphericalHarmonic 5 n).starProjection (b k) = 0 := by
      rw [← harmonicProj_of_ae_eq (hb' k).symm, hb n hn]
    simp only [selfModeAxis, map_sum, map_smul, hp, smul_zero, sum_const_zero]
  obtain ⟨C, hC, hc⟩ := self_ht_trace_test hB (hb 3 (by decide)) _ hT
  have hC' (k) : ⇑(C k) =ᵐ[σ] fun η => (-currentOperator B η) k := hC k
  rw [self_mode_axis_pair (B := fun w => -currentOperator B w) hC' hb' d] at hc
  simp only [inner_neg_right, neg_mul, integral_neg, neg_sq] at hc
  simp_rw [self_mode_trace hB]
  rw [self_ht_mass hb']
  refine hc.trans (mul_le_mul_of_nonneg_left (self_ht_axis_norm d b) ?_)
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => gradNormSq_nonneg _ _)

end HarmonicMap
