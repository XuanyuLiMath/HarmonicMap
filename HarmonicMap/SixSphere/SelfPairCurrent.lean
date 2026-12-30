module

public import HarmonicMap.SixSphere.SelfModeRealize
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Angular degree of the current in an adjacent pair

III.2C.4, `main.tex` lines 11465–11482. The given smooth field and
the harmonic polynomial representative agree on the sphere. Their
degree-zero extensions agree off the origin, so their currents agree.
-/

open MeasureTheory Metric Finset
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The current of any smooth representative of a pure vector harmonic has the same degree. -/
theorem self_pair_current {i : ℕ} {x : Fin 6 → 𝓛} {B : 𝔽 → 𝔽}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hx : ∀ k, x k ∈ sphericalHarmonic 5 i)
    (hr : ∀ k, ⇑(x k) =ᵐ[σ] fun η => B η k) :
    ∃ r : Fin 6 → 𝓛, (∀ k, r k ∈ sphericalHarmonic 5 i) ∧
      (∀ k, ⇑(r k) =ᵐ[σ] fun η => currentOperator B η k) := by
  obtain ⟨D, hD, _, hd, hR, _⟩ := self_mode_realize hx
  have : (sphereMeasure 𝔽).IsOpenPosMeasure := by
    unfold sphereMeasure
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have he (k : Fin 6) : (fun η : 𝕋 => D η k) = fun η : 𝕋 => B η k :=
    Measure.eq_of_ae_eq ((hd k).symm.trans (hr k))
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        (continuous_sphere_restrict hD.continuousOn))
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        (continuous_sphere_restrict hB.continuousOn))
  refine ⟨fun j => harmonicProj 5 i (fun η => currentOperator D η j),
    fun j => harmonicProj_mem _ _ _, fun j => (hR j).trans ?_⟩
  refine Filter.Eventually.of_forall fun η => ?_
  change (∑ k, angularDeriv j k (fun w => D w k) η) =
    ∑ k, angularDeriv j k (fun w => B w k) η
  refine sum_congr rfl fun k _ => ?_
  have h : (homExt fun w => D w k) =ᶠ[nhds (η : 𝔽)] (homExt fun w => B w k) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (ne_of_mem_sphere η.2 one_ne_zero)] with w hw
    have hw' : ‖w‖⁻¹ • w ∈ sphere (0 : 𝔽) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    exact congrFun (he k) ⟨_, hw'⟩
  rw [angularDeriv, angularDeriv, h.fderiv_eq]

end HarmonicMap
