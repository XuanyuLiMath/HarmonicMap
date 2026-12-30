module

public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfTargetMajorant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the regularized rotation integrals

III.2A.2 and III.2B.3, `main.tex` lines 10594–10602 and 11128–11139.
The inverse radius is integrable, and the polar slices have zero measure.
-/

open Filter
open scoped Topology
open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer vanishing to the unregularized contraction. -/
theorem self_target_convergence (a : 𝔼) (ha : ‖a‖ = 1) {A B C : 𝕊 → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    let s := fun ξ : 𝕊 => 1 - ⟪(ξ : 𝔼), a⟫ ^ 2
    (∀ ε : ℝ, 0 < ε →
      (∫ ξ, (A ξ - (3 - s ξ ^ 2 / (s ξ ^ 2 + ε)) * B ξ + C ξ) /
        Real.sqrt (Real.sqrt (s ξ ^ 2 + ε)) ∂μ) = 0) →
    Integrable (fun ξ => (A ξ - 2 * B ξ + C ξ) / Real.sqrt (s ξ)) μ ∧
      (∫ ξ, (A ξ - 2 * B ξ + C ξ) / Real.sqrt (s ξ) ∂μ) = 0 := by
  intro s he
  obtain ⟨-, hp, hi⟩ := self_angular_poles a ha
  let F := fun (ε : ℝ) (ξ : 𝕊) => (A ξ - (3 - s ξ ^ 2 / (s ξ ^ 2 + ε)) * B ξ + C ξ) /
    Real.sqrt (Real.sqrt (s ξ ^ 2 + ε))
  let f := fun ξ => (A ξ - 2 * B ξ + C ξ) / Real.sqrt (s ξ)
  let b := fun ξ => (|A ξ| + 3 * |B ξ| + |C ξ|) / Real.sqrt (s ξ)
  have cs : Continuous s :=
    continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2)
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hc : Continuous (F ε) := by
      unfold F
      have hq : Continuous fun ξ => s ξ ^ 2 + ε := (cs.pow 2).add continuous_const
      have hr := (cs.pow 2).div hq (fun _ => by positivity)
      exact ((hA.sub ((continuous_const.sub hr).mul hB)).add hC).div hq.sqrt.sqrt
        (fun _ => by positivity)
    exact hc.aestronglyMeasurable
  have hb : Integrable b μ :=
    hi _ ((hA.abs.add (continuous_const.mul hB.abs)).add hC.abs)
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ξ ∂μ, ‖F ε ξ‖ ≤ b ξ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [hp] with ξ hξ
    exact self_target_majorant hξ hε _ _ _
  have hlim : ∀ᵐ ξ ∂μ, Tendsto (fun ε => F ε ξ) (𝓝[>] 0) (𝓝 (f ξ)) := by
    filter_upwards [hp] with ξ hξ
    exact self_target_limit hξ _ _ _
  have hzero : Tendsto (fun ε => ∫ ξ, F ε ξ ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (he ε hε).symm
  refine ⟨hi _ ((hA.sub (continuous_const.mul hB)).add hC), ?_⟩
  exact tendsto_nhds_unique
    (tendsto_integral_filter_of_dominated_convergence b hm h_bound hb hlim) hzero

end HarmonicMap
