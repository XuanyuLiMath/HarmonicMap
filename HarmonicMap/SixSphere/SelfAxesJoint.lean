module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfAdjacentLength
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Calculus.HomExt

/-!
# Integrability for the angular contribution of the spread

III.2B.3, `main.tex` lines 11154–11178. The two angular test
functions extend continuously over the full cylinder. Work on
the closed height interval for integrability, and on its interior
for the slice identities.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

/-- Joint angular integrability for arbitrary continuous polynomial tests. -/
theorem self_axes_joint {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (a' : 𝔼) (h' : ∀ w, ⟪C w, a'⟫ = (0 : ℝ)) (ha' : ‖a'‖ = 1)
    {H : 𝔽 → 𝔽} {θ : 𝔽 → ℝ} (hH : Continuous H) (hθ : Continuous θ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    Integrable (fun q : ℝ × 𝕋 => r q.1 * ⟪Q q.1 q.2, H q.2⟫) (ν.prod σ) ∧
      Integrable (fun q : ℝ × 𝕋 => r q.1 * (θ q.2 * N q.1 q.2)) (ν.prod σ) ∧
      ∀ᵐ t ∂ν, Continuous (fun η : 𝕋 => Q t η) ∧
        ∀ η : 𝕋, ⟪(η : 𝔽), Q t η⟫ + N t η / 2 = 0 := by
  intro ν r F U p₀ y Q N
  have cU : ContinuousOn (fun q : ℝ × 𝕋 => U q.1 q.2) 𝕂 :=
    (self_adjacent_continuous hu B a h ha).1
  have cw : Continuous (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) := continuous_subtype_val.comp continuous_snd
  have cr : ContinuousOn (fun q : ℝ × 𝕋 => r q.1) 𝕂 :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
  have cQ : ContinuousOn (fun q : ℝ × 𝕋 => Q q.1 q.2) 𝕂 :=
    (C.toContinuousLinearMap.adjoint.continuous.comp_continuousOn cU).sub cw.continuousOn
  have cN : ContinuousOn (fun q : ℝ × 𝕋 => N q.1 q.2) 𝕂 :=
    (cQ.norm.pow 2).add ((cU.inner (𝕜 := ℝ) continuousOn_const).pow 2)
  refine ⟨self_adjacent_integrable a ha (cr.mul (cQ.inner (𝕜 := ℝ) (hH.comp cw).continuousOn)),
    self_adjacent_integrable a ha (cr.mul ((hθ.comp cw).continuousOn.mul cN)), ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hr : r t ^ 2 + t ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt ht.le, sub_add_cancel]
  obtain ⟨hu', hs⟩ := self_angular_smooth hu B a h ha _ _ hr
  have ct : Continuous (fun η : 𝕋 => U t η) :=
    continuous_sphere_restrict hu'.continuousOn
  refine ⟨(C.toContinuousLinearMap.adjoint.continuous.comp ct).sub continuous_subtype_val,
    fun η => ?_⟩
  obtain ⟨hl, -, he⟩ := self_adjacent_length C a' h' ha' (U t η) η
    (hs η η.2).2.1 (mem_sphere_zero_iff_norm.mp η.2)
  change ⟪(η : 𝔽), Q t η⟫ = _ at he
  rw [he]
  exact hl

end HarmonicMap
