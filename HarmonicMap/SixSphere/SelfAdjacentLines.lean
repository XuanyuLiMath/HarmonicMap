module

public import HarmonicMap.SixSphere.SelfAdjacentLinear
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Calculus.HomExt

/-!
# Linear terms of the strong correction on the cylinder

III.2B.3, `main.tex` lines 11106–11123. Evaluate the linear
terms on each sphere, allowing continuous radial profiles.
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

/-- The two angular moments control the full linear part of (2B.2). -/
theorem self_adjacent_lines {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (j : 𝔽) {k : ℝ → ℝ} {V E : ℝ → 𝔽}
    (hk : Continuous k) (hv : Continuous V) (he : Continuous E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let Q := fun t w => p₀ t w - w
    let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
    let f := fun t => ∫ η : 𝕋, Q t η ∂σ
    let G₁ := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let Lin := fun t w => k t * ⟪Q t w, j⟫ +
      (⟪Q t w, V t⟫ + ⟪w, E t⟫ * (g₀ t w - 1))
    Integrable (fun q : ℝ × 𝕋 => Lin q.1 q.2) (ν.prod σ) ∧
      ∀ᵐ t ∂ν, (∫ η : 𝕋, Lin t η ∂σ) =
        k t * ⟪f t, j⟫ + (⟪f t, V t⟫ + ⟪G₁ t, E t⟫) := by
  intro ν r F U p₀ Q g₀ f G₁ Lin
  have cU : ContinuousOn (fun q : ℝ × 𝕋 => U q.1 q.2) 𝕂 :=
    (self_adjacent_continuous hu B a h ha).1
  have cw : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cp : ContinuousOn (fun q : ℝ × 𝕋 => p₀ q.1 q.2) 𝕂 :=
    C.toContinuousLinearMap.adjoint.continuous.comp_continuousOn cU
  have cQ : ContinuousOn (fun q : ℝ × 𝕋 => Q q.1 q.2) 𝕂 := cp.sub cw
  constructor
  · refine self_adjacent_integrable a ha ?_
    exact (((hk.comp continuous_fst).continuousOn).mul
      (cQ.inner (𝕜 := ℝ) continuousOn_const)).add
      ((cQ.inner (𝕜 := ℝ) (hv.comp continuous_fst).continuousOn).add
        ((cw.inner (𝕜 := ℝ) (he.comp continuous_fst).continuousOn).mul
          ((cw.inner (𝕜 := ℝ) cp).sub continuousOn_const)))
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hr : r t ^ 2 + t ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt ht.le, sub_add_cancel]
  have ct : Continuous (fun η : 𝕋 => U t η) :=
    continuous_sphere_restrict (self_angular_smooth hu B a h ha _ _ hr).1.continuousOn
  have cq : Continuous (fun η : 𝕋 => Q t η) :=
    (C.toContinuousLinearMap.adjoint.continuous.comp ct).sub continuous_subtype_val
  refine Eq.trans ?_ (self_adjacent_linear (b := Q t) cq j (V t) (E t) (k t)).2
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  have hg : ⟪(η : 𝔽), Q t η⟫ = g₀ t η - 1 := by
    unfold Q g₀
    rw [inner_sub_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2, one_pow]
  simp only [Lin, hg]

end HarmonicMap
