module

public import HarmonicMap.SixSphere.SelfCylInner
public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing against a separated coordinate

III.3B.3 and III.6A.1 of `main.tex`. Disintegrate the pairing against a linear
angular test. This is a moment of the original map, before displacement.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The unshifted coefficient in the direction of the ith angular coordinate. -/
theorem self_hr_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} {y : 𝔼 → ℝ} (hy : ⇑φ =ᵐ[μ] fun ξ => y ξ)
    {f : ℝ → ℝ} {v : 𝓗} (hp : selfCylProfile e ψ (fun z => f z • v))
    (i : Fin 6) (hv : ⇑v =ᵐ[σ] fun η => (η : 𝔽) i) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ⟪φ, ψ⟫ = ∫ z, f z * (∫ η, y (F z η) * (η : 𝔽) i ∂σ) ∂ν := by
  intro I a F ν
  obtain ⟨g, -, hg, hw⟩ := hp
  obtain ⟨B, hB, h₁, h₂⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let G := fun ξ => (⟪y ξ, g ξ⟫ : ℝ)
  have he : (fun ξ : 𝕊 => (⟪φ ξ, ψ ξ⟫ : ℝ)) =ᵐ[μ] fun ξ => G ξ := by
    filter_upwards [hy, hg] with ξ hp hq
    exact congrArg₂ (inner ℝ) hp hq
  have hi : Integrable (fun ξ : 𝕊 => G ξ) μ :=
    (L2.integrable_inner (𝕜 := ℝ) φ ψ).congr he
  have hc := (self_angular_fubini B a h₁ ha _ h₂ G hi).2
  rw [L2.inner_def, integral_congr_ae he, hc]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hw z hz', Lp.coeFn_smul (f z) v, hv] with η hh hs hv'
  have h : g (F z η) = f z * (η : 𝔽) i := by
    change (f z • v : 𝓗) η = g (F z η) at hh
    rw [← hh, hs, Pi.smul_apply, hv', smul_eq_mul]
  change G (B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a) = _
  rw [hB]
  change (⟪y (F z η), g (F z η)⟫ : ℝ) = _
  rw [h, Real.inner_apply]
  ring

end HarmonicMap
