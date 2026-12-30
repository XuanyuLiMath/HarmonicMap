module

public import HarmonicMap.SixSphere.SelfWHOneModes
public import HarmonicMap.SixSphere.SelfWHOneResidual
import HarmonicMap.SixSphere.SelfCylUnique
import HarmonicMap.SixSphere.SelfCylMass
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Removal of the first surviving mode

III.4F.2 of `main.tex`. Match the given round projection, and
evaluate the two low moments of the residual.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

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

local notation "𝓚" => sphericalHarmonic 5 1

/-- The low mode has the mass in (RE11) and leaves a residual orthogonal to both tests. -/
theorem self_wh_one_cut {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ q : 𝓛}
    {U V S : ℝ → 𝓗} {j : ℕ} (hl : 2 ≤ j) (hj : j ≤ 3) (hu : selfCylProfile e φ U)
    (hv : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (𝓚).starProjection (U t))
    (cv : ContinuousOn V (Icc (-1) 1))
    {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hW : ∀ k, selfCylProfile e ((sphericalHarmonic 6 k).starProjection φ) (W k))
    (hp : ∀ k, selfCylProfile e (p k) (fun z => (𝓚).starProjection (W k z)))
    (hz : ∀ k, k < j → p k = 0) (hm : p j ∈ sphericalHarmonic 6 j)
    (hS : selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ) S)
    (hq : selfCylProfile e q (fun z => (𝓚).starProjection (S z))) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => r t * (if j = 2 then t else t ^ 2 - 1 / 9)
    ∃ v ∈ 𝓚, (∫ t, ‖h t • v‖ ^ 2 ∂ν) = ‖q‖ ^ 2 ∧
      ∀ w ∈ 𝓚, (∫ t, r t * ⟪V t - h t • v, w⟫ ∂ν) = 0 ∧
        (∫ t, h t * ⟪V t - h t • v, w⟫ ∂ν) = 0 := by
  intro a ν r h
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨v, h₁, he⟩ := self_wh_one_modes hl hj hm (hp j)
    (fun _ _ => Submodule.starProjection_apply_mem _ _)
  have hs : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  refine ⟨v, h₁, ?_, fun w hw => ?_⟩
  · rw [← (self_cyl_mass hq).2]
    refine integral_congr_ae ?_
    filter_upwards [hs] with t ht
    rw [← self_cyl_unique (hW j) hS t ht, he t ht]
  let F := fun t => (⟪V t - h t • v, w⟫ : ℝ)
  have hn (n : ℕ) (hn : n + 1 ≤ j) : (∫ t, (t ^ n * r t) * F t ∂ν) = 0 := by
    refine Eq.trans ?_ (self_wh_one_residual hn hu hv hW hp hz hw)
    refine integral_congr_ae ?_
    filter_upwards [hs] with t ht
    rw [he t ht]
  have h₀ : (∫ t, r t * F t ∂ν) = 0 := by
    simpa only [pow_zero, one_mul] using hn 0 (by omega)
  refine ⟨h₀, ?_⟩
  by_cases hj' : j = 2
  · change (∫ t, h t * F t ∂ν) = 0
    have h' : h = fun t => t ^ 1 * r t := by
      funext t
      simp only [h, ite_eq_left hj', pow_one, mul_comm]
    rw [h']
    exact hn 1 hl
  have h' : h = fun t => t ^ 2 * r t - 1 / 9 * r t := by
    funext t
    simp only [h, ite_eq_right hj']
    ring
  have cr : Continuous r := by unfold r; fun_prop
  have ch : Continuous h := by rw [h']; fun_prop
  have cf : ContinuousOn F (Icc (-1) 1) :=
    (cv.sub (ch.continuousOn.smul continuousOn_const)).inner (𝕜 := ℝ) continuousOn_const
  have i₀ : Integrable (fun t => r t * F t) ν :=
    self_pair_integrable a ha (cr.continuousOn.mul cf)
  have i₂ : Integrable (fun t => t ^ 2 * r t * F t) ν :=
    self_pair_integrable a ha (((continuous_id.pow 2).mul cr).continuousOn.mul cf)
  change (∫ t, h t * F t ∂ν) = 0
  rw [h']
  simp_rw [sub_mul, mul_assoc (1 / 9 : ℝ)]
  rw [integral_sub i₂ (i₀.const_mul _), integral_const_mul, hn 2 (by omega), h₀,
    mul_zero, sub_zero]

end HarmonicMap
