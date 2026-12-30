module

public import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The odd trace of the smooth link

III.4B.4–6, `main.tex` lines 14309–14548. The angular trace is at
most one at both heights. The odd part of the trace deficit is
therefore controlled by its even part.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μₛ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wr_trace_continuous (U : ℝ → 𝕋 → 𝔼) (Ω : 𝔽 → 𝔼)
    (hu : ContinuousOn U.uncurry (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)))
    (hΩ : Continuous Ω) :
    ContinuousOn (fun t => ∫ η, ⟪U t η, Ω (η : 𝔽)⟫ ∂σ) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let G := fun (t : J) (η : 𝕋) => ⟪U t η, Ω (η : 𝔽)⟫
  have cx : Continuous (fun q : J × 𝕋 => U q.1 q.2) :=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  have cg : Continuous G.uncurry :=
    cx.inner (hΩ.comp (continuous_subtype_val.comp continuous_snd))
  have ci := continuous_parametric_integral_of_continuous (μ := σ) cg isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : J => ∫ η, G t η ∂σ
  simpa only [setIntegral_univ] using ci

private theorem wr_trace_bound (U : 𝕋 → 𝔼) (L : 𝔽 →ₗᵢ[ℝ] 𝔼) (hn : ∀ η, ‖U η‖ = 1) :
    (∫ η, ⟪U η, L (η : 𝔽)⟫ ∂σ) ≤ 1 := by
  have hp : ∀ᵐ η ∂σ, ‖⟪U η, L (η : 𝔽)⟫‖ ≤ 1 := by
    refine ae_of_all _ fun η => ?_
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hn, L.norm_map, mem_sphere_zero_iff_norm.mp η.2, one_mul]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hp

/-- Continuity and domination by the even trace deficit for the profiles in (WR4). -/
theorem self_wr_four_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e g : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • g i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • g i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let _y := fun t => ∫ η, ⟪u (X t η), g (Fin.last 6)⟫ ∂σ
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let _b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μₛ)
    let h₀ := ε / M
    let H := fun t => (F (-t) - F t) / 2
    ContinuousOn H (Icc (-1) 1) ∧ (∀ᵐ t ∂ν, |H t| ≤ h₀ + h t) := by
  intro B a ν r X Ω F _y M ε h _b₀ h₀ H
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hb, hB, -⟩ := self_angular_frame e
  obtain ⟨L, hl, -⟩ := self_angular_frame g
  have hB' : ⇑B' = B := funext hb
  have hL : ⇑L = Ω := funext hl
  constructor
  · have cF : ContinuousOn F (Icc (-1) 1) := by
      have cu := (self_adjacent_continuous hu B' a hB ha).1
      rw [hB'] at cu
      exact wr_trace_continuous (fun t η => u (X t η)) Ω cu (hL ▸ L.continuous)
    have ch : ContinuousOn h (Icc (-1) 1) := (self_gp_trace hu hA).1
    have cH : ContinuousOn (fun t => 1 - h₀ - h t - F t) (Icc (-1) 1) :=
      (continuousOn_const.sub ch).sub cF
    refine cH.congr fun t _ => ?_
    dsimp only [H, h, h₀]
    ring
  · have hF (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) : F t ≤ 1 := by
      have hr : r t ^ 2 + t ^ 2 = 1 := by unfold r; rw [Real.sq_sqrt ht, sub_add_cancel]
      unfold F
      rw [← hL]
      refine wr_trace_bound (fun η => u (X t η)) L fun η => ?_
      unfold X
      rw [← hB']
      exact ((self_angular_smooth hu B' a hB ha _ _ hr).2 η η.2).2.1
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hp := hF t ht.le
    have hn := hF (-t) (by rw [neg_sq]; exact ht.le)
    dsimp only [H, h₀, h]
    rw [abs_le]
    constructor <;> linarith only [hp, hn]

end HarmonicMap
