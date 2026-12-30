module

public import HarmonicMap.SixSphere.SelfXYCap
public import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement on the matched frame

III.4C.1, `main.tex` lines 14583–14591. Both unit vectors give
the exact displacement identity and the interval for the trace loss.
Use the matched diagonal moments to evaluate its radius integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem xy_deficit_slice (U : 𝕋 → 𝔼) (L : 𝔽 →ₗᵢ[ℝ] 𝔼) (cu : Continuous U)
    (hu : ∀ η, ‖U η‖ = 1) :
    let H := 1 - (∫ η, ⟪U η, L (η : 𝔽)⟫ ∂σ)
    (∫ η, ‖U η - L (η : 𝔽)‖ ^ 2 ∂σ) = 2 * H ∧ (0 ≤ H ∧ H ≤ 2) := by
  intro H
  have hn (η : 𝕋) : ‖L η‖ = 1 := by rw [L.norm_map, mem_sphere_zero_iff_norm.mp η.2]
  have hi : Integrable (fun η => ⟪U η, L (η : 𝔽)⟫) σ := integrable_sphere_of_continuous 5 _
    (cu.inner (𝕜 := ℝ) (L.continuous.comp continuous_subtype_val))
  have h : |∫ η, ⟪U η, L (η : 𝔽)⟫ ∂σ| ≤ 1 := by
    have hc : ∀ᵐ η ∂σ, ‖⟪U η, L (η : 𝔽)⟫‖ ≤ 1 := by
      refine ae_of_all _ fun η => (norm_inner_le_norm _ _).trans ?_
      rw [hu, hn, one_mul]
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hc
  unfold H
  refine ⟨?_, sub_nonneg.mpr (abs_le.mp h).2, by linarith only [(abs_le.mp h).1]⟩
  calc
    _ = ∫ η, 2 - 2 * ⟪U η, L (η : 𝔽)⟫ ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      dsimp only
      rw [norm_sub_sq_real, hu, hn]
      ring
    _ = _ := by
      rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      ring

/-- The full squared displacement is twice the trace deficit and is less than .0728. -/
theorem self_xy_deficit {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let X := fun (t : ℝ) (η : 𝕋) => B (r t • (η : 𝔽)) + t • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    let N := fun t => ∫ η, ‖u (X t η) - Ω (η : 𝔽)‖ ^ 2 ∂σ
    ε < 0.01865 →
    Integrable N ν ∧ (∀ᵐ t ∂ν, N t = 2 * (1 - F t)) ∧ (∫ t, N t ∂ν) < 0.0728 := by
  intro B a ν r X Ω F ε N he
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let H := fun t => 1 - F t
  obtain ⟨cF, hF⟩ := self_gp_trace_weighted hu hA
  have ch : ContinuousOn H (Icc (-1) 1) := continuousOn_const.sub cF
  have hi : Integrable H ν := self_pair_integrable a ha ch
  have hr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hw : (∫ t, r t * H t ∂ν) = ε := by
    have ir : Integrable r ν := self_pair_integrable a ha hr.continuousOn
    have iw : Integrable (fun t => r t * F t) ν :=
      self_pair_integrable a ha (hr.continuousOn.mul cF)
    simp only [H, mul_sub, mul_one]
    rw [integral_sub ir iw, (self_gap_radius a ha).1]
    exact congrArg (75 * Real.pi / 256 - ·) hF
  have hp : ∀ᵐ t ∂ν, N t = 2 * H t ∧ (0 ≤ H t ∧ H t ≤ 2) := by
    obtain ⟨B', hb, hB, -⟩ := self_angular_frame e
    obtain ⟨L, hl, -⟩ := self_angular_frame f
    have hB' : ⇑B' = B := funext hb
    have hL : ⇑L = Ω := funext hl
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : r t ^ 2 + t ^ 2 = 1 := by unfold r; rw [Real.sq_sqrt ht.le, sub_add_cancel]
    obtain ⟨hu', hn⟩ := self_angular_smooth hu B' a hB ha _ _ ht'
    rw [hB'] at hu' hn
    unfold N H F
    rw [← hL]
    exact xy_deficit_slice (fun η => u (X t η)) L (continuous_sphere_restrict hu'.continuousOn)
      fun η => (hn η η.2).2.1
  have hh := self_xy_cap a ha ch (hp.mono fun t ht => ht.2) (hw.trans_lt he)
  have heq : N =ᵐ[ν] fun t => 2 * H t := hp.mono fun _ ht => ht.1
  refine ⟨(hi.const_mul 2).congr heq.symm, heq, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul]
  linarith only [hh]

end HarmonicMap
