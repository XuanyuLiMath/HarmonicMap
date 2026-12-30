module

public import HarmonicMap.SixSphere.SelfNLJoin
public import HarmonicMap.SixSphere.SelfNHBoundHBB
public import HarmonicMap.SixSphere.SelfNHBoundHBV
public import HarmonicMap.SixSphere.SelfNHBoundHVV
public import HarmonicMap.SixSphere.SelfNHBoundNBV
public import HarmonicMap.SixSphere.SelfNHBoundRBB
public import HarmonicMap.SixSphere.SelfNHBoundRBV
public import HarmonicMap.SixSphere.SelfNHBoundRVV
import Mathlib.Tactic.NormNum

/-!
# The seven low products

III.7B.5 of `main.tex`. Use the full signed coefficient for the mixed
term. Only matrix rows carry the factor 1 / √6.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

private theorem nm_low {ν : Measure ℝ} {F : ℝ → ℝ} (hf : Continuous F)
    {a b c d e f u : ℝ} (h : selfNHTable ν F a b c d e f u) (hu : 0 ≤ u) :
    ∃ x, selfNFWithin x a b c d e f ∧ selfNLBound ν F x u :=
  ⟨selfNLProj ν F, ⟨h.1, h.2.1, h.2.2.1⟩, hf.continuousOn, rfl, hu, h.2.2.2⟩

/-- The HBB coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_hbb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x 36.5 37.5 (-0.04) 0.96 (-1.766) (-1.706) ∧
      selfNLBound ν (selfMYRadial selfNHHBB 1) x 0.41 := by
  intro ν
  refine nm_low ?_ (self_nh_hbb a ha) (by norm_num)
  have h : Continuous selfNHHBB := by unfold selfNHHBB; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The HBV coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_hbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x (-66.2) (-65.2) (-10.72) (-9.72) (-1.836) (-1.776) ∧
      selfNLBound ν (selfMYRadial selfNHHBV 1) x 0.79 := by
  intro ν
  refine nm_low ?_ (self_nh_hbv a ha) (by norm_num)
  have h : Continuous selfNHHBV := by unfold selfNHHBV; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The HVV coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_hvv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x (-10.2) (-9.2) (-1.97) (-0.97) (-0.492) (-0.432) ∧
      selfNLBound ν (selfMYRadial selfNHHVV 1) x 0.27 := by
  intro ν
  refine nm_low ?_ (self_nh_hvv a ha) (by norm_num)
  have h : Continuous selfNHHVV := by unfold selfNHHVV; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The NBV coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_nbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x 51.16 52.16 2.3 3.3 (-0.92) (-0.86) ∧
      selfNLBound ν (selfMYRadial selfNHNBV (Real.sqrt 6)⁻¹) x 0.44 := by
  intro ν
  refine nm_low ?_ (self_nh_nbv a ha) (by norm_num)
  have h : Continuous selfNHNBV := by unfold selfNHNBV; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The RBB coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_rbb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x (-7.9) (-6.9) 23.5 24.5 4.392 4.452 ∧
      selfNLBound ν (selfMYRadial selfNHRBB (Real.sqrt 6)⁻¹) x 2.64 := by
  intro ν
  refine nm_low ?_ (self_nh_rbb a ha) (by norm_num)
  have h : Continuous selfNHRBB := by unfold selfNHRBB; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The RBV coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_rbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x 25.96 26.96 16.11 17.11 3.95 4.01 ∧
      selfNLBound ν (selfMYRadial selfNHRBV (Real.sqrt 6)⁻¹) x 2.4 := by
  intro ν
  refine nm_low ?_ (self_nh_rbv a ha) (by norm_num)
  have h : Continuous selfNHRBV := by unfold selfNHRBV; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

/-- The RVV coefficient in (7B.5) with its signed projections and remaining norm. -/
theorem self_nm_rvv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x, selfNFWithin x 18 19 1.52 2.52 0.839 0.899 ∧
      selfNLBound ν (selfMYRadial selfNHRVV (Real.sqrt 6)⁻¹) x 0.54 := by
  intro ν
  refine nm_low ?_ (self_nh_rvv a ha) (by norm_num)
  have h : Continuous selfNHRVV := by unfold selfNHRVV; fun_prop
  exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
