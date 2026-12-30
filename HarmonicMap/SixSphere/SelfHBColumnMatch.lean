module

public import HarmonicMap.SixSphere.SelfHBRoundProfile
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Tactic.Linarith

/-!
# Mass and energy in the two angular profiles

III.5B.2 and III.6A.1 of `main.tex`. The even and odd round allocations split
into reflected angular modes with the corresponding sign on the derivative.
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

/-- Match the same smooth displacement and scaled derivative on every angular column. -/
theorem self_hb_column_match {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool)
    (i : ℕ) (hi : i ≠ 1 ∨ odd = false) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := (if odd then -1 else 1) * (-1 : ℝ) ^ i
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t l => harmonicProj 5 i (fun η : 𝕋 => F t η l)
    let X := fun t l => harmonicProj 5 i (fun η : 𝕋 => D t η l)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k => if odd then (fun ξ => (y k ξ - y k (-ξ)) / 2)
      else (fun ξ => (y k ξ + y k (-ξ)) / 2)
    let V := fun k t => harmonicProj 5 i (fun η : 𝕋 => H k (Z t η))
    let W := fun k t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H k)) (Z t η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let A := fun k t => (‖W k t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k t‖ ^ 2) / s t
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let E := fun t => ((∑ k, ‖X t k‖ ^ 2) + sphericalEigenvalue 5 i * M t) / s t
    (∑ k, ∫ t, ‖V k t‖ ^ 2 ∂ν) = (∫ t, M t ∂ν) ∧
      ((∀ k, Integrable (A k) ν) → Integrable E ν ∧
        (∑ k, ∫ t, A k t ∂ν) = ∫ t, E t ∂ν) := by
  intro B a r Z q d c F D x X y H V W ν s A M E
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ht : ∀ᵐ t ∂ν, t ∈ Ioo (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t h
    exact ⟨by nlinarith, by nlinarith⟩
  have hv (k : Fin 6) (t : ℝ) (h : t ∈ Ioo (-1 : ℝ) 1) : V k t = x t k :=
    (self_hb_round_profile hu e f k odd i hi).1 t (Ioo_subset_Icc_self h)
  have hw (k : Fin 6) (t : ℝ) (h : t ∈ Ioo (-1 : ℝ) 1) : W k t = X t k :=
    (self_hb_round_profile hu e f k odd i hi).2 t h
  constructor
  · have im (k) : Integrable (fun t => ‖x t k‖ ^ 2) ν := self_xo_integrable a ha
      ((continuousOn_pi.mp (self_ec_profile hu e f c i).1 k).norm.pow 2)
    unfold M
    rw [integral_finsetSum _ fun k _ => im k]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [ht] with t h
    rw [hv k t h]
  · intro hA
    have he : (fun t => ∑ k, A k t) =ᵐ[ν] E := by
      filter_upwards [ht] with t h
      have hv' (k) := hv k t h
      have hw' (k) := hw k t h
      simp only [A, E, M, hv', hw', ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    refine ⟨(integrable_finsetSum _ fun k _ => hA k).congr he, ?_⟩
    rw [← integral_congr_ae he, integral_finsetSum _ fun k _ => hA k]

end HarmonicMap
