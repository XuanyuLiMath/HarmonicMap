module

public import HarmonicMap.SixSphere.SelfOddWeakZonal
import HarmonicMap.SixSphere.SelfWHZonal
import HarmonicMap.SixSphere.SelfFlipDegree
import HarmonicMap.SixSphere.SelfOddVanish
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Identification of the cubic in the weak budget

III.4A.5, `main.tex` lines 13949–13954. The coefficient of the
unprojected component equals that used in (RE7), and its square
can be removed from the odd part of the projected cubic.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The same normalized coefficient on both sides of the harmonic projection. -/
theorem self_gp_projected {a : 𝔼} (ha : ‖a‖ = 1) (j : ℕ) (g : 𝕊 → ℝ)
    (hg : MemLp g 2 μ) :
    (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * harmonicProj 6 j g ξ ∂μ) =
      ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * g ξ ∂μ := by
  obtain ⟨P, he, -, -, -, hp, -⟩ := self_wh_zonal a ha
  rw [← inner_eq_integral_of_aeeq (P j) (harmonicProj 6 j g) (he j) Filter.EventuallyEq.rfl,
    harmonicProj_of_ae_eq hg.coeFn_toLp.symm, inner_starProjection_of_mem (hp j),
    inner_eq_integral_of_aeeq _ _ (he j) hg.coeFn_toLp]

/-- The residual degree-three mass of odd radial parity is nonnegative. -/
theorem self_gp_cubic (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) :
    let a := e (Fin.last 6)
    let q := (2 : ℝ)⁻¹ • (φ - T φ)
    (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2 ≤ ‖q‖ ^ 2 := by
  intro a q
  let p := (2 : ℝ)⁻¹ • (φ + T φ)
  have hd := fun j => (self_flip_degree e hT h₀ hm j).2.2
  have ht := (self_flip_degree e hT h₀ hm 3).1 _ hφ
  have hq : q ∈ sphericalHarmonic 6 3 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hφ ht)
  have he : T p = p := by unfold p; rw [map_smul, map_add, hT, add_comm]
  have h : φ = p + q := by
    unfold p q
    rw [← smul_add, show (φ + T φ) + (φ - T φ) = φ + φ by abel,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  let F := fun ψ => dirStep 6 0 a (dirStep 6 1 a (dirStep 6 2 a ψ))
  have hF : F φ = F q := by
    have hz : F p = 0 := (self_odd_vanish_even e h₀ hd he).2
    calc
      F φ = F (p + q) := congrArg F h
      _ = F p + F q := by simp only [F, map_add]
      _ = F q := by rw [hz, zero_add]
  have hz : (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2 =
      (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * q ξ ∂μ) ^ 2 :=
    (self_odd_weak_zonal e hφ).symm.trans
      ((congrArg (fun x => 693 / 4 * ‖x‖ ^ 2) hF).trans (self_odd_weak_zonal e hq))
  obtain ⟨P, hP, hn, -⟩ := self_wh_zonal a (e.norm_eq_one _)
  rw [hz, ← inner_eq_integral_of_aeeq (P 3) q (hP 3) Filter.EventuallyEq.rfl]
  have hh := sq_nonneg ‖q - ⟪P 3, q⟫ • P 3‖
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (P 3),
    norm_smul ⟪P 3, q⟫ (P 3),
    Real.norm_eq_abs, mul_pow, sq_abs, hn] at hh
  linarith only [hh]

end HarmonicMap
