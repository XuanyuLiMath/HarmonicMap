module

public import HarmonicMap.SixSphere.SelfCylMean
import HarmonicMap.SixSphere.SelfCylMass
import HarmonicMap.SixSphere.SelfZonalParseval
import HarmonicMap.SixSphere.SelfWHZonal
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Analysis.L2Parseval

/-!
# Zonal mass of one round harmonic

III.4E.3 of `main.tex`. Distinct round degrees are orthogonal.
Consequently the angular mean of a pure degree has only one
height coefficient in the zonal Parseval identity.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Angular averaging recovers the squared zonal coefficient of a pure degree. -/
theorem self_cyl_zonal {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {j : ℕ} {φ p : 𝓛} {U : ℝ → 𝓗}
    (hφ : φ ∈ sphericalHarmonic 6 j) (h : selfCylProfile e φ U)
    (hp : selfCylProfile e p (fun t => (sphericalHarmonic 5 0).starProjection (U t))) :
    ‖p‖ ^ 2 = (∫ ξ, selfZonal j ⟪(ξ : 𝔼), e (Fin.last 6)⟫ * φ ξ ∂μ) ^ 2 := by
  let a := e (Fin.last 6)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨F, cF, hm, he⟩ := self_cyl_mean h
  have hmass : ‖p‖ ^ 2 = ∫ t, F t ^ 2 ∂ν := by
    refine (self_cyl_mass hp).2.symm.trans (integral_congr_ae ?_)
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact hm t (abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le))
  obtain ⟨P, hP, -, -, -, hdeg, -, -⟩ := self_wh_zonal a ha
  have hzero : ∀ i ∉ ({j} : Finset ℕ), selfZonalCoeff ν F i ^ 2 = 0 := by
    intro i hi
    have hij : i ≠ j := by simpa only [Finset.mem_singleton] using hi
    have ho : ⟪P i, φ⟫ = 0 :=
      sphericalHarmonic_orthogonalFamily 6 hij ⟨P i, hdeg i⟩ ⟨φ, hφ⟩
    have hc : selfZonalCoeff ν F i = 0 := by
      rw [he]
      exact (inner_eq_integral_of_aeeq (P i) φ (hP i) Filter.EventuallyEq.rfl).symm.trans ho
    rw [hc, zero_pow (by decide : 2 ≠ 0)]
  have hs := (self_zonal_parseval a ha cF).unique (hasSum_sum_of_ne_finset_zero hzero)
  rw [Finset.sum_singleton, he] at hs
  exact hmass.trans hs

end HarmonicMap
