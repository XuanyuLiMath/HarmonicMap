module

public import HarmonicMap.SixSphere.SelfHBZeroKinetic
public import HarmonicMap.SixSphere.SelfCylZonalLow
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfFEIntegrals
import HarmonicMap.SixSphere.SelfHBEvenDerivative
import Mathlib.Tactic.NormNum

/-!
# The even round energy of the angular mean

III.5C.1 and III.5H.1 of `main.tex`. Removing the round quadratic
from the angular zero column leaves the kinetic term in (SC3).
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

/-- The six angular means contribute the energy of the residual after degree two. -/
theorem self_hb_zero_round {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let _F := fun t => WithLp.toLp 2 (fun i => (Y t i + Y (-t) i) / 2)
    let D := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let _m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let g := fun t => D t - (21 / 4 * t * s t) • b
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let U := fun k ξ => (y k ξ + y k (-ξ)) / 2
    let V := fun k t => harmonicProj 5 0 (fun η : 𝕋 => U k (X t η))
    let W := fun k t => harmonicProj 5 0 (fun η : 𝕋 => fderiv ℝ (homExt (U k)) (X t η) a)
    let A := fun k t => (‖W k t‖ ^ 2 + sphericalEigenvalue 5 0 * ‖V k t‖ ^ 2) / s t
    let Z := fun k => (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * y k ξ ∂μ) ^ 2
    (∑ k, ∫ t, A k t ∂ν) - 14 * (∑ k, Z k) = ∫ t, ‖g t‖ ^ 2 / s t ∂ν := by
  intro B a ν s X Y H F D J m b g y U V W A Z
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have h := self_fe_profiles hu e f
  have hg : (∫ t, ‖g t‖ ^ 2 / s t ∂ν) = ∑ k, ∫ t, g t k ^ 2 / s t ∂ν :=
    (self_fe_integrals a ha (F := F) (D := D) (m := m) (b := b)
      (fun k => (h k).1) (fun k => (h k).2.1) 0
      (fun k => (h k).2.2.2.2.1) (fun k => (h k).2.2.2.2.2)).2.1
  rw [hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hA : (∫ t, A k t ∂ν) = ∫ t, D t k ^ 2 / s t ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one t).mp
      (sub_pos.mp ht))
    have hw : ‖W k t‖ ^ 2 = D t k ^ 2 := self_hb_zero_kinetic hu e f k t ht'
    dsimp only [A]
    rw [hw, show sphericalEigenvalue 5 0 = 0 by norm_num [sphericalEigenvalue],
      zero_mul, add_zero]
  have hZ : Z k = 3 / 16 * b k ^ 2 := (self_cyl_zonal_low hu a (f k.castSucc)).2
  have hb : 14 * (∫ t, (t ^ 2 - 1 / 7) * F t k ∂ν) = b k := (h k).2.2.2.2.2
  rw [hA, hZ]
  simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hb]
  exact self_hb_even_derivative a ha (F := fun t => F t k) (D := fun t => D t k)
    (h k).1 (h k).2.1 (h k).2.2.1

end HarmonicMap
