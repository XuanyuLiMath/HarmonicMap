module

public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfWRParity
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfZonalCoeff
import Mathlib.Tactic.Ring

/-!
# Odd height coefficients in the weak component

III.4A.4, `main.tex` lines 13849–13886. After angular averaging,
multiplying by height sends the even profile to the odd modes.
Their squared coefficients give exactly the weak term in (4A.3).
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

private theorem wh_weak_mass (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := fun t => (F t + F (-t)) / 2
    HasSum (fun i => selfZonalCoeff ν (fun t => t * F t) (2 * i + 1) ^ 2)
      (∫ t, (t * p t) ^ 2 ∂ν) := by
  intro ν p
  have hr : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    hF.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hp : ContinuousOn p (Icc (-1) 1) := (hF.add hr).div_const 2
  have ho (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : -t * p (-t) = -(t * p t) := by
    unfold p
    rw [neg_neg, add_comm (F (-t)), neg_mul]
  let g := fun t => 1 * (t * F t) + (-1) * (t * p t)
  have he (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : g (-t) = g t := by
    unfold g p
    rw [neg_neg]
    ring
  have hs := self_wr_odd_mass a ha (f := fun t => t * p t) (continuousOn_id.mul hp) ho
  refine hs.congr_fun fun i => ?_
  have hz : selfZonalCoeff ν g (2 * i + 1) = 0 :=
    (self_zonal_even a ha he _ ⟨i, rfl⟩).1
  unfold g ν at hz
  rw [self_zonal_linear a ha (f := fun t => t * F t) (g := fun t => t * p t)
    (continuousOn_id.mul hF) (continuousOn_id.mul hp), one_mul, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at hz
  exact congrArg (fun x : ℝ => x ^ 2) hz

/-- Odd zonal coefficients of height times the weak component account for the
entire squared norm of height times its even angular average. -/
theorem self_wh_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let p := fun t => (F t + F (-t)) / 2
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ *
      (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ∂μ
    HasSum (fun i => Z (2 * i + 1) ^ 2) (∫ t, (t * p t) ^ 2 ∂ν) := by
  intro B a ν r X y F p Z
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hF : ContinuousOn F (Icc (-1) 1) := (self_wr_regular hu e f).1
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hZ (j : ℕ) : Z j = selfZonalCoeff ν (fun t => t * F t) j := by
    let G := fun ξ : 𝔼 => selfZonal j ⟪ξ, a⟫ * (⟪ξ, a⟫ * ⟪u ξ, f (Fin.last 6)⟫)
    have cg : Continuous fun ξ : 𝕊 => G ξ :=
      ((self_zonal_continuous j).comp cz).mul (cz.mul (cu.inner continuous_const))
    have hi := (self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
    rw [hB'] at hi
    refine hi.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    change (∫ η, G (X t η) ∂σ) = selfZonal j t * (t * ∫ η, y t η ∂σ)
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [G, y]
    rw [hX]
  exact (wh_weak_mass a ha hF).congr_fun fun i => congrArg (fun x : ℝ => x ^ 2) (hZ (2 * i + 1))

end HarmonicMap
