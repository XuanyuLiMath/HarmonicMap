module

public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfWRMean
public import HarmonicMap.SixSphere.SelfWRParity
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfWRProfiles
import HarmonicMap.SixSphere.SelfZonalLow
import HarmonicMap.SixSphere.SelfZonalOrtho
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The odd remainder of the weak average

III.4A.5, `main.tex` lines 13945–13952. The first moment fixes the
linear projection. After removing it, the odd zonal coefficients from
degree three on give precisely the mass used in (RE7).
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

private theorem gp_odd_mass (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) (b : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let e₀ := fun t => (F t - F (-t)) / 2 - b * t
    (∫ t, t * F t ∂ν) = b / 7 →
    HasSum (fun i => selfZonalCoeff ν F (2 * i + 3) ^ 2) (∫ t, e₀ t ^ 2 ∂ν) := by
  intro ν e₀ hm
  let p := fun t => (F t + F (-t)) / 2
  obtain ⟨cp, -, -, ep, cg, -, -, og, hg⟩ := self_wr_profiles a ha hF hD hd b hm
  have h₁ : selfZonalCoeff ν e₀ 1 = 0 := by
    rw [(self_zonal_low ν e₀).2, show (∫ t, t * e₀ t ∂ν) = 0 from hg, mul_zero]
  have hs : HasSum (fun i => selfZonalCoeff ν e₀ (2 * i + 1) ^ 2) (∫ t, e₀ t ^ 2 ∂ν) :=
    self_wr_odd_mass a ha cg og
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one, Nat.mul_zero, Nat.zero_add, h₁,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
  let g := fun t => 1 * F t + (-1) * p t
  have hcg : ContinuousOn g (Icc (-1) 1) :=
    (continuousOn_const.mul hF).add (continuousOn_const.mul cp)
  have he : e₀ = fun t => 1 * g t + (-b * selfZonalC 0) * selfZonal 1 t := by
    funext t
    unfold e₀ g p
    rw [selfZonal]
    have hc := (self_zonal_c_pos 0).ne'
    field_simp
    ring
  refine ht.congr_fun fun i => ?_
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
  have hz : selfZonalCoeff ν p (2 * i + 3) = 0 :=
    (self_zonal_even a ha ep _ ⟨i + 1, by omega⟩).1
  have h₀ : selfZonalCoeff ν (selfZonal 1) (2 * i + 3) = 0 :=
    (self_zonal_ortho a ha 1 _).trans (ite_eq_right (by omega))
  have hl : selfZonalCoeff ν g (2 * i + 3) = selfZonalCoeff ν F (2 * i + 3) := by
    have h := self_zonal_linear a ha hF (g := p) cp 1 (-1) (2 * i + 3)
    change selfZonalCoeff ν g _ = 1 * selfZonalCoeff ν F _ + -1 * selfZonalCoeff ν p _ at h
    rwa [hz, mul_zero, add_zero, one_mul] at h
  have h := self_zonal_linear a ha hcg (self_zonal_continuous 1).continuousOn
    1 (-b * selfZonalC 0) (2 * i + 3)
  rw [← he] at h
  change selfZonalCoeff ν e₀ _ = 1 * selfZonalCoeff ν g _ +
    (-b * selfZonalC 0) * selfZonalCoeff ν (selfZonal 1) _ at h
  rw [h₀, mul_zero, add_zero, one_mul, hl] at h
  rw [h]

/-- The odd zonal mass beginning at degree three is the squared norm of e₀. -/
theorem self_gp_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let e₀ := fun t => (F t - F (-t)) / 2 - α (Fin.last 6) * t
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫ ∂μ
    HasSum (fun i => Z (2 * i + 3) ^ 2) (∫ t, e₀ t ^ 2 ∂ν) := by
  intro B a ν r X y F e₀ Z
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hF, hD, hd⟩ := self_wr_regular hu e f
  have hs := gp_odd_mass a ha hF hD hd (α (Fin.last 6)) (self_wr_mean hu hA hF).1
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hZ (j : ℕ) : Z j = selfZonalCoeff ν F j := by
    let G := fun ξ : 𝔼 => selfZonal j ⟪ξ, a⟫ * ⟪u ξ, f (Fin.last 6)⟫
    have cg : Continuous fun ξ : 𝕊 => G ξ :=
      ((self_zonal_continuous j).comp cz).mul (cu.inner continuous_const)
    have hi := (self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
    rw [hB'] at hi
    refine hi.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    change (∫ η, G (X t η) ∂σ) = selfZonal j t * ∫ η, y t η ∂σ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [G, y]
    rw [hX]
  exact hs.congr_fun fun i => congrArg (fun x : ℝ => x ^ 2) (hZ (2 * i + 3))

end HarmonicMap
