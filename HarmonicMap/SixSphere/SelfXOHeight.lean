module

public import HarmonicMap.SixSphere.SelfWHRound
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.ParityParts

/-!
# Height coefficients in an arbitrary target direction

III.4D.3, (4D.2) of `main.tex`. Angular averaging retains the zonal
coefficient of each round degree, whose square is bounded by the mass
of that degree in the same target component.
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

/-- The averaged component is continuous through both poles and satisfies the zonal mass bound. -/
theorem self_xo_height {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), b⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    ContinuousOn F (Icc (-1) 1) ∧
      (∀ j, selfZonalCoeff ν F j = ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, b⟫ ∂μ) ∧
      ∀ j, selfZonalCoeff ν F j ^ 2 ≤ harmonicComponentSq 6 j (fun ξ => ⟪u ξ, b⟫) := by
  intro B a ν r X y F
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  have cx := (self_adjacent_continuous hu B' a h ha).1
  rw [hB'] at hz cx
  have cf : ContinuousOn F (Icc (-1) 1) :=
    self_aw_mean (g := y) (cx.inner (𝕜 := ℝ) (continuousOn_const (c := b)))
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cb : Continuous fun ξ : 𝕊 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have he (j : ℕ) : selfZonalCoeff ν F j = ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, b⟫ ∂μ := by
    let G := fun ξ : 𝔼 => selfZonal j ⟪ξ, a⟫ * ⟪u ξ, b⟫
    have cg : Continuous fun ξ : 𝕊 => G ξ := ((self_zonal_continuous j).comp cz).mul cb
    have hi := (self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
    rw [hB'] at hi
    refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans hi.symm
    change selfZonal j t * (∫ η, y t η ∂σ) = ∫ η, G (X t η) ∂σ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [G, y]
    rw [hX]
  refine ⟨cf, he, fun j => ?_⟩
  rw [he]
  exact (self_wh_round ha (fun ξ => ⟪u ξ, b⟫) (memLp_of_continuous_sphere cb)).1 j

end HarmonicMap
