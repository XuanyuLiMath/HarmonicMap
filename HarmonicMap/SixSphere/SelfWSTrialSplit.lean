module

public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Splitting the angular integrals of (W7)

III.4G.4 of `main.tex`. The charge with the squared axial coefficient
is a linear combination of two round moments.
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
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- Separate the four brackets before integrating in height. -/
theorem self_ws_trial_split (n : 𝔼) (hn : ‖n‖ = 1) (α : ℝ)
    {S R Z L : ℝ → 𝕋 → ℝ} (cs : ContinuousOn S.uncurry 𝕂) (cr : ContinuousOn R.uncurry 𝕂)
    (cz : ContinuousOn Z.uncurry 𝕂) (cl : ContinuousOn L.uncurry 𝕂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let I := fun (g : ℝ → 𝕋 → ℝ) z => ∫ η, g z η ∂σ
    Integrable (I S) ν ∧
      (∫ z, ∫ η, S z η + R z η - α ^ 2 * Z z η - 2 * α * L z η ∂σ ∂ν) =
      (∫ z, I S z ∂ν) + (∫ z, I R z ∂ν) - α ^ 2 * (∫ z, I Z z ∂ν) -
      2 * α * (∫ z, I L z ∂ν) := by
  intro ν I
  have h {g : ℝ → 𝕋 → ℝ} (hg : ContinuousOn g.uncurry 𝕂) :
      Integrable (I g) ν ∧ ∀ᵐ z ∂ν, Integrable (g z) σ := by
    have hi := self_adjacent_integrable n hn hg
    exact ⟨hi.integral_prod_left, hi.prod_right_ae⟩
  obtain ⟨is, hs⟩ := h cs
  obtain ⟨ir, hr⟩ := h cr
  obtain ⟨iz, hz⟩ := h cz
  obtain ⟨il, hl⟩ := h cl
  have h₁ : Integrable (fun z => I S z + I R z) ν := is.add ir
  have h₂ : Integrable (fun z => I S z + I R z - α ^ 2 * I Z z) ν := h₁.sub (iz.const_mul _)
  refine ⟨is, ?_⟩
  rw [← integral_add is ir, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h₁ (iz.const_mul _), ← integral_sub h₂ (il.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hs, hr, hz, hl] with z iS iR iZ iL
  have j₁ : Integrable (fun η => S z η + R z η) σ := iS.add iR
  have j₂ : Integrable (fun η => S z η + R z η - α ^ 2 * Z z η) σ := j₁.sub (iZ.const_mul _)
  rw [integral_sub j₂ (iL.const_mul _), integral_sub j₁ (iZ.const_mul _),
    integral_add iS iR, integral_const_mul, integral_const_mul]

/-- Undo the angular substitution in the axial potential. -/
theorem self_ws_trial_moment {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : 𝔼) :
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => G (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • n
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    (∫ z, ∫ η, (5 + 26.25 * z ^ 2) * y (X z η) ^ 2 ∂σ ∂ν) =
      5 * (∫ ξ, y ξ ^ 2 ∂μ) + 26.25 * (∫ ξ, (⟪(ξ : 𝔼), n⟫ * y ξ) ^ 2 ∂μ) := by
  intro n G ν X y
  have cy : Continuous (fun ξ : 𝕊 => y ξ) :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have cn : Continuous (fun _ : 𝕊 => n) := continuous_const
  have i₁ : Integrable (fun ξ : 𝕊 => y ξ ^ 2) μ := integrable_sphere_of_continuous 6 _ (cy.pow 2)
  have i₂ : Integrable (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ * y ξ) ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((continuous_subtype_val.inner (𝕜 := ℝ) cn).mul cy).pow 2)
  obtain ⟨B, P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  let W := fun ξ : 𝔼 => 5 * y ξ ^ 2 + 26.25 * (⟪ξ, n⟫ * y ξ) ^ 2
  have iw : Integrable (fun ξ : 𝕊 => W ξ) μ := (i₁.const_mul _).add (i₂.const_mul _)
  have he := (self_angular_fubini B n h (e.norm_eq_one _) P hp W iw).2
  rw [show ⇑B = G from funext hB] at he hz
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun η => ?_))
  change (5 + 26.25 * z ^ 2) * y (X z η) ^ 2 = W (X z η)
  have ht : ⟪X z η, n⟫ = z := hz _ _
  unfold W
  rw [ht]
  ring

end HarmonicMap
