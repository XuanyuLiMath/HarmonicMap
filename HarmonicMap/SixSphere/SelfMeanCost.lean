module

public import HarmonicMap.SixSphere.SelfMeanRotation
public import HarmonicMap.SixSphere.SelfMeanGradient
public import HarmonicMap.SixSphere.SelfMeanPolynomial
import HarmonicMap.Link.Array
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Two axial terms in the first mean correction

III.2B.1, `main.tex` lines 10830–10860 and 10903–10916. Compute
the cost of the weak correction and its mixed term with Z.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weak correction has the diagonal scalar cost and the indicated weak-coordinate error. -/
theorem self_mean_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    let s := fun ξ => 1 - z ξ ^ 2
    let D := fun ξ => 31.25 * w ξ ^ 2 + 20 * z ξ ^ 2 * s ξ * K ^ 2
    let B := fun ξ => 62.5 * w ξ + 20 * s ξ * K
    let Z := fun ξ => z ξ • b
    let Y := fun ξ => w ξ • b
    reducedTrace (d := 6) 6 (hShift 6) u Y 0 =
      6.25 * h ^ 2 + 27 / 49 * K ^ 2 + ∫ ξ : 𝕊, D ξ * y ξ ^ 2 ∂μ ∧
    2 * reducedBilin (d := 6) 6 (hShift 6) u Z 0 Y 0 =
      ∫ ξ : 𝕊, z ξ * B ξ * y ξ ^ 2 ∂μ := by
  intro z y w s D B Z Y
  let E := fun ξ => 4 * K ^ 2 * z ξ ^ 2 * s ξ + 6.25 * w ξ ^ 2
  let L := fun ξ => 2 * K * z ξ * s ξ + 6.25 * z ξ * w ξ
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  have cy : Continuous fun ξ : 𝕊 => y ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have cs : Continuous fun ξ : 𝕊 => s ξ := continuous_const.sub (cz.pow 2)
  obtain ⟨hw, hd⟩ := self_mean_gradient a ha h K
  have cw : Continuous fun ξ : 𝕊 => w ξ := continuous_sphere_restrict hw.continuousOn
  have ce : Continuous fun ξ : 𝕊 => E ξ :=
    ((continuous_const.mul (cz.pow 2)).mul cs).add (continuous_const.mul (cw.pow 2))
  have cl : Continuous fun ξ : 𝕊 => L ξ :=
    ((continuous_const.mul cz).mul cs).add ((continuous_const.mul cz).mul cw)
  obtain ⟨hE, hL⟩ := self_mean_polynomial a ha h K
  change (∫ ξ : 𝕊, E ξ ∂μ) = _ at hE
  change (∫ ξ : 𝕊, L ξ ∂μ) = _ at hL
  have hh : hShift 6 = 6.25 := by norm_num [hShift]
  constructor
  · have iE := integrable_sphere_of_continuous 6 _ ce
    have iD : Integrable (fun ξ : 𝕊 => D ξ * y ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _
        (((continuous_const.mul (cw.pow 2)).add
          (((continuous_const.mul (cz.pow 2)).mul cs).mul continuous_const)).mul (cy.pow 2))
    rw [← reducedBilin_diag, self_mean_rotation hu hharm b hb hw hw, ← hE,
      ← integral_add iE iD, hh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [gradInner_self, (hd ξ ξ.property).2.1]
    unfold E D s w y z
    ring
  · have hz := contDiffOn_homExt_inner_left a
    have iL : Integrable (fun ξ : 𝕊 => 2 * L ξ) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cl)
    have iB : Integrable (fun ξ : 𝕊 => z ξ * B ξ * y ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ ((cz.mul ((continuous_const.mul cw).add
        ((continuous_const.mul cs).mul continuous_const))).mul (cy.pow 2))
    rw [self_mean_rotation hu hharm b hb hz hw, hh, ← integral_const_mul]
    have h0 : (∫ ξ : 𝕊, 2 * L ξ ∂μ) = 0 := by rw [integral_const_mul, hL, mul_zero]
    rw [← zero_add (∫ ξ : 𝕊, z ξ * B ξ * y ξ ^ 2 ∂μ), ← h0, ← integral_add iL iB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [(hd ξ ξ.property).2.2]
    unfold B L s w y z
    ring

end HarmonicMap
