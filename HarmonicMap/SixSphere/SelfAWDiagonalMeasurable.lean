module

public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.Defs.SelfWRDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Measurability of a single diagonal mode

III.4C.2 of `main.tex`. Replace the parity product by a difference
of squares before restricting to the set of nonpolar heights.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- Measurability for the signed height law, allowing the two pole singularities. -/
theorem self_aw_diagonal_measurable (a : 𝔼) (ha : ‖a‖ = 1)
    {X Y : ℝ → ℝ} (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1))
    {A B W k : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hW : Continuous W) (hk : Continuous k) (n : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    AEStronglyMeasurable (fun z => (B z + selfWRSigma / s z) * X z ^ 2 +
      (selfWRPotential z + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A z + selfWRSigma / s z) -
        W z - 2.625 - 2.15) * Y z ^ 2 + k z * ((Y z ^ 2 - Y (-z) ^ 2) / 4)) ν := by
  intro ν s
  let J := {z | 0 < s z}
  have hs : Continuous s := by unfold s; fun_prop
  have hm : MeasurableSet J := (isOpen_lt continuous_const hs).measurableSet
  have hj : ∀ᵐ z ∂ν, z ∈ J := (self_angular_poles a ha).1
  have hi : J ⊆ Icc (-1 : ℝ) 1 := by
    intro z hz
    change 0 < 1 - z ^ 2 at hz
    exact ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have hn : MapsTo (fun z : ℝ => -z) J (Icc (-1) 1) :=
    fun _ hz => ⟨neg_le_neg (hi hz).2, neg_le.mp (hi hz).1⟩
  have cy : ContinuousOn (fun z => Y (-z)) J := hy.comp' continuous_neg.continuousOn hn
  have cx := hx.mono hi
  have cy' := hy.mono hi
  have hV : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have hd : ContinuousOn (fun z => selfWRSigma / s z) J :=
    continuousOn_const.div hs.continuousOn (fun _ hz => ne_of_gt hz)
  rw [← Measure.restrict_eq_self_of_ae_mem hj]
  refine ContinuousOn.aestronglyMeasurable ?_ hm
  have h₁ := (hB.continuousOn.add hd).mul (cx.pow 2)
  have h₂ := (continuousOn_const (c := ((n : ℝ) + 1) * ((n : ℝ) + 5))).mul
    (hA.continuousOn.add hd)
  have h₃ := ((((hV.continuousOn.add h₂).sub hW.continuousOn).sub
    (continuousOn_const (c := (2.625 : ℝ)))).sub (continuousOn_const (c := (2.15 : ℝ)))).mul
    (cy'.pow 2)
  exact (h₁.add h₃).add (hk.continuousOn.mul (((cy'.pow 2).sub (cy.pow 2)).div_const 4))

end HarmonicMap
