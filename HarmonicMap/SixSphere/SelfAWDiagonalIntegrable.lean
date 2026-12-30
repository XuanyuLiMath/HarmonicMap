module

public import HarmonicMap.SixSphere.SelfAWMean
public import HarmonicMap.SixSphere.SelfWRIntegrable
import Mathlib.Tactic.FunProp

/-!
# Integrability of the diagonal profiles

III.4C.2 of `main.tex`. Integrate the raw diagonal, its mean,
the two losses and the signed variance difference separately.
The singular coefficient in the angular mean is covered by (WR).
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

/-- The four parts obtained on summing the diagonal series over positive degrees. -/
theorem self_aw_diagonal_integrable (a : 𝔼) (ha : ‖a‖ = 1)
    {y D G H : ℝ → 𝕋 → ℝ} (hy : ContinuousOn y.uncurry 𝕂) (hd : ContinuousOn D.uncurry 𝕂)
    (hg : ContinuousOn G.uncurry 𝕂) (hh : ContinuousOn H.uncurry 𝕂)
    {A W k : ℝ → ℝ} (hA : Continuous A) (hW : Continuous W) (hk : Continuous k) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let R := fun z => ∫ η, B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let L := fun z => selfWRForm z (∫ η, D z η ∂σ) (∫ η, y z η ∂σ)
    let M := fun z => (∫ η, y z η ^ 2 ∂σ) - (∫ η, y z η ∂σ) ^ 2
    Integrable R ν ∧ Integrable L ν ∧
      Integrable (fun z => (W z + 2.625 + 2.15) * M z) ν ∧
      Integrable (fun z => k z * ((M z - M (-z)) / 4)) ν := by
  intro ν B R L M
  have hv : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have cy := self_aw_mean hy
  have cy₂ : ContinuousOn (Function.uncurry (fun z η => y z η ^ 2)) 𝕂 := by
    simp only [sq]
    exact hy.mul hy
  have cm : ContinuousOn M (Icc (-1) 1) :=
    (self_aw_mean cy₂).sub (cy.pow 2)
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have ci : ContinuousOn (fun z => M (-z)) (Icc (-1) 1) := cm.comp' continuous_neg.continuousOn hn
  refine ⟨self_pair_integrable a ha ?_, (self_wr_integrable a ha cy (self_aw_mean hd) 0).1,
    self_pair_integrable a ha ?_, self_pair_integrable a ha
      (hk.continuousOn.mul ((cm.sub ci).div_const 4))⟩
  · have hp {f : ℝ → ℝ} (h : Continuous f) :
        ContinuousOn (fun q : ℝ × 𝕋 => f q.1) 𝕂 := (h.comp continuous_fst).continuousOn
    exact self_aw_mean (g := fun z η => B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2)
      (((((hp hb).mul (hd.pow 2)).add ((hp hA).mul hg)).add
        ((continuousOn_const (c := selfWRSigma)).mul hh)).add ((hp hv).mul (hy.pow 2)))
  · exact ((hW.continuousOn.add continuousOn_const).add continuousOn_const).mul cm

end HarmonicMap
