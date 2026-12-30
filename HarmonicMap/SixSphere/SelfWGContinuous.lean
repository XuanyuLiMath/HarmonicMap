module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.FunProp

/-!
# Integrability of the strong first-mode pairing

III.4G.1 and III.4G.3 of `main.tex`, lines 15980–16025 and 16200.
Continuity of the six strong components gives integrability of
both their pairing with the weak profile and their total mass.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ

/-- The signed interaction and the strong squared norm are integrable in height. -/
theorem self_wg_continuous (a : 𝔼) (ha : ‖a‖ = 1) (B : Fin 6 → ℝ → 𝓗) (V : ℝ → 𝓗)
    (j : 𝔽) (β Y α : ℝ) (hb : ∀ i, ContinuousOn (B i) (Icc (-1) 1))
    (hv : ContinuousOn V (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun z : ℝ => 0.69 * β - 3.5 * (Y / 10) +
      (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B i z⟫
    let D := fun z => ∑ i, ‖B i z‖ ^ 2
    Integrable U ν ∧ Integrable D ν := by
  intro ν w U D
  have hc : Continuous fun z => 62.5 * (α * z - w z) := by
    unfold w
    fun_prop
  have hj : ContinuousOn (fun z => ∑ i, (j i : ℝ) • B i z) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_const (c := j i)).smul (hb i)
  refine ⟨self_pair_integrable a ha (hc.continuousOn.mul (hv.inner (𝕜 := ℝ) hj)),
    self_pair_integrable a ha ?_⟩
  exact continuousOn_finsetSum _ fun i _ => (hb i).norm.pow 2

end HarmonicMap
