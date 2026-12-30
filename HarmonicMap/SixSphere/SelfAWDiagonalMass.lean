module

public import HarmonicMap.SixSphere.SelfAWMean
public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts

/-!
# Weighted angular mass at opposite heights

III.4C.2, (4C.2) of `main.tex`. The positive angular degrees sum to
the variance at each height. The two variances remain continuous at
the poles and can be integrated with any continuous height weight.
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
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The weighted sum of the positive-degree masses at z and −z is integrable. -/
theorem self_aw_diagonal_mass (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → 𝕋 → ℝ}
    (hy : ContinuousOn y.uncurry 𝕂) {p : ℝ → ℝ} (hp : Continuous p) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := fun n z => harmonicProj 5 (n + 1) (y z)
    let M := fun z => (∫ η, y z η ^ 2 ∂σ) - (∫ η, y z η ∂σ) ^ 2
    let m := fun z => p z * (M z + M (-z))
    Integrable m ν ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n => p z * (‖Y n z‖ ^ 2 + ‖Y n (-z)‖ ^ 2)) (m z) := by
  intro ν Y M m
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have cy : ContinuousOn (Function.uncurry (fun z η => y z η ^ 2)) 𝕂 := by
    simp only [sq]
    exact hy.mul hy
  have cm : ContinuousOn M (Icc (-1) 1) :=
    (self_aw_mean cy).sub ((self_aw_mean hy).pow 2)
  have hs (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : HasSum (fun n => ‖Y n z‖ ^ 2) (M z) := by
    have h := memLp_of_continuous_sphere (self_aw_slice hy hz)
    simpa only [real_inner_self_eq_norm_sq, ← sq] using self_delta_pair h h
  refine ⟨self_pair_integrable a ha (hp.continuousOn.mul
    (cm.add (cm.comp' continuous_neg.continuousOn hn))), fun z hz => ?_⟩
  exact ((hs z hz).add (hs (-z) (hn hz))).mul_left (p z)

end HarmonicMap
