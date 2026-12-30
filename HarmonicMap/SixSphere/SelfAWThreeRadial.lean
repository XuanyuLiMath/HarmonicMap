module

public import HarmonicMap.SixSphere.SelfAWThreeSeries
public import HarmonicMap.SixSphere.SelfAWThreeBound
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Sphere.LadderPolar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# The adjacent series integrated in height

III.4C.2 of `main.tex`, (4C.3). The two neighboring masses
supply a summable majorant. The integral of its sum is finite by
continuity of the squared angular mass and its constant projection.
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

local notation "𝓛" => Lp ℝ 2 σ

private theorem aw_three_multiplier : Continuous (sphereMul 5) := by
  let A : 𝔽 →ₗ[ℝ] (𝓛 →L[ℝ] 𝓛) :=
    { toFun := sphereMul 5
      map_add' := fun a b => ContinuousLinearMap.ext (fun φ => sphereMul_add a b φ)
      map_smul' := fun t a => ContinuousLinearMap.ext (fun φ => by
        simpa using sphereMul_smul t a φ) }
  exact A.toContinuousLinearMap.continuous

/-- The sum of the height integrals equals the weak part of the adjacent correction. -/
theorem self_aw_three_radial (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → 𝕋 → ℝ}
    (hy : ContinuousOn y.uncurry 𝕂)
    (hp : ∀ n, ContinuousOn (fun z => harmonicProj 5 n (y z)) (Icc (-1) 1))
    {J : ℝ → 𝔽} (hJ : ContinuousOn J (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun n z => harmonicProj 5 n (y z)
    let A := fun n z => ⟪sphereMul 5 (J z) (P n z), P (n + 1) z⟫
    let T := fun z => 1 / 2 * ∫ η, ⟪(η : 𝔽), J z⟫ * y z η ^ 2 ∂σ
    (∀ n, Integrable (A n) ν) ∧ Integrable T ν ∧
      HasSum (fun n => ∫ z, A n z ∂ν) (∫ z, T z ∂ν) := by
  intro ν P A T
  have hi (n : ℕ) : Integrable (A n) ν :=
    self_pair_integrable a ha
      (((aw_three_multiplier.comp_continuousOn hJ).clm_apply (hp n)).inner (hp (n + 1)))
  have hj : ContinuousOn (fun q : ℝ × 𝕋 => J q.1) 𝕂 :=
    hJ.comp continuous_fst.continuousOn fun _ h => h.1
  have ce : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have it : Integrable T ν :=
    self_pair_integrable a ha ((continuousOn_const (c := (1 / 2 : ℝ))).mul
      (self_aw_mean (g := fun z η => ⟪(η : 𝔽), J z⟫ * y z η ^ 2)
        ((ce.inner (𝕜 := ℝ) hj).mul (hy.pow 2))))
  have ht : ∀ᵐ z ∂ν, z ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  let b := fun n z => ‖P n z‖ ^ 2
  let B := fun n z => ‖J z‖ * (b n z + b (n + 1) z)
  let m := fun z => ∫ η, y z η ^ 2 ∂σ
  have cm : ContinuousOn m (Icc (-1) 1) := self_aw_mean (g := fun z η => y z η ^ 2) (hy.pow 2)
  have hb : ∀ᵐ z ∂ν, HasSum (fun n => B n z) (‖J z‖ * (m z + (m z - b 0 z))) := by
    filter_upwards [ht] with z hz
    exact (self_aw_three_bound (self_aw_slice hy hz) (J z)).2
  refine ⟨hi, it, hasSum_integral_of_dominated_convergence (F := A) B
    (fun n => (hi n).aestronglyMeasurable) ?_ ?_ ?_ ?_⟩
  · intro n
    filter_upwards [ht] with z hz
    exact (self_aw_three_bound (self_aw_slice hy hz) (J z)).1 n
  · filter_upwards [hb] with z hz
    exact hz.summable
  · have cb : ContinuousOn (b 0) (Icc (-1) 1) := (hp 0).norm.pow 2
    refine (self_pair_integrable a ha (hJ.norm.mul (cm.add (cm.sub cb)))).congr ?_
    filter_upwards [hb] with z hz
    exact hz.tsum_eq.symm
  · filter_upwards [ht] with z hz
    exact self_aw_three_series (self_aw_slice hy hz) (J z)

end HarmonicMap
