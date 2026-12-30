module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular linear profile of a round cubic

III.3B of `main.tex`, (DE5). The normalized strong cubic separates
into the radial factor of degree three and a unit angular coordinate.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ

/-- Extract the radial factor of the strong cubic in (DE5). -/
theorem self_hr_cubic_profile (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6) {U : 𝓛}
    (hU : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let f := fun z : ℝ => Real.sqrt (1 - z ^ 2) * (z ^ 2 - 1 / 9) / Real.sqrt (32 / 2079)
    ∃ v ∈ sphericalHarmonic 5 1, (⇑v =ᵐ[σ] fun η => (η : 𝔽) i) ∧
      selfCylProfile e U (fun z => f z • (Real.sqrt 6 • v)) := by
  intro f
  obtain ⟨v, hv, he, -⟩ := exists_linear_mem (d := 5) (EuclideanSpace.single i 1)
  have hc : ⇑v =ᵐ[σ] fun η : 𝕋 => (η : 𝔽) i := by
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using he
  have hn : Real.sqrt (6237 / 16) = Real.sqrt 6 / Real.sqrt (32 / 2079) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6237 / 16),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079)]
    norm_num
  refine ⟨v, hv, hc, ?_⟩
  dsimp only [selfCylProfile]
  refine ⟨fun ξ => Real.sqrt (6237 / 16) * ⟪ξ, e i.castSucc⟫ *
    (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 9), ?_, hU, fun z _ => ?_⟩
  · exact (contDiffOn_const.mul (contDiffOn_homExt_inner_left (e i.castSucc))).mul
      (((contDiffOn_homExt_inner_left (e (Fin.last 6))).pow 2).sub contDiffOn_const)
  obtain ⟨B, P, hB, _, hP, _, hi, hz, _⟩ := self_angular_coordinates e
  filter_upwards [Lp.coeFn_smul (f z) (Real.sqrt 6 • v), Lp.coeFn_smul (Real.sqrt 6) v,
    hc] with η h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.smul_apply, smul_eq_mul, h₃,
    ← hB, ← hP, hi, hz, PiLp.smul_apply, smul_eq_mul, hn]
  unfold f
  ring

end HarmonicMap
