module

public import HarmonicMap.SixSphere.SelfMomentSevenLift
import HarmonicMap.SixSphere.SelfEvenZonalEntry
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The zonal quadratic paired with the cubic profiles

III.3E.6, `main.tex` lines 13487–13507. The degree-two test for the
trace center has squared mass 3/16. Transferring the coordinate
multiplier to this test leaves a single cubic profile and a linear
remainder orthogonal to every cubic.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The degree-two zonal test detects only the matching profile in the trace term of (M.11). -/
theorem self_moment_eleven_zonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {U : Fin 6 → 𝓛} (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) :
    ∃ Z ∈ sphericalHarmonic 6 2, ‖Z‖ ^ 2 = 3 / 16 ∧
      ∀ i j : Fin 6, ⟪Z, sphereMul 6 (e i.castSucc) (U j)⟫ =
        if i = j then 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6 else 0 := by
  obtain ⟨Y, hY, hy, hn, -⟩ := self_even_zonal_entry e
  let c := Real.sqrt (3 / 16)
  have hc : c * (Real.sqrt 147 / 2) = 21 / 8 := by
    unfold c
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : ⇑(c • Y) =ᵐ[μ] fun ξ =>
      21 / 8 * 1 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) := by
    filter_upwards [Lp.coeFn_smul c Y, hy] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, ← mul_assoc, hc, mul_one]
  refine ⟨c • Y, Submodule.smul_mem _ _ hY, ?_, fun i j => ?_⟩
  · unfold c
    rw [norm_smul, mul_pow, hn, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  · obtain ⟨L, hL, hl, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
    have h₀ : ⟪L, U j⟫ = (0 : ℝ) :=
      sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨_, hL⟩ ⟨_, hU j⟩
    rw [← sphereMul_symm, self_moment_seven_lift e i hz hl (hu i), inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, h₀, ho, mul_zero, sub_zero, mul_ite,
      mul_one, mul_one, mul_zero]

end HarmonicMap
