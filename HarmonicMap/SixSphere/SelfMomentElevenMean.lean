module

public import HarmonicMap.SixSphere.SelfEvenEntry
public import HarmonicMap.SixSphere.SelfREPairing
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed mean term in the quadratic contraction

III.3E.6, `main.tex` lines 13511–13539. Write the two parts
of the rotation field in the same normalized coordinates as
the pairing of degrees two and one.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_eleven_constant (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {u : 𝓛} {z : ℝ} (hu : ⇑u =ᵐ[sphereMeasure 𝔼] fun _ => z) (φ : 𝓛) (i j : Fin 7) :
    ⟪sphereMul 6 (e j) (sphereMul 6 (e i) u), φ⟫ =
      z * selfEvenEntry e φ i j / Real.sqrt (63 / 2) := by
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul 6 (e j) (sphereMul 6 (e i) u))
    Filter.EventuallyEq.rfl, selfEvenEntry, mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity : Real.sqrt (63 / 2) ≠ 0), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sphereMul 6 (e i) u, hu] with ξ h₁ h₂
  rw [h₁, h₂]
  ring

/-- The strong part of the mean multiplier in matched coordinates. -/
theorem self_moment_eleven_mean (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (U Q : Fin 7 → 𝓛) (a δ : Fin 6 → ℝ) (β : ℝ)
    (hU : ∀ r : Fin 6, ⇑(U r.castSucc) =ᵐ[sphereMeasure 𝔼] fun _ => a r)
    (hz : Q (Fin.last 6) = 0) :
    let E := fun r i j : Fin 6 => selfEvenEntry e (Q r.castSucc) i.castSucc j.castSucc
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let R := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
    2 * β * (∑ r, ⟪R r, Q r⟫) =
      1 / Real.sqrt (63 / 2) * ∑ r, ∑ i,
        (-36 * (β * a r) * δ i * E r i i + (-224 / 9) * (δ r - δ i) * (β * a i) * E r i r) := by
  intro E cW R
  rw [Fin.sum_univ_castSucc, hz, inner_zero_right, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold R
  rw [self_re_field_diagonal, inner_sub_left, real_inner_smul_left, quadraticOp_apply,
    selfRESkew, sum_inner, sum_inner,
    Fin.sum_univ_castSucc (n := 6), Fin.sum_univ_castSucc (n := 6)]
  simp only [real_inner_smul_left, cW, selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last,
    zero_mul, add_zero, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [moment_eleven_constant e (hU r), moment_eleven_constant e (hU i)]
  unfold E
  ring

end HarmonicMap
