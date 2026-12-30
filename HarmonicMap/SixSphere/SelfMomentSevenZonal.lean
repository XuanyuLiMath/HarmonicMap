module

public import HarmonicMap.SixSphere.SelfMomentTwoSigned
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zonal quadratic in moment coordinates

III.3E.4, `main.tex` lines 13309–13339. Identify the zonal
remainder in the splitting that supplies the signed term of (M.2).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_seven_factor :
    Real.sqrt 42 * (Real.sqrt (63 / 2) / 14 / 6) * (Real.sqrt 147 / 2) = 21 / 8 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 42),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63 / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 147)]
  norm_num

/-- The signed cost and the zonal degree-two term used in (M.7). -/
theorem self_moment_seven_zonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    ∃ G : Fin 7 → 𝓛, (∀ r, G r ∈ sphericalHarmonic 6 2) ∧
      (∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) ∧
      (∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc = selfEvenCore e V r i j) ∧
      (∀ r, ⇑(V r - G r) =ᵐ[sphereMeasure 𝔼] fun ξ =>
        21 / 8 * b r * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)) ∧
      (∀ r, b r = 0 → V r - G r = 0) ∧
      selfOddMass G = selfEvenAngularMass e V ∧
      let ℓ := x (Fin.last 6)
      let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
      let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
      let B := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
      let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
      let X := Real.sqrt (∑ r, b r ^ 2)
      let Q := Real.sqrt (selfOddMass G)
      let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 +
        (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, μ r ^ 2) - 23 / 14 * (∑ r, μ r * b r)
      selfMomentCost e x U V μ b = P + (23.4 - 51.1 * m) * Q ^ 2 - 5.9 * m * X * Q -
        2 * (∑ r, ⟪B r, G r⟫) := by
  obtain ⟨G, hg, hd, hG, hz', hn, hc⟩ := self_moment_two_signed e V hV hz hs U μ b hμ hb
  have h (r) : ⇑(V r - G r) =ᵐ[sphereMeasure 𝔼] fun ξ =>
      21 / 8 * b r * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) := by
    filter_upwards [hz' r] with ξ hξ
    rw [hξ, selfEvenAxis, hb, ← moment_seven_factor]
    ring
  refine ⟨G, hg, hd, hG, h, ?_, hn, hc⟩
  intro r hr
  refine Lp.ext ((h r).trans ?_)
  rw [hr, mul_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (sphereMeasure 𝔼)] with ξ hξ
  rw [zero_mul, hξ, Pi.zero_apply]

end HarmonicMap
