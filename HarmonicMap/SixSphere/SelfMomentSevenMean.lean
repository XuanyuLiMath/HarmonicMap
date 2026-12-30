module

public import HarmonicMap.SixSphere.SelfMomentSevenRow
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Ring

/-!
# The mean paired with the first harmonic

III.3E.4, `main.tex` lines 13309–13339. Multiplying a mean row
by a strong coordinate produces a multiple of the corresponding
linear harmonic. Its inner product with the last coordinate vanishes.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The degree-zero and degree-one contribution before subtraction in (M.7). -/
theorem self_moment_seven_mean (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t d : Fin 6 → ℝ) (μ α : Fin 7 → ℝ) (A V L : Fin 7 → 𝓛)
    (hA : ∀ r, ⇑(A r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hL : ∀ r, ⇑(L r) =ᵐ[sphereMeasure 𝔼] fun ξ => ⟪(ξ : 𝔼), e r⟫)
    (ho : ∀ i j, ⟪L i, L j⟫ = if i = j then 1 / 7 else 0)
    (hV : ∀ r, V r = α r • L r) :
    let X := fun i : Fin 6 => α i.castSucc / 7
    selfMomentPair e (-6) (-7) t d A V =
      -6 * (∑ i, X i) * (∑ i, t i * μ i.castSucc) +
        ∑ i, ((8 - -6) * t i + -7 * d i) * μ i.castSucc * X i := by
  intro X
  have h (i j : Fin 7) : sphereMul 6 (e i) (A j) = μ j • L i := by
    apply Lp.ext
    filter_upwards [coeFn_sphereMul 6 (e i) (A j), hA j, Lp.coeFn_smul (μ j) (L i), hL i]
      with ξ hm ha hs hl
    rw [hm, ha, hs, Pi.smul_apply, smul_eq_mul, hl, mul_comm]
  refine self_moment_seven_row e (-6) (-7) t d (fun i => μ i.castSucc) X A V ?_ ?_
  · intro i j k
    rw [h, hV, real_inner_smul_left, real_inner_smul_right, ho]
    simp only [Fin.castSucc_inj]
    split
    · unfold X
      ring
    · rw [mul_zero, mul_zero]
  · intro i
    rw [h, hV, real_inner_smul_left, real_inner_smul_right, ho,
      ite_eq_right (Fin.castSucc_ne_last i), mul_zero, mul_zero]

end HarmonicMap
