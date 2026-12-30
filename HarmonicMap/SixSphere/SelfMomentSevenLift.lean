module

public import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying the zonal quadratic by a strong coordinate

III.3E.4, `main.tex` lines 13309–13339. The product splits into
the normalized cubic of angular degree one and a linear remainder.
The shift from 1/7 to 1/9 gives the coefficient −1/12 in (M.7).
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The strong-coordinate lift of the zonal component in (M.7). -/
theorem self_moment_seven_lift (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {Z L U : 𝓛} {b : ℝ}
    (hZ : ⇑Z =ᵐ[μ] fun ξ => 21 / 8 * b * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hL : ⇑L =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i.castSucc⟫)
    (hU : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    sphereMul 6 (e i.castSucc) Z =
      (7 * Real.sqrt (32 / 2079) / 16 * b * Real.sqrt 6) • U - (b / 12) • L := by
  let c := 7 * Real.sqrt (32 / 2079) / 16 * b * Real.sqrt 6
  have hn : 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6 * Real.sqrt (6237 / 16) = 21 / 8 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6237 / 16)]
    norm_num
  have hc : c * Real.sqrt (6237 / 16) = 21 / 8 * b := by
    unfold c
    rw [← hn]
    ring
  refine Lp.ext ?_
  filter_upwards [coeFn_sphereMul 6 (e i.castSucc) Z, hZ, hL, hU,
    Lp.coeFn_sub (c • U) ((b / 12) • L), Lp.coeFn_smul c U, Lp.coeFn_smul (b / 12) L]
    with ξ hm hz hl hu hs h₁ h₂
  rw [hm, hz, hs, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, hu, hl, mul_assoc (Real.sqrt (6237 / 16)), ← mul_assoc c, hc]
  ring

end HarmonicMap
