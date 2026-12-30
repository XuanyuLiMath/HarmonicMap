module

public import HarmonicMap.Defs.SelfSphere
import Mathlib.Tactic.Ring

/-!
# Scaling the even polynomial with the strong moments

III.3E.2 and III.3E.4, `main.tex` lines 13202–13223 and 13341–13371.
The comparison uses the cost of the original quadratic multiplied
by β², whereas (M.7) uses contracted coordinates.
-/

open Finset

public section

namespace HarmonicMap

/-- The strong moment polynomial multiplied by β² in the rescaled coordinates. -/
theorem self_moment_eight_scale (a b : Fin 7 → ℝ) (m ℓ β : ℝ) :
    let X := Real.sqrt (∑ r, selfStrongMoment b r ^ 2)
    let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 +
      (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, selfStrongMoment a r ^ 2) -
      23 / 14 * (∑ r, selfStrongMoment a r * selfStrongMoment b r)
    let w := fun i : Fin 6 => β * b i.castSucc
    let u := fun i : Fin 6 => β * a i.castSucc
    β ^ 2 * P = (1.208 - 0.64 * m + 2.45 * ℓ) * Real.sqrt (∑ i, w i ^ 2) ^ 2 +
      (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ i, u i ^ 2) - 23 / 14 * (∑ i, u i * w i) := by
  intro X P w u
  have h (i) : u i * w i = β ^ 2 * (a i.castSucc * b i.castSucc) := by
    unfold u w
    ring
  unfold P X
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [h, Fin.sum_univ_castSucc (n := 6), selfStrongMoment, Fin.castSucc_ne_last,
    ite_false, ite_true, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  simp only [u, w, mul_pow, ← mul_sum]
  ring

end HarmonicMap
