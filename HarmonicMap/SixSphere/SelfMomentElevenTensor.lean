module

public import HarmonicMap.Defs.SelfMomentPair
import Mathlib.Tactic.Ring

/-!
# Tensor contraction on the diagonal target modes

III.3E.6, `main.tex` lines 13511–13564. The first harmonic
and the angular-one cubic use the same contraction of the
quadratic entries, with different radial factors.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_eleven_tensor_sum (g c : ℝ) (t q a : Fin 6 → ℝ)
    (E : Fin 6 → Fin 6 → Fin 6 → ℝ) (hs : ∀ r i j, E r i j = E r j i) :
    (∑ i, (g * (∑ j, t j * (a i * (c * E j i i) - a j * (c * E i i j))) +
      q i * ∑ r, a r * (c * E r i r))) =
    c * ∑ r, ∑ i, (g * t r * a i * E r i i + (q i * a r - g * t i * a i) * E r i r) := by
  simp only [sum_add_distrib, mul_add, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm (f := fun i j => g * (t j * (a i * (c * E j i i)))),
    sum_comm (f := fun i r => q i * (a r * (c * E r i r)))]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [hs r r i]
  ring

/-- Common row formula for the angular-one modes at degrees one and three. -/
theorem self_moment_eleven_tensor (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g p c : ℝ) (t d a : Fin 6 → ℝ) (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i)
    (Q V : Fin 7 → 𝓛) (U : Fin 6 → 𝓛)
    (hz : Q (Fin.last 6) = 0) (hv : ∀ i : Fin 6, V i.castSucc = a i • U i)
    (he : ∀ r i j : Fin 6, ⟪sphereMul 6 (e i.castSucc) (Q r.castSucc), U j⟫ = c * E r i j) :
    selfMomentPair e g p t d Q V = c * ∑ r, ∑ i,
      (g * t r * a i * E r i i + ((8 * t i + p * d i) * a r - g * t i * a i) * E r i r) := by
  refine Eq.trans ?_ (moment_eleven_tensor_sum g c t (fun i => 8 * t i + p * d i) a E hs)
  simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), hv, hz, map_zero,
    inner_zero_left, add_zero, real_inner_smul_right, he]

end HarmonicMap
