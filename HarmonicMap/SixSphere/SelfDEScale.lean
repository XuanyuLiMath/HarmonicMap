module

public import HarmonicMap.Defs.SelfDE
public import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.CoreSeries
import Mathlib.Tactic.Ring

/-!
# Restoring the mass normalization of the even cost

III.3A.1, `main.tex` lines 11807–11888. Each geometric mean scales by
the positive energy excess, just as the individual masses do. This
restores the original units in both series and in the signed pairing.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The even cost in (DE) is the normalized cost times the energy excess. -/
theorem self_de_scale {k : ℕ} {u : (𝔼 6) → 𝔼 k} {x : Fin 7 → ℝ}
    (ht : 6 < linkEnergy u) (H W : ℝ) :
    let D := sixHarmonics u x
    D.t * selfDECost H D.θ (W / D.t) (D.N 2) D.q =
      selfDECost H D.θ W (weightedPair u 2) (degreeMass u) := by
  intro D
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hq (j : ℕ) (hj : j ≠ 1) : D.t * D.q j = degreeMass u j := by
    have h : D.q j = degreeMass u j / D.t := sixHarmonics_q hj
    rw [h, mul_div_cancel₀ _ ht₀.ne']
  have hn : D.t * D.N 2 = weightedPair u 2 := by
    have h : D.N 2 = weightedPair u 2 / D.t := (sixHarmonics_MN (by decide : 2 ≠ 1)).2
    rw [h, mul_div_cancel₀ _ ht₀.ne']
  have hr (j : ℕ) (hj : 2 ≤ j) : D.t * Real.sqrt (D.q j * D.q (j + 2)) =
      Real.sqrt (degreeMass u j * degreeMass u (j + 2)) := by
    rw [← hq j (by omega), ← hq (j + 2) (by omega), mul_mul_mul_comm, ← sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht₀.le]
  have hm : D.t * (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) *
        D.q (2 * i + 8)) =
      ∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * degreeMass u (2 * i + 8) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [mul_left_comm, hq _ (by omega)]
  have hp : D.t * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (D.q (2 * i + 8) * D.q (2 * i + 8 + 2))) =
      ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (degreeMass u (2 * i + 8) * degreeMass u (2 * i + 8 + 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [mul_left_comm, hr _ (by omega)]
  dsimp only [selfDECost]
  conv_rhs =>
    rw [← hm, ← hp, ← hn, ← hr 4 (by decide), ← hr 6 (by decide),
      ← hq 2 (by decide), ← hq 4 (by decide), ← hq 6 (by decide),
      ← mul_div_cancel₀ W ht₀.ne']
  ring

end HarmonicMap
