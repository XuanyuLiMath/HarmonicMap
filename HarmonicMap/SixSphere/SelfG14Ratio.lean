module

public import HarmonicMap.SixSphere.SelfEASplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The pair ratio in (G14)

III.1.22, `main.tex` lines 9506–9509. Use (EA6) on the first six
axes and discard the nonnegative contribution from the last axis.
-/

open Finset

public section

namespace HarmonicMap

/-- A lower bound for the pair average, valid also at zero centered variance. -/
theorem self_g_fourteen_ratio {x : Fin 7 → ℝ} (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    0.72 * (spread x - 1 / 6) ≤ spread x * pairRatio x := by
  let ℓ := x (Fin.last 6)
  let y := (7 - ℓ) / 6
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let t := Real.sqrt (35 * v / 6) / y
  let a := fun i : Fin 6 => x i.castSucc
  obtain ⟨hsq, hsplit⟩ := self_ea_split hs (hl'.trans (by norm_num))
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, (a i - y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change ∑ i, (a i - y) ^ 2 = 7 * v at hsq
    linarith only [hsq, h]
  have hy : 1.15 ≤ y := by unfold y ℓ; linarith only [hl']
  have hy₀ : 0 < y := by linarith only [hy]
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hy₀.le
  have ht' : t ≤ 0.511 := by
    unfold t
    rw [div_le_iff₀ hy₀, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    change v ≤ 0.059 at hv
    linarith only [hv, hy, sq_nonneg (y - 1.15)]
  have hratio : 0.84 ≤ 4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2 := by
    rw [le_div_iff₀ (pow_pos (by linarith only [ht']) _)]
    linarith only [ht', mul_nonneg ht (sub_nonneg.mpr ht')]
  have hlast : 0 ≤ ∑ i, (a i - ℓ) ^ 2 / 49 * (4 * a i * ℓ / (a i + ℓ) ^ 2) := by
    refine sum_nonneg fun i _ => ?_
    have hi : 0 ≤ a i := hl.trans (ha (Fin.le_last i.castSucc))
    have hℓ : 0 ≤ ℓ := hl
    positivity
  have hbase : spread x - 1 / 6 ≤ v := by
    unfold v ℓ
    linarith only [hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  refine le_trans ?_ (hsplit (show t < 1 by linarith only [ht']))
  refine le_add_of_le_of_nonneg ?_ hlast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 6 / 7 * v from mul_nonneg (by norm_num) hv₀))
  change 0.72 * (spread x - 1 / 6) ≤ 6 / 7 * v * 0.84
  rw [mul_right_comm, show (6 / 7 : ℝ) * 0.84 = 0.72 by norm_num]
  exact mul_le_mul_of_nonneg_left hbase (by norm_num)

end HarmonicMap
