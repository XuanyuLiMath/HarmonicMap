module

public import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfStressJensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sharper pair ratio in the joint comparison

III.1.24, `main.tex` lines 9784–9786. Apply (EA6) to the first six
axes and (RE) to the six pairs meeting the last axis. The two
estimates also apply when the variance or the least axis vanishes.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_fifteen_last_pairs {a : Fin 6 → ℝ} {ℓ y : ℝ}
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hy : 1.15 ≤ y)
    (ha : ∀ i, ℓ ≤ a i) (hs : ∑ i, a i = 6 * y) :
    0.392 * ℓ ≤ ∑ i, (a i - ℓ) ^ 2 / 49 * (4 * a i * ℓ / (a i + ℓ) ^ 2) := by
  have hj := self_stress_jensen hl (show ℓ ≤ y by linarith only [hy, hl']) ha
    (by rw [Nat.cast_ofNat]; exact hs)
  rw [Nat.cast_ofNat] at hj
  have hy₀ : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hr : 0.84 ≤ (y - ℓ) / (y + ℓ) := by
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hy₀ hl)]
    linarith only [hy, hl']
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul hy (pow_le_pow_left₀ (by norm_num) hr 2) (sq_nonneg _) hy₀.le) hl
  calc
    _ ≤ 6 * ((y - ℓ) ^ 2 * (4 * y * ℓ / (y + ℓ) ^ 2)) / 49 := by
      rw [show (y - ℓ) ^ 2 * (4 * y * ℓ / (y + ℓ) ^ 2) =
        ((y - ℓ) / (y + ℓ)) ^ 2 * (4 * y * ℓ) by rw [div_pow]; ring]
      linarith only [hm, hl]
    _ ≤ (∑ i, (a i - ℓ) ^ 2 * (4 * a i * ℓ / (a i + ℓ) ^ 2)) / 49 :=
      div_le_div_of_nonneg_right hj (by norm_num)
    _ = _ := by
      rw [sum_div]
      exact sum_congr rfl fun i _ => by ring

/-- The joint lower bound for the pair average in (J9). -/
theorem self_g_fifteen_sharp_ratio {x : Fin 7 → ℝ} (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    0.72 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) + 0.392 * x (Fin.last 6) ≤
      spread x * pairRatio x := by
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
  have ha' (i : Fin 6) : ℓ ≤ a i := ha (Fin.le_last i.castSucc)
  have hs' : ∑ i, a i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold a y ℓ
    linarith only [hs]
  refine le_trans (add_le_add ?_ (g_fifteen_last_pairs hl hl' hy ha' hs'))
    (hsplit (show t < 1 by linarith only [ht']))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 6 / 7 * v from mul_nonneg (by norm_num) hv₀))
  change 0.72 * v ≤ 6 / 7 * v * 0.84
  exact le_of_eq (by ring)

end HarmonicMap
