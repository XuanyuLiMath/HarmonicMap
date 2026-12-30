module

public import HarmonicMap.SixSphere.InverseMoments
public import HarmonicMap.SixSphere.SelfLengthBeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# III.1.9. Inverse moments after the first exclusions

For the smaller spread, estimate the integral at rank `100/21` by a
quadratic in `(1 + t)^(-1/2)` against the rank-five integrand. Its three
terms integrate to known multiples of the rank-five to rank-seven integrals.
-/

open MeasureTheory Real Set

public section

namespace HarmonicMap

private theorem short_quadratic {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    19 / 14 - 10 / 21 * y + 5 / 42 * y ^ 2 ≤ y ^ (-(5 : ℝ) / 21) := by
  let v := (1 - y) / (1 + y)
  have hp : 0 < 1 + y := by positivity
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy') hp.le
  have hv' : v < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hl := Real.sum_range_le_log_div hv hv' 1
  have he : (1 + v) / (1 - v) = y⁻¹ := by
    rw [div_eq_iff (sub_pos.mpr hv').ne']
    unfold v
    field_simp
    ring
  rw [he, Real.log_inv] at hl
  norm_num at hl
  have hb : (1 - y) + (1 - y) ^ 2 / 2 ≤ 2 * v := by
    unfold v
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [pow_nonneg (sub_nonneg.mpr hy') 3]
  rw [Real.rpow_def_of_pos hy]
  exact le_trans (by linarith only [hl, hb]) (Real.add_one_le_exp _)

private theorem short_integrand {u : ℝ} (hu : 1 ≤ u) :
    19 / 14 * u ^ (-(5 : ℝ) / 2) - 10 / 21 * u ^ (-(6 : ℝ) / 2)
      + 5 / 42 * u ^ (-(7 : ℝ) / 2) ≤ u ^ (-(100 / 21 : ℝ) / 2) := by
  have hp : 0 < u := by linarith
  let y := u ^ (-(1 : ℝ) / 2)
  have hy : 0 < y := Real.rpow_pos_of_pos hp _
  have hy' : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
  have h := mul_le_mul_of_nonneg_left (short_quadratic hy hy')
    (Real.rpow_pos_of_pos hp (-(5 : ℝ) / 2)).le
  have h₆ : u ^ (-(5 : ℝ) / 2) * y = u ^ (-(6 : ℝ) / 2) := by
    unfold y
    rw [← Real.rpow_add hp]; norm_num
  have h₇ : u ^ (-(5 : ℝ) / 2) * y ^ 2 = u ^ (-(7 : ℝ) / 2) := by
    unfold y
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  have hm : u ^ (-(5 : ℝ) / 2) * y ^ (-(5 : ℝ) / 21) = u ^ (-(100 / 21 : ℝ) / 2) := by
    unfold y
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]; norm_num
  rw [← h₆, ← h₇, ← hm]
  linarith only [h]

/-- The ratio in (IM) at the lower rank for spread at most `0.47`. -/
theorem self_chiRatioBound_short : chiRatioBound (100 / 21) ≤ 1.121 := by
  let f := fun m t : ℝ => t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)
  have h₅ : IntegrableOn (f 5) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₆ : IntegrableOn (f 6) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₇ : IntegrableOn (f 7) (Ioi 0) := lapB_integrableOn (by norm_num)
  have hsub : IntegrableOn (fun t => 19 / 14 * f 5 t - 10 / 21 * f 6 t) (Ioi 0) :=
    (h₅.const_mul _).sub (h₆.const_mul _)
  have h : 19 / 14 * lapB 5 - 10 / 21 * lapB 6 + 5 / 42 * lapB 7 ≤ lapB (100 / 21) := by
    change 19 / 14 * (∫ t in Ioi (0 : ℝ), f 5 t) - 10 / 21 * (∫ t in Ioi (0 : ℝ), f 6 t)
      + 5 / 42 * (∫ t in Ioi (0 : ℝ), f 7 t) ≤ _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h₅.const_mul _) (h₆.const_mul _),
      ← integral_add hsub (h₇.const_mul _)]
    refine setIntegral_mono_on (hsub.add (h₇.const_mul (5 / 42)))
      (lapB_integrableOn (m := 100 / 21) (by norm_num)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [f]
    linarith only [mul_le_mul_of_nonneg_left (short_integrand (u := 1 + t) (by linarith))
      (Real.rpow_pos_of_pos ht0 (-(1 : ℝ) / 2)).le]
  rw [lapB_five_eq, lapB_six_eq, lapB_seven_eq] at h
  exact chiRatioBound_le (B := 1.375) (by norm_num) (by norm_num)
    (by linarith only [h, Real.pi_lt_d4]) (by norm_num)

private theorem short_rows {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 0.75)
    {m η : ℝ} (hm : 2 < m) (hk : m ≤ 7 / (1 + spread x))
    (hr : chiRatioBound m ≤ 1 + η) (hη : 0.121 ≤ η) (hη' : η ≤ 0.186) :
    (∀ i, lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2) ∧
      ∀ i, lengthNuDiag x i ≤ 18 * 0.073 * lengthGamma x i ^ 4 := by
  have hw : spread x ≤ 1.35 := hd.trans (by norm_num)
  suffices ∀ i, ∃ p, 2 < p ∧ p ≤ kVal x i ∧ chiRatioBound p ≤ 1 + η ∧
      bVal (x i) * chiRatioBound p ≤ 18 * 0.073 by
    constructor
    · intro i
      obtain ⟨p, hp, hpi, hχ, _⟩ := this i
      exact chi_row hx hsum hw i hp hpi hχ
    · intro i
      obtain ⟨p, hp, hpi, _, hν⟩ := this i
      exact nuDiag_row hx hsum hw i hp hpi hν
  intro i
  rcases le_total (x i) 1 with hi | hi
  · have hbase := spread_nonneg x
    have hki := kVal_ge_k0 hx i (by
      nlinarith [mul_nonneg hbase (hx i)])
    refine ⟨m, hm, hk.trans hki, hr, ?_⟩
    exact (mul_le_of_le_one_left (chiRatioBound_nonneg hm.le)
      (bVal_le_one (hx i) hi)).trans (hr.trans (by linarith only [hη']))
  · have hprod := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))
    have hb : bVal (x i) ≤ 1.187 := bVal_le (hx i) (by linarith only [hprod, hX i])
    have hk5 : 5 ≤ kVal x i := kVal_ge i (by linarith only [hprod, hd, hi])
    exact ⟨5, by norm_num, hk5, chiRatioBound_r2.trans (by linarith only [hη]),
      (mul_le_mul hb chiRatioBound_r2 (chiRatioBound_nonneg (by norm_num))
        (by norm_num)).trans (by norm_num)⟩

/-- The three determinant tests (ID) in III.1.9, with the common diagonal
constant `0.073`. The endpoint spreads are included throughout. -/
theorem self_short_inverse {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.6) {s : ℝ} (hs : 0.816 ≤ s) :
    (spread x ≤ 0.75 → IsInverseMomentConstant s x 0.108) ∧
    (spread x ≤ 0.47 → IsInverseMomentConstant s x 0.10) ∧
    (spread x ≤ 0.47 → 0.865 ≤ s → IsInverseMomentConstant s x 0.097) := by
  have hpos : 0 < 1 + spread x := by linarith [spread_nonneg x]
  constructor
  · intro hd
    obtain ⟨hχ, hν⟩ := short_rows hx hsum hX hd (m := 4) (η := 0.186)
      (by norm_num) (by rw [le_div_iff₀ hpos]; linarith)
      (self_chiRatioBound_four.trans (by norm_num)) (by norm_num) (by norm_num)
    exact isInverseMomentConstant_of hx hsum (hd.trans (by norm_num)) (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith only [hs]) (by linarith only [hs])
  suffices spread x ≤ 0.47 →
      IsInverseMomentConstant s x 0.10 ∧ (0.865 ≤ s → IsInverseMomentConstant s x 0.097) from
    ⟨fun hd => (this hd).1, fun hd => (this hd).2⟩
  intro hd
  obtain ⟨hχ, hν⟩ := short_rows hx hsum hX (hd.trans (by norm_num)) (m := 100 / 21) (η := 0.121)
    (by norm_num) (by rw [le_div_iff₀ hpos]; linarith)
    (self_chiRatioBound_short.trans (by norm_num)) (by norm_num) (by norm_num)
  constructor
  · exact isInverseMomentConstant_of hx hsum (hd.trans (by norm_num)) (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith only [hs]) (by linarith only [hs])
  · intro hs'
    exact isInverseMomentConstant_of hx hsum (hd.trans (by norm_num)) (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith only [hs']) (by linarith only [hs'])

end HarmonicMap
