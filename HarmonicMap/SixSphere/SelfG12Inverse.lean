module

public import HarmonicMap.SixSphere.InverseMoments
import HarmonicMap.SixSphere.SelfLengthBeta

/-!
# Inverse moment for (G12)

III.1.20, `main.tex` lines 9096–9100. Bound the rank-5.6 integral
from below using the cubic Taylor polynomial of `y ^ 1.6` at one
with `y = (1 + t) ^ (-1/2)`. This only uses the integrals of ranks
four through seven. For axes above one use rank seven directly.
-/

open MeasureTheory Real Set

public section

namespace HarmonicMap

private theorem g_twelve_polynomial {s : ℝ} (hs : 0 ≤ s) :
    56 * s ^ 5 - 7 + 84 * s ^ 10 - 8 * s ^ 15 ≤ 125 * s ^ 8 := by
  rw [← sub_nonneg]
  have h : 125 * s ^ 8 - (56 * s ^ 5 - 7 + 84 * s ^ 10 - 8 * s ^ 15) =
      (s - 1) ^ 4 * (7 + 28 * s + 70 * s ^ 2 + 140 * s ^ 3 + 245 * s ^ 4 +
        336 * s ^ 5 + 364 * s ^ 6 + 280 * s ^ 7 + 160 * s ^ 8 + 80 * s ^ 9 +
        32 * s ^ 10 + 8 * s ^ 11) := by ring
  rw [h]
  positivity

private theorem g_twelve_integrand {u : ℝ} (hu : 0 < u) :
    56 * u ^ (-(5 : ℝ) / 2) - 7 * u ^ (-(4 : ℝ) / 2) +
      84 * u ^ (-(6 : ℝ) / 2) - 8 * u ^ (-(7 : ℝ) / 2) ≤ 125 * u ^ (-(5.6 : ℝ) / 2) := by
  let s := u ^ (-(1 : ℝ) / 10)
  have he (n : ℕ) : u ^ (-(4 : ℝ) / 2) * s ^ n = u ^ (-4 / 2 + -1 / 10 * (n : ℝ)) := by
    unfold s
    rw [← Real.rpow_mul_natCast hu.le, Real.rpow_add hu]
  have h := mul_le_mul_of_nonneg_left (g_twelve_polynomial (s := s) (by unfold s; positivity))
    (Real.rpow_pos_of_pos hu (-(4 : ℝ) / 2)).le
  have h₅ := he 5
  have h₆ := he 10
  have h₇ := he 15
  have hm := he 8
  norm_num at h h₅ h₆ h₇ hm ⊢
  linarith only [h, h₅, h₆, h₇, hm]

private theorem g_twelve_rank : chiRatioBound 5.6 ≤ 1.072 := by
  let f := fun m t : ℝ => t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)
  have h₄ : IntegrableOn (f 4) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₅ : IntegrableOn (f 5) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₆ : IntegrableOn (f 6) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₇ : IntegrableOn (f 7) (Ioi 0) := lapB_integrableOn (by norm_num)
  have hsub : IntegrableOn (fun t => 56 * f 5 t - 7 * f 4 t) (Ioi 0) :=
    (h₅.const_mul _).sub (h₄.const_mul _)
  have hsum : IntegrableOn (fun t => 56 * f 5 t - 7 * f 4 t + 84 * f 6 t) (Ioi 0) :=
    hsub.add (h₆.const_mul _)
  have h : 56 * lapB 5 - 7 * lapB 4 + 84 * lapB 6 - 8 * lapB 7 ≤ 125 * lapB 5.6 := by
    change 56 * (∫ t in Ioi (0 : ℝ), f 5 t) - 7 * (∫ t in Ioi (0 : ℝ), f 4 t)
      + 84 * (∫ t in Ioi (0 : ℝ), f 6 t) - 8 * (∫ t in Ioi (0 : ℝ), f 7 t) ≤
        125 * (∫ t in Ioi (0 : ℝ), f 5.6 t)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h₅.const_mul _) (h₄.const_mul _),
      ← integral_add hsub (h₆.const_mul _), ← integral_sub hsum (h₇.const_mul _)]
    refine setIntegral_mono_on (hsum.sub (h₇.const_mul 8))
      ((lapB_integrableOn (m := 5.6) (by norm_num)).const_mul 125) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [f]
    linarith only [mul_le_mul_of_nonneg_left (g_twelve_integrand (u := 1 + t) (by positivity))
      (Real.rpow_pos_of_pos ht0 (-(1 : ℝ) / 2)).le]
  rw [lapB_four_eq, lapB_five_eq, lapB_six_eq, lapB_seven_eq] at h
  exact chiRatioBound_le (B := 1.232) (by norm_num) (by norm_num)
    (by linarith only [h, Real.pi_gt_d6]) (by norm_num)

/-- The inverse bound in (ID) for the small-spread projection of (G12). -/
theorem self_g_twelve_inverse {x : Fin 7 → ℝ} {s : ℝ} (hsum : ∑ i, x i = 7)
    (hs : 0.932 ≤ s) (hX : ∀ i, 0 ≤ x i ∧ x i ≤ 1.89) (hd : spread x ≤ 0.25) :
    IsInverseMomentConstant s x 0.080 := by
  have hx (i) := (hX i).1
  have hd' : spread x ≤ 1.35 := hd.trans (by norm_num)
  have hk (i) : 5.6 ≤ kVal x i := by
    apply kVal_ge i
    linarith only [hd, hx i, mul_nonneg (hx i) (sub_nonneg.mpr (hX i).2)]
  refine isInverseMomentConstant_of hx hsum hd' (η := 0.072) (cinv := 0.063)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by linarith only [hs])
    (by linarith only [hs])
  · exact fun i => chi_row hx hsum hd' i (by norm_num) (hk i)
      (g_twelve_rank.trans (by norm_num))
  intro i
  rcases le_total (x i) 1 with hi | hi
  · refine nuDiag_row hx hsum hd' i (by norm_num) (hk i) ?_
    exact (mul_le_mul (bVal_le_one (hx i) hi) g_twelve_rank
      (chiRatioBound_nonneg (by norm_num)) zero_le_one).trans (by norm_num)
  have hu := (hX i).2
  have hk₇ : 7 ≤ kVal x i := by
    apply kVal_ge i
    linarith only [hd, hu, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hu)]
  have hb : bVal (x i) ≤ 1.10 := by
    apply bVal_le (hx i)
    linarith only [hu, mul_nonneg (hx i) (sub_nonneg.mpr hu)]
  refine nuDiag_row hx hsum hd' i (by norm_num) hk₇ ?_
  exact (mul_le_mul hb chiRatioBound_r6 (chiRatioBound_nonneg (by norm_num))
    (by norm_num)).trans (by norm_num)

end HarmonicMap
