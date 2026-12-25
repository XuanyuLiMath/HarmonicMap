module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import HarmonicMap.Defs.OddReserve

/-!
# The pair estimate of the odd exterior reserve

The real inequalities behind (E.JW) of `main.tex` (II.D, lines 4042–4109): the gain obtained
from one unordered pair of axes of the singular frame, in terms of the symmetric test weight
`pairF`, together with the elementary bounds on `spreadGain` used to pin its parameter.
-/

@[expose] public section

namespace HarmonicMap

/-- The cross-term identity of the two pair contributions of (E.JW). -/
theorem pair_cross_identity {τ l b X Y b' : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hd : b' = b + τ * (X - Y) / (X * Y)) :
    b' * ((1 - l) * X - Y) / (X + 2 * Y) - b * ((1 - l) * Y - X) / (Y + 2 * X)
      = (X - Y) * (b * (3 - 2 * l) * (X + Y) / ((X + 2 * Y) * (Y + 2 * X))
        + τ * ((1 - l) * X - Y) / (X * Y * (X + 2 * Y))) := by
  subst hd
  have hX2Y : X + 2 * Y ≠ 0 := by positivity
  have hY2X : Y + 2 * X ≠ 0 := by positivity
  have hXY : X * Y ≠ 0 := by positivity
  field_simp
  ring

/-- The sum of the two pair contributions, after factoring the common `(X - Y)^2`. -/
theorem pairTerm_sum_eq {β τ l X Y b b' f : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hd : b' = b + τ * (X - Y) / (X * Y)) :
    pairTerm β τ l X Y b' f + pairTerm β τ l Y X b f
      = (X - Y) ^ 2 * (5 * β / 6 * (τ * f - X * Y * f ^ 2 / 2)
        + β / 6 * (X * Y * f * b * (3 - 2 * l) * (X + Y) / ((X + 2 * Y) * (Y + 2 * X))
          + τ * f * ((1 - l) * X - Y) / (X + 2 * Y))
        - β / 12 * (52.5 * β / 3.96) * (X * Y) * f ^ 2
          * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X))) := by
  have h1 : X + 2 * Y ≠ 0 := by positivity
  have h2 : Y + 2 * X ≠ 0 := by positivity
  have hXY : X * Y ≠ 0 := by positivity
  rw [pairTerm, pairTerm, hd]
  field_simp
  ring

/-- The bracket of (E.JW), decomposed as `β H` plus three pieces. -/
theorem pairBracket_decomp {β τ l X Y b b' f : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    5 * β / 6 * (τ * f - X * Y * f ^ 2 / 2)
      + β / 6 * (X * Y * f * b * (3 - 2 * l) * (X + Y) / ((X + 2 * Y) * (Y + 2 * X))
        + τ * f * ((1 - l) * X - Y) / (X + 2 * Y))
      - β / 12 * (52.5 * β / 3.96) * (X * Y) * f ^ 2
        * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X))
      = β * ((5 / 6 - 0.211 / 18) * (τ * f) + (5.98096 / 54) * (X * Y * f / (X + Y))
          - (7.16 / 12) * (X * Y * f ^ 2))
        + β / 6 * (τ * f) * (((1 - l) * X - Y) / (X + 2 * Y) + 0.211 / 3)
        + β * (X * Y * f) * (1 / 6 * b * (3 - 2 * l) * ((X + Y) / ((X + 2 * Y) * (Y + 2 * X)))
          - 5.98096 / 54 / (X + Y))
        + β * (X * Y * f ^ 2) * (1 / 12 * (2.16 - 52.5 * β / 3.96
          * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)))) := by
  have h1 : X + 2 * Y ≠ 0 := by positivity
  have h2 : Y + 2 * X ≠ 0 := by positivity
  have hS : X + Y ≠ 0 := by positivity
  field_simp
  ring

/-- The final numeric assembly of (E.JW) for one pair, in abstract moments. -/
theorem pairGain_assemble {q β H Br m1 m2 m3 m4 m5 : ℝ} (hq : 0 ≤ q) (hβ : 0.425 ≤ β) (hH0 : 0 ≤ H)
    (hBrge : β * H ≤ Br)
    (hfinal : 2 / 98 * (0.1 * (4 * m1) + 0.38 * (4 * m2) + 1.45 * (4 * m3))
      ≤ 0.425 * H + 2 * (0.308 / 98) * 2.578 ^ 2 / 3 * (4 / 9 * m1))
    (hHsl : 2 * (0.308 / 98) * 2.578 ^ 2 / 3 * (4 / 9 * m1) ≤ 2 * (0.308 / 98 * m5 / 3 * m4)) :
    q * (2 / 98 * (0.1 * (4 * m1) + 0.38 * (4 * m2) + 1.45 * (4 * m3)))
      ≤ q * Br + 2 * (0.308 / 98 * m5 / 3 * q * m4) := by
  have h0425 : 0.425 * H ≤ β * H := mul_le_mul_of_nonneg_right hβ hH0
  have hcore : 2 / 98 * (0.1 * (4 * m1) + 0.38 * (4 * m2) + 1.45 * (4 * m3))
      ≤ Br + 2 * (0.308 / 98 * m5 / 3 * m4) := by linarith
  calc q * (2 / 98 * (0.1 * (4 * m1) + 0.38 * (4 * m2) + 1.45 * (4 * m3)))
      ≤ q * (Br + 2 * (0.308 / 98 * m5 / 3 * m4)) := mul_le_mul_of_nonneg_left hcore hq
    _ = q * Br + 2 * (0.308 / 98 * m5 / 3 * q * m4) := by ring

/-- The pair gain for one ordered pair of axes. -/
theorem pair_gain_of_le {β τ l b₁ X Y b b' : ℝ} (hY : 0 < Y) (hXY : Y ≤ X) (hβ : 0.425 ≤ β)
    (hτ : 0 ≤ τ) (_hl0 : 0 ≤ l) (hl : l ≤ 0.211) (hb : 0.58 ≤ b) (hb1 : b ≤ b₁)
    (hb' : 0.58 ≤ b') (hb1' : b' ≤ b₁) (hd : b' = b + τ * (X - Y) / (X * Y))
    (hB : 52.5 * β / 3.96 * b₁ ^ 2 ≤ 3.24) :
    2 / 98 * (X - Y) ^ 2 * (0.1 * (4 * X * Y / (X + Y) ^ 2) + 0.38 * (4 * τ / (X + Y))
        + 1.45 * (4 * τ ^ 2 / (X * Y)))
      ≤ pairTerm β τ l X Y b' (pairF τ X Y) + pairTerm β τ l Y X b (pairF τ X Y)
        + 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X - Y) ^ 2
          * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) := by
  have hX : 0 < X := lt_of_lt_of_le hY hXY
  have hP : 0 < X * Y := mul_pos hX hY
  have hS : 0 < X + Y := by linarith
  have h1 : 0 < X + 2 * Y := by linarith
  have h2 : 0 < Y + 2 * X := by linarith
  have hβ0 : 0 < β := by linarith
  set f := pairF τ X Y with hf_def
  have hf0 : 0 ≤ f := by rw [hf_def, pairF]; positivity
  have hA1 : 0 ≤ τ ^ 2 / (X * Y) := by positivity
  have hA2 : 0 ≤ τ / (X + Y) := by positivity
  have hA3 : 0 ≤ X * Y / (X + Y) ^ 2 := by positivity
  have ef : τ * f = (0.985 * (τ ^ 2 / (X * Y)) + 0.132 * (τ / (X + Y))) / 1.432 := by
    rw [hf_def, pairF]; field_simp
  have eg : X * Y * f / (X + Y)
      = (0.985 * (τ / (X + Y)) + 0.132 * (X * Y / (X + Y) ^ 2)) / 1.432 := by
    rw [hf_def, pairF]; field_simp
  have eh : X * Y * f ^ 2 = (0.970225 * (τ ^ 2 / (X * Y)) + 0.26004 * (τ / (X + Y))
      + 0.017424 * (X * Y / (X + Y) ^ 2)) / 1.432 ^ 2 := by
    rw [hf_def, pairF]; field_simp; ring
  clear_value f
  have hb0 : (0:ℝ) ≤ b := by linarith
  have hb'0 : (0:ℝ) ≤ b' := by linarith
  have h3l0 : (0:ℝ) ≤ 3 - 2 * l := by linarith
  -- real facts independent of `H` and `Br`
  have hr1 : -(0.211 / 3) ≤ ((1 - l) * X - Y) / (X + 2 * Y) := by
    rw [le_div_iff₀ h1]
    nlinarith [mul_nonneg (sub_nonneg.2 hl) hX.le, sub_nonneg.2 hXY, hY.le]
  have hr2 : (4 / 9) / (X + Y) ≤ (X + Y) / ((X + 2 * Y) * (Y + 2 * X)) := by
    rw [div_le_div_iff₀ hS (mul_pos h1 h2)]
    nlinarith [sq_nonneg (X - Y)]
  have hr2' : 4 / 9 * (X * Y / (X + Y) ^ 2) ≤ X * Y / ((X + 2 * Y) * (Y + 2 * X)) := by
    have hid : X * Y / ((X + 2 * Y) * (Y + 2 * X)) - 4 / 9 * (X * Y / (X + Y) ^ 2)
        = X * Y * (X - Y) ^ 2 / ((X + 2 * Y) * (Y + 2 * X) * (9 * (X + Y) ^ 2)) := by
      field_simp; ring
    have hnn : 0 ≤ X * Y * (X - Y) ^ 2 / ((X + 2 * Y) * (Y + 2 * X) * (9 * (X + Y) ^ 2)) := by
      positivity
    linarith [hid, hnn]
  have h3l : (2.578 : ℝ) ^ 2 ≤ (3 - 2 * l) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hp1 : 0 ≤ β / 6 * (τ * f) * (((1 - l) * X - Y) / (X + 2 * Y) + 0.211 / 3) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ hf0)) (by linarith [hr1])
  have hp2 : 0 ≤ β * (X * Y * f) * (1 / 6 * b * (3 - 2 * l)
      * ((X + Y) / ((X + 2 * Y) * (Y + 2 * X))) - 5.98096 / 54 / (X + Y)) := by
    refine mul_nonneg (mul_nonneg hβ0.le (by positivity)) ?_
    have hge : 5.98096 / 54 / (X + Y)
        ≤ 1 / 6 * b * (3 - 2 * l) * ((X + Y) / ((X + 2 * Y) * (Y + 2 * X))) := by
      calc 5.98096 / 54 / (X + Y)
          = 1 / 6 * 0.58 * 2.578 * ((4 / 9) / (X + Y)) := by ring
        _ ≤ 1 / 6 * b * (3 - 2 * l) * ((X + Y) / ((X + 2 * Y) * (Y + 2 * X))) := by
            apply mul_le_mul
            · apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hb (by norm_num)
              · linarith
              · norm_num
              · exact mul_nonneg (by norm_num) hb0
            · exact hr2
            · positivity
            · exact mul_nonneg (mul_nonneg (by norm_num) hb0) h3l0
    linarith
  have hp3 : 0 ≤ β * (X * Y * f ^ 2) * (1 / 12 * (2.16 - 52.5 * β / 3.96
      * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)))) := by
    refine mul_nonneg (mul_nonneg hβ0.le (by positivity)) ?_
    have hbpsq : b' ^ 2 ≤ b₁ ^ 2 := pow_le_pow_left₀ (by linarith) hb1' 2
    have hbsq : b ^ 2 ≤ b₁ ^ 2 := pow_le_pow_left₀ (by linarith) hb1 2
    have hr3 : Y / (X + 2 * Y) + X / (Y + 2 * X) ≤ 2 / 3 := by
      rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) (by norm_num)]
      nlinarith [sq_nonneg (X - Y)]
    have hMpos : 0 < 52.5 * β / 3.96 := by positivity
    have hbound : Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)
        ≤ Y * b₁ ^ 2 / (X + 2 * Y) + X * b₁ ^ 2 / (Y + 2 * X) := by gcongr
    have hb2 : Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X) ≤ b₁ ^ 2 * (2 / 3) := by
      calc Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)
          ≤ Y * b₁ ^ 2 / (X + 2 * Y) + X * b₁ ^ 2 / (Y + 2 * X) := hbound
        _ = b₁ ^ 2 * (Y / (X + 2 * Y) + X / (Y + 2 * X)) := by ring
        _ ≤ b₁ ^ 2 * (2 / 3) := mul_le_mul_of_nonneg_left hr3 (sq_nonneg _)
    have hkey : 52.5 * β / 3.96 * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)) ≤ 2.16 := by
      calc 52.5 * β / 3.96 * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X))
          ≤ 52.5 * β / 3.96 * (b₁ ^ 2 * (2 / 3)) := mul_le_mul_of_nonneg_left hb2 hMpos.le
        _ = 52.5 * β / 3.96 * b₁ ^ 2 * (2 / 3) := by ring
        _ ≤ 3.24 * (2 / 3) := mul_le_mul_of_nonneg_right hB (by norm_num)
        _ = 2.16 := by norm_num
    linarith [hkey]
  have hHshare_lower : 2 * (0.308 / 98) * 2.578 ^ 2 / 3 * (4 / 9 * (X * Y / (X + Y) ^ 2))
      ≤ 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) := by
    have h_prod : 2.578 ^ 2 * (4 / 9 * (X * Y / (X + Y) ^ 2))
        ≤ (3 - 2 * l) ^ 2 * (X * Y / ((X + 2 * Y) * (Y + 2 * X))) :=
      mul_le_mul h3l hr2' (by positivity) (by positivity)
    calc 2 * (0.308 / 98) * 2.578 ^ 2 / 3 * (4 / 9 * (X * Y / (X + Y) ^ 2))
        = 2 * (0.308 / 98) / 3 * (2.578 ^ 2 * (4 / 9 * (X * Y / (X + Y) ^ 2))) := by ring
      _ ≤ 2 * (0.308 / 98) / 3 * ((3 - 2 * l) ^ 2 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) :=
          mul_le_mul_of_nonneg_left h_prod (by norm_num)
      _ = 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) := by ring
  -- `H` and the final atom comparison
  set H : ℝ := (5 / 6 - 0.211 / 18) * (τ * f) + (5.98096 / 54) * (X * Y * f / (X + Y))
    - (7.16 / 12) * (X * Y * f ^ 2) with hH_def
  have hHval : H = 2916191 / 10310400 * (τ ^ 2 / (X * Y))
      + 7370987 / 96660000 * (τ / (X + Y)) + 414007 / 80550000 * (X * Y / (X + Y) ^ 2) := by
    rw [hH_def, ef, eg, eh]; ring
  clear_value H
  have hH0 : 0 ≤ H := by rw [hHval]; positivity
  have hfinal : 2 / 98 * (0.1 * (4 * (X * Y / (X + Y) ^ 2)) + 0.38 * (4 * (τ / (X + Y)))
        + 1.45 * (4 * (τ ^ 2 / (X * Y))))
      ≤ 0.425 * H + 2 * (0.308 / 98) * 2.578 ^ 2 / 3 * (4 / 9 * (X * Y / (X + Y) ^ 2)) := by
    rw [hHval]; clear hH_def hHval hHshare_lower hp1 hp2 hp3 hr1 hr2 hr2'
    linarith [hA1, hA2, hA3]
  -- `Br` and `β H ≤ Br`
  set Br : ℝ := 5 * β / 6 * (τ * f - X * Y * f ^ 2 / 2)
    + β / 6 * (X * Y * f * b * (3 - 2 * l) * (X + Y) / ((X + 2 * Y) * (Y + 2 * X))
      + τ * f * ((1 - l) * X - Y) / (X + 2 * Y))
    - β / 12 * (52.5 * β / 3.96) * (X * Y) * f ^ 2
      * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)) with hBr_def
  have heq : pairTerm β τ l X Y b' f + pairTerm β τ l Y X b f = (X - Y) ^ 2 * Br := by
    rw [hBr_def]; exact pairTerm_sum_eq hX hY hd
  have hBrdecomp : Br = β * H
      + β / 6 * (τ * f) * (((1 - l) * X - Y) / (X + 2 * Y) + 0.211 / 3)
      + β * (X * Y * f) * (1 / 6 * b * (3 - 2 * l) * ((X + Y) / ((X + 2 * Y) * (Y + 2 * X)))
        - 5.98096 / 54 / (X + Y))
      + β * (X * Y * f ^ 2) * (1 / 12 * (2.16 - 52.5 * β / 3.96
        * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)))) := by
    rw [hBr_def, hH_def]; exact pairBracket_decomp hX hY
  clear_value Br
  have hBrge : β * H ≤ Br := by
    rw [hBrdecomp]
    clear hBrdecomp heq hBr_def hH_def hHval hfinal hHshare_lower
    linarith [hp1, hp2, hp3]
  have hsq : (0:ℝ) ≤ (X - Y) ^ 2 := sq_nonneg _
  rw [heq, show 2 / 98 * (X - Y) ^ 2 * (0.1 * (4 * X * Y / (X + Y) ^ 2) + 0.38 * (4 * τ / (X + Y))
        + 1.45 * (4 * τ ^ 2 / (X * Y)))
      = (X - Y) ^ 2 * (2 / 98 * (0.1 * (4 * (X * Y / (X + Y) ^ 2)) + 0.38 * (4 * (τ / (X + Y)))
        + 1.45 * (4 * (τ ^ 2 / (X * Y))))) from by ring]
  exact pairGain_assemble hsq hβ hH0 hBrge hfinal hHshare_lower

/-- The pair gain for an unordered pair of axes. -/
theorem pair_gain {β τ l b₁ X Y b b' : ℝ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0.425 ≤ β)
    (hτ : 0 ≤ τ) (hl0 : 0 ≤ l) (hl : l ≤ 0.211) (hb : 0.58 ≤ b) (hb1 : b ≤ b₁)
    (hb' : 0.58 ≤ b') (hb1' : b' ≤ b₁) (hd : b' = b + τ * (X - Y) / (X * Y))
    (hB : 52.5 * β / 3.96 * b₁ ^ 2 ≤ 3.24) :
    2 / 98 * (X - Y) ^ 2 * (0.1 * (4 * X * Y / (X + Y) ^ 2) + 0.38 * (4 * τ / (X + Y))
        + 1.45 * (4 * τ ^ 2 / (X * Y)))
      ≤ pairTerm β τ l X Y b' (pairF τ X Y) + pairTerm β τ l Y X b (pairF τ X Y)
        + 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X - Y) ^ 2
          * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) := by
  rcases le_total Y X with h | h
  · exact pair_gain_of_le hY h hβ hτ hl0 hl hb hb1 hb' hb1' hd hB
  · have hX0 := hX.ne'
    have hY0 := hY.ne'
    have hd' : b = b' + τ * (Y - X) / (Y * X) := by rw [hd]; field_simp; ring
    have hpf : pairF τ Y X = pairF τ X Y := by
      rw [pairF, pairF, mul_comm Y X, add_comm Y X]
    have key := pair_gain_of_le hX h hβ hτ hl0 hl hb' hb1' hb hb1 hd' hB
    rw [hpf] at key
    calc 2 / 98 * (X - Y) ^ 2 * (0.1 * (4 * X * Y / (X + Y) ^ 2) + 0.38 * (4 * τ / (X + Y))
            + 1.45 * (4 * τ ^ 2 / (X * Y)))
        = 2 / 98 * (Y - X) ^ 2 * (0.1 * (4 * Y * X / (Y + X) ^ 2) + 0.38 * (4 * τ / (Y + X))
            + 1.45 * (4 * τ ^ 2 / (Y * X))) := by ring
      _ ≤ pairTerm β τ l Y X b (pairF τ X Y) + pairTerm β τ l X Y b' (pairF τ X Y)
            + 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (Y - X) ^ 2
              * (Y * X / ((Y + 2 * X) * (X + 2 * Y)))) := key
      _ = pairTerm β τ l X Y b' (pairF τ X Y) + pairTerm β τ l Y X b (pairF τ X Y)
            + 2 * (0.308 / 98 * (3 - 2 * l) ^ 2 / 3 * (X - Y) ^ 2
              * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))) := by ring

/-- The termwise form of the pair summand of (E.JW): `pairTerm` splits into the quadratic part of
the exterior estimate, a linear and a quadratic row-cost contribution. -/
theorem pairTerm_termwise {β τ l X Y b f : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    pairTerm β τ l X Y b f
      = 26.25 * β / 63 * (X * Y * ((-(X - Y) * f) * (τ * (1 / X - 1) - τ * (1 / Y - 1))
          - (-(X - Y) * f) ^ 2 / 2))
        + 0.792 / 63 * ((52.5 * β / 3.96 * Y * b * f)
          * (X * (X - Y) * ((1 - l) * X - Y) / (X + 2 * Y)))
        - 0.396 / 63 * ((52.5 * β / 3.96 * Y * b * f) ^ 2
          * (X * (X - Y) ^ 2 / (X + 2 * Y))) := by
  rw [pairTerm]
  field_simp
  ring

/-- The symmetry of the pair weight `pairF`. -/
theorem pairF_symm (τ X Y : ℝ) : pairF τ Y X = pairF τ X Y := by
  rw [pairF, pairF, mul_comm Y X, add_comm Y X]

/-- `spreadGain x ≤ 0.211` whenever the spread is at most `0.1176`. -/
theorem spreadGain_le_of {x : Fin 7 → ℝ} (hd : spread x ≤ 0.1176) : spreadGain x ≤ 0.211 := by
  have hdnn : 0 ≤ spread x := by rw [spread]; positivity
  rw [spreadGain, div_le_iff₀ (by linarith : (0:ℝ) < 9 + 23 * spread x)]
  linarith

/-- `0 ≤ spreadGain x`. -/
theorem spreadGain_nonneg (x : Fin 7 → ℝ) : 0 ≤ spreadGain x := by
  have hdnn : 0 ≤ spread x := by rw [spread]; positivity
  rw [spreadGain]
  positivity

end HarmonicMap
