module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# III.1.8. The first two rows of the scalar comparison

Use the unreduced coefficient `D₋` in (FC). The exact rational values for
`Af` and `DF` exhibit the factor 1.4 between the rows. In (RC) we keep the
dependence of the angular coefficient on the even mass parameter `v`.
-/

public section

namespace HarmonicMap

/-- III.1.8, constants in (FC) and in the mixed mean term. -/
theorem self_row_constants (β γ : ℝ) :
    let a : ℝ := 0.56
    let b := 1 - a
    let c : ℝ := 1.6
    let Df : ℝ := 69.5
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * b ^ 2) - h₀
    let T := 70 * a - 15.75 * b + 37.5 * c
    let K₁ := 3.5 * a + 15.75 * b
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L₀ := β * a ^ 2
    let J := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let DH := 26.25 * L₀ + J
    let Dm := (110 * L₀ + 5 * J) / 7
    let Af := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - Dm
    let DF := 26.25 * L₀ + Dm - β * K₁ ^ 2 / Df + (β * T * K₁ / Df + Dm) ^ 2 / Af
    let W := 52.5 * L₀ + 16 * G + (135 / 11) * Q
    (b = 0.44 ∧ T = 92.27 ∧ K₁ = 8.89 ∧ h₀ = 0.29344 ∧ T₀ = 0.79556 ∧
      T ^ 2 = 8513.7529 ∧ K₁ ^ 2 = 79.0321 ∧ T * K₁ = 820.2803 ∧
      18 * h₀ ≥ 2.5 * a ^ 2) ∧
    (β = 0.30 → γ = 0.02 →
      L₀ = 0.09408 ∧ J = 1.584576 ∧ 0.60412 < G ∧ G < 0.60413 ∧
      20.49 < W ∧ W < 20.50 ∧ Lc = 16.8 ∧ Dm = 2.61024 ∧ DH = 4.054176 ∧
      Af = 47586459 / 6950000 ∧ DF = 1017606476439 / 99138456250 ∧
      6.84 < Af ∧ DH ≤ DF ∧ DF < 10.3) ∧
    (β = 0.42 → γ = 0.08 →
      L₀ = 0.131712 ∧ J = 2.2184064 ∧ 0.71595 < G ∧ G < 0.71596 ∧
      25.73 < W ∧ W < 25.74 ∧ Lc = 23.52 ∧ Dm = 1.4 * 2.61024 ∧ DH = 1.4 * 4.054176 ∧
      Af = 1.4 * (47586459 / 6950000) ∧ DF = 1.4 * (1017606476439 / 99138456250) ∧
      1.4 * 6.84 < Af ∧ DH ≤ DF ∧ DF < 1.4 * 10.3) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩ <;> rintro rfl rfl <;> norm_num

private theorem row_rc {s Z R v C G Lc DH DF κ Y p q U : ℝ}
    (hs : 0.704 < s) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hG : U ≤ G / C) (hκ : 0 < κ) (hD : DH ≤ DF)
    (hU : Lc ^ 2 / (32 * κ) ≤ U) (hY : 0 ≤ Y) (hp : 0 ≤ p)
    (hleft : DH - U ≤ 18 * 0.704 * Y)
    (hright : DH - U + Lc ^ 2 / (32 * κ) ≤ 18 * 0.704 * (Y + p))
    (hcost : 0.015 * (DF - DH) * Z ≤ q) :
    let D₀ := G / C - Lc ^ 2 * v / (32 * κ)
    0 ≤ D₀ ∧ R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * Z * v * (1 - v)) ≤
      R * (Y * (1 - v) + (p + q) * v * (1 - v)) := by
  intro D₀
  have h1 := sub_nonneg.mpr hv'
  have hs' : 0 < s := lt_trans (by norm_num) hs
  have hδ : 0 ≤ Lc ^ 2 / (32 * κ) := by positivity
  have hd : D₀ = G / C - Lc ^ 2 / (32 * κ) * v := by unfold D₀; ring
  refine ⟨sub_nonneg.mpr ?_, ?_⟩
  · rw [mul_div_right_comm]
    exact (mul_le_of_le_one_right hδ hv').trans (hU.trans hG)
  have ha : max (DH - D₀) 0 / (18 * s) ≤ Y + p * v := by
    rw [div_le_iff₀ (by positivity : 0 < 18 * s)]
    apply max_le _ (by positivity)
    rw [hd]
    linarith only [hG, mul_le_mul_of_nonneg_right hleft h1,
      mul_le_mul_of_nonneg_right hright hv,
      mul_le_mul_of_nonneg_right hs.le (show 0 ≤ Y + p * v by positivity)]
  have hb : 0.015 * max (DF - max D₀ DH) 0 * Z ≤ q := by
    have hh : max (DF - max D₀ DH) 0 ≤ DF - DH :=
      max_le (sub_le_sub_left (le_max_right _ _) _) (sub_nonneg.mpr hD)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hZ).trans hcost
  apply mul_le_mul_of_nonneg_left _ hR
  exact (add_le_add (mul_le_mul_of_nonneg_right ha h1)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hv) h1)).trans_eq (by ring)

/-- III.1.8, (RC) with the initial inverse-moment bounds for `C`.
Row I uses `κ = 4.5`. Row II uses `κ = 9` or `κ = 6.3`. -/
theorem self_row_projection_cost (β γ : ℝ) {s Z R v C : ℝ}
    (hs : 0.704 < s) (hZ : 0 ≤ Z) (hZ' : Z < 2.323) (hR : 0 ≤ R)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hC : 0 < C) :
    let a : ℝ := 0.56
    let b := 1 - a
    let c : ℝ := 1.6
    let Df : ℝ := 69.5
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * b ^ 2) - h₀
    let T := 70 * a - 15.75 * b + 37.5 * c
    let K₁ := 3.5 * a + 15.75 * b
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L₀ := β * a ^ 2
    let J := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let DH := 26.25 * L₀ + J
    let Dm := (110 * L₀ + 5 * J) / 7
    let Af := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - Dm
    let DF := 26.25 * L₀ + Dm - β * K₁ ^ 2 / Df + (β * T * K₁ / Df + Dm) ^ 2 / Af
    let D₀ := fun κ : ℝ => G / C - Lc ^ 2 * v / (32 * κ)
    let RC := fun κ : ℝ => R * (max (DH - D₀ κ) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max (D₀ κ) DH) 0 * Z * v * (1 - v))
    (β = 0.30 → γ = 0.02 →
      Lc ^ 2 / (32 * 4.5) = 1.96 ∧
      1.96 / (18 * s) + 0.015 * (DF - DH) * Z < 0.394 ∧
      (C ≤ 0.164 → 0 ≤ D₀ 4.5 ∧ RC 4.5 ≤ R * (0.030 * (1 - v) + 0.394 * v * (1 - v))) ∧
      (C ≤ 0.213 → 0 ≤ D₀ 4.5 ∧ RC 4.5 ≤ R * (0.097 * (1 - v) + 0.394 * v * (1 - v)))) ∧
    (β = 0.42 → γ = 0.08 → C ≤ 0.120 →
      DH < G / C ∧ 0.015 * (DF - DH) < 0.144 ∧
      (0 ≤ D₀ 9 ∧ RC 9 ≤ R * ((0.131 + 0.144 * Z) * v * (1 - v))) ∧
      (0 ≤ D₀ 6.3 ∧ RC 6.3 ≤ R * ((0.194 + 0.144 * Z) * v * (1 - v)))) := by
  intro a b c Df h₀ T₀ T K₁ G L₀ J Lc DH Dm Af DF D₀ RC
  have hc := self_row_constants β γ
  constructor
  · intro hβ hγ
    obtain ⟨-, -, hG, -, -, -, hL, -, hH, -, -, -, hD, hF⟩ := hc.2.1 hβ hγ
    change DH = 4.054176 at hH
    change Lc = 16.8 at hL
    change DF < 10.3 at hF
    change 0.60412 < G at hG
    have hc' : 0.015 * (DF - DH) * Z < 0.239 := by
      linarith only [mul_le_mul_of_nonneg_right hF.le hZ,
        congrArg (· * Z) hH, hZ']
    refine ⟨by rw [hL]; norm_num, ?_, ?_, ?_⟩
    · have hs' : 0 < 18 * s := by linarith only [hs]
      have hi : 1.96 / (18 * s) < 0.155 := by
        rw [div_lt_iff₀ hs']
        linarith only [hs]
      linarith only [hi, hc']
    · intro hC'
      have hg : 3.68 ≤ G / C := by
        rw [le_div_iff₀ hC]
        linarith only [hC', hG]
      have h := row_rc (Lc := Lc) (DH := DH) (DF := DF) (κ := 4.5) (Y := 0.030) (p := 0.155)
        hs hZ hR hv hv' hg (by norm_num) hD (by rw [hL]; norm_num)
        (by norm_num) (by norm_num) (by rw [hH]; norm_num) (by rw [hH, hL]; norm_num) hc'.le
      rw [show (0.155 : ℝ) + 0.239 = 0.394 by norm_num] at h
      exact h
    · intro hC'
      have hg : 2.83 ≤ G / C := by
        rw [le_div_iff₀ hC]
        linarith only [hC', hG]
      have h := row_rc (Lc := Lc) (DH := DH) (DF := DF) (κ := 4.5) (Y := 0.097) (p := 0.155)
        hs hZ hR hv hv' hg (by norm_num) hD (by rw [hL]; norm_num)
        (by norm_num) (by norm_num) (by rw [hH]; norm_num) (by rw [hH, hL]; norm_num) hc'.le
      rw [show (0.155 : ℝ) + 0.239 = 0.394 by norm_num] at h
      exact h
  · intro hβ hγ hC'
    obtain ⟨-, -, hG, -, -, -, hL, -, hH, -, -, -, hD, hF⟩ := hc.2.2 hβ hγ
    change DH = 1.4 * 4.054176 at hH
    change Lc = 23.52 at hL
    change DF < 1.4 * 10.3 at hF
    change 0.71595 < G at hG
    have hg : 5.965 ≤ G / C := by
      rw [le_div_iff₀ hC]
      linarith only [hC', hG]
    have hc' : 0.015 * (DF - DH) < 0.144 := by linarith only [hH, hF]
    have hcost := mul_le_mul_of_nonneg_right hc'.le hZ
    refine ⟨by linarith only [hH, hg], hc', ?_, ?_⟩
    · have h := row_rc (Lc := Lc) (DH := DH) (DF := DF) (κ := 9) (Y := 0) (p := 0.131)
        hs hZ hR hv hv' hg (by norm_num) hD (by rw [hL]; norm_num)
        (by norm_num) (by norm_num) (by rw [hH]; norm_num) (by rw [hH, hL]; norm_num) hcost
      rw [zero_mul, zero_add] at h
      exact h
    · have h := row_rc (Lc := Lc) (DH := DH) (DF := DF) (κ := 6.3) (Y := 0) (p := 0.194)
        hs hZ hR hv hv' hg (by norm_num) hD (by rw [hL]; norm_num)
        (by norm_num) (by norm_num) (by rw [hH]; norm_num) (by rw [hH, hL]; norm_num) hcost
      rw [zero_mul, zero_add] at h
      exact h

/-- The two specializations of `H` from (GC) and the sign of the odd coefficient.
The variable `x` is `(1-s)/t`, so `w = z*x`. -/
theorem self_row_odd_coefficient (β γ : ℝ) {z x d t X : ℝ}
    (hz : 0 ≤ z) (hz' : z < 2.323) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht' : t < 1.8) (hX : X ≤ 2.963) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let A₀ := 0.36 + 3 * γ / 11
    let G := A₀ + β * T₀
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * z * (x + 1 / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    let w := z * x
    let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
      g / (15 * (1 - 13 * z / 54))
    let O := H - 0.10 + γ - 13 / 44 * Q * (X - 1)
    (β = 0.30 → γ = 0.02 → H = A + G * d / 18 ∧ 0 < O) ∧
    (β = 0.42 → γ = 0.08 → H = 1.4 * A + G * d / 18 ∧ 0 < O) := by
  intro a h₀ T₀ Q A₀ G g L B H w A O
  have hg : 0 ≤ g := div_nonneg ht (by linarith only [ht'])
  have hi : 0 ≤ g / (15 * (1 - 13 * z / 54)) :=
    div_nonneg hg (by linarith only [hz'])
  have hA : 0.3818 ≤ A := by
    unfold A w
    linarith only [hi, hz, mul_nonneg hz hx]
  constructor
  · intro hβ hγ
    have he : H = A + G * d / 18 := by
      dsimp only [H, A, G, B, L, w, a]
      rw [hβ, div_mul_eq_div_div g 15]
      ring
    have hG : 0 ≤ G := by dsimp only [G, A₀, T₀, h₀, a]; rw [hβ, hγ]; norm_num
    refine ⟨he, ?_⟩
    dsimp only [O, Q]
    rw [he, hγ]
    linarith only [hA, mul_nonneg hG hd, hX]
  · intro hβ hγ
    have he : H = 1.4 * A + G * d / 18 := by
      dsimp only [H, A, G, B, L, w, a]
      rw [hβ, div_mul_eq_div_div g 15]
      ring
    have hG : 0 ≤ G := by dsimp only [G, A₀, T₀, h₀, a]; rw [hβ, hγ]; norm_num
    refine ⟨he, ?_⟩
    dsimp only [O, Q]
    rw [he, hγ]
    linarith only [hA, mul_nonneg hG hd, hX]

end HarmonicMap
