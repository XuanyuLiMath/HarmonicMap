module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# III.1.9. Short-range angular projection costs

Estimate (RC) at the three choices of inverse-moment constant and mean
payment. The first and third bounds use `Z = z * R`, while the second
retains `Z`. Only the third comparison reduces the lowering coefficient.
-/

public section

namespace HarmonicMap

private theorem short_projection {s S Z R v y W p q G C Lc κ DH DF : ℝ}
    (hs : S ≤ s) (hZ : 0 ≤ Z) (hZ' : Z ≤ W * y) (hy : 0 ≤ y)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hS : 0 < S) (hκ : 0 < κ) (hp : 0 ≤ p)
    (hD : DH ≤ DF) (hG : DH ≤ G / C) (hu : Lc ^ 2 / (32 * κ) ≤ G / C)
    (ha : DH - G / C + Lc ^ 2 / (32 * κ) ≤ 18 * S * p)
    (hb : 0.015 * (DF - DH) * W ≤ q) :
    let D₀ := G / C - Lc ^ 2 * v / (32 * κ)
    0 ≤ D₀ ∧ R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * Z * v * (1 - v)) ≤
      R * ((p + q * y) * v * (1 - v)) := by
  intro D₀
  have hs' := hS.trans_le hs
  have h1 := sub_nonneg.mpr hv'
  have hd : D₀ = G / C - Lc ^ 2 / (32 * κ) * v := by unfold D₀; ring
  refine ⟨?_, ?_⟩
  · rw [hd]
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity) hv').trans hu)
  have hleft : max (DH - D₀) 0 / (18 * s) ≤ p * v := by
    rw [div_le_iff₀ (by positivity : 0 < 18 * s)]
    apply max_le _ (by positivity)
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_right hG h1, mul_le_mul_of_nonneg_right ha hv,
      mul_le_mul_of_nonneg_right hs (mul_nonneg hp hv)]
  have hright : 0.015 * max (DF - max D₀ DH) 0 * Z ≤ q * y := by
    have hh : max (DF - max D₀ DH) 0 ≤ DF - DH :=
      max_le (sub_le_sub_left (le_max_right _ _) _) (sub_nonneg.mpr hD)
    calc
      _ ≤ 0.015 * (DF - DH) * (W * y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hZ' hZ
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hD))
      _ ≤ q * y := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hy
  apply mul_le_mul_of_nonneg_left _ hR
  exact (add_le_add (mul_le_mul_of_nonneg_right hleft h1)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hright hv) h1)).trans_eq (by ring)

/-- (RC) in III.1.9, including the (FC) signs for the third row. -/
theorem self_short_reserve (β γ : ℝ) {s z Z R v : ℝ}
    (hs : 0.816 ≤ s) (hz : 0 ≤ z) (hZ : Z = z * R) (hR : 0 ≤ R)
    (hR' : R ≤ 1.39) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let a : ℝ := 0.56
    let b := 1 - a
    let c : ℝ := 1.6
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
    let Af := fun Df D' : ℝ => β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - D'
    let DF := fun Df D' : ℝ => 26.25 * L₀ + D' - β * K₁ ^ 2 / Df +
      (β * T * K₁ / Df + D') ^ 2 / Af Df D'
    let D₀ := fun C κ : ℝ => G / C - Lc ^ 2 * v / (32 * κ)
    let RC := fun C κ Df D' : ℝ => R * (max (DH - D₀ C κ) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF Df D' - max (D₀ C κ) DH) 0 * Z * v * (1 - v))
    (β = 0.30 → γ = 0.02 →
      0 ≤ D₀ 0.108 5.8 ∧ RC 0.108 5.8 69.5 Dm ≤ R * (0.132 * z * v * (1 - v))) ∧
    (β = 0.42 → γ = 0.08 →
      0 ≤ D₀ 0.10 6.3 ∧ RC 0.10 6.3 69.5 Dm ≤ R * ((0.087 + 0.132 * Z) * v * (1 - v))) ∧
    (β = 0.47 → γ = 0.08 → 0.865 ≤ s → R ≤ 1.138 →
      0 < Af 68 (0.70 * Dm) ∧ DH ≤ DF 68 (0.70 * Dm) ∧ 0 ≤ D₀ 0.097 12 ∧
      RC 0.097 12 68 (0.70 * Dm) ≤ R * ((0.024 + 0.093 * z) * v * (1 - v))) := by
  intro a b c h₀ T₀ T K₁ G L₀ J Lc DH Dm Af DF D₀ RC
  have hZ0 : 0 ≤ Z := hZ.symm ▸ mul_nonneg hz hR
  have hZle {w : ℝ} (hw : R ≤ w) : Z ≤ w * z := by
    rw [hZ, mul_comm z]
    exact mul_le_mul_of_nonneg_right hw hz
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl
    rw [← zero_add (0.132 * z)]
    refine short_projection (G := G) (C := 0.108) (Lc := Lc) (κ := 5.8)
      (DH := DH) (DF := DF 69.5 Dm) (p := 0) (q := 0.132)
      hs hZ0 (hZle hR') hz hR hv hv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, G, T₀, Lc, b, a, c, h₀]
  · rintro rfl rfl
    refine short_projection (G := G) (C := 0.10) (Lc := Lc) (κ := 6.3)
      (DH := DH) (DF := DF 69.5 Dm) (p := 0.087) (q := 0.132)
      hs hZ0 (one_mul Z).ge hZ0 hR hv hv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, G, T₀, Lc, b, a, c, h₀]
  · rintro rfl rfl hs' hR''
    refine ⟨?_, ?_, short_projection (G := G) (C := 0.097) (Lc := Lc) (κ := 12)
      (DH := DH) (DF := DF 68 (0.70 * Dm)) (p := 0.024) (q := 0.093)
      hs' hZ0 (hZle hR'') hz hR hv hv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, G, T₀, Lc, b, a, c, h₀]

end HarmonicMap
