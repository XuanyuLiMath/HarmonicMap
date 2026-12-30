module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completing squares for the even radial gaps

III.2D.1, `main.tex` lines 11526–11566. For the weight in the height
coordinate, divide a primitive of the weighted function by the product
of the weight, the height and the squared radius. The resulting boundary
term gives two nonnegative squares for both even gaps.
-/

public section

namespace HarmonicMap

private theorem gap_ratio_scalar {t s w : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (G f H : ℝ) :
    (w * f * (w * t * s) - G * (w * (H - 2 * t ^ 2))) / (w * t * s) ^ 2 =
      (f - (H - 2 * t ^ 2) * (G / (w * t * s))) / (t * s) := by
  field_simp

private theorem gap_ratio (m n : ℕ) {f G : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hs : 0 < 1 - t ^ 2) (hg : HasDerivAt G (t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) t) :
    let s := fun z : ℝ => 1 - z ^ 2
    let w := fun z => z ^ (2 * m) * s z ^ n
    let H := fun z => (2 * (m : ℝ) + 1) * s z - 2 * (n : ℝ) * z ^ 2
    let u := fun z => G z / (z ^ (2 * m + 1) * s z ^ (n + 1))
    HasDerivAt u ((f t - (H t - 2 * t ^ 2) * u t) / (t * s t)) t ∧
      G t = w t * t * s t * u t := by
  intro s w H u
  let d := fun z => z ^ (2 * m + 1) * s z ^ (n + 1)
  have hs' : s t ≠ 0 := hs.ne'
  have hw : w t ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hs')
  have hd : d t = w t * t * s t := by
    unfold d w
    rw [pow_succ, pow_succ (s t)]
    ring
  have hd₀ : d t ≠ 0 := hd.symm ▸ mul_ne_zero (mul_ne_zero hw ht) hs'
  have hd' : HasDerivAt d (w t * (H t - 2 * t ^ 2)) t := by
    refine ((hasDerivAt_pow (2 * m + 1) t).fun_mul
      (((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1))).congr_deriv ?_
    simp only [w, H, s, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Pi.pow_apply, pow_succ t (2 * m), pow_succ (1 - t ^ 2) n]
    norm_num
    ring
  change HasDerivAt (fun z => G z / d z) ((f t - (H t - 2 * t ^ 2) * (G t / d t)) /
    (t * s t)) t ∧ G t = w t * t * s t * (G t / d t)
  constructor
  · refine (hg.fun_div hd' hd₀).congr_deriv ?_
    rw [hd]
    exact gap_ratio_scalar ht hs' hw (G t) (f t) (H t)
  · rw [← hd, mul_div_cancel₀ _ hd₀]

private theorem gap_complete {t s L H h : ℝ} (ht : t ≠ 0) (hs : s ≠ 0)
    (hh : t * s * h + 2 * t ^ 2 * H = -(L * t ^ 2)) (w f D u : ℝ) :
    L * (w * f) * (H * u - 2 * f) +
        L * (w * t * s * u) * (h * u + H * ((f - (H - 2 * t ^ 2) * u) / (t * s)) -
          2 * (D / s)) =
      w * D ^ 2 - L * w * f ^ 2 - (w * (D + L * t * u) ^ 2 + L * w * (f - H * u) ^ 2) := by
  calc
    _ = L * w * (-2 * f ^ 2 + 2 * f * H * u - H ^ 2 * u ^ 2 - 2 * t * u * D +
        (t * s * h + 2 * t ^ 2 * H) * u ^ 2) := by
      field_simp
      ring
    _ = _ := by rw [hh]; ring

/-- The derivative of the radial boundary term is the gap integrand minus two squares. -/
theorem self_gap_derivative (m n : ℕ) {f G : ℝ → ℝ} {t D : ℝ} (ht : t ≠ 0)
    (hs : 0 < 1 - t ^ 2) (hf : HasDerivAt f (D / (1 - t ^ 2)) t)
    (hg : HasDerivAt G (t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) t) :
    let s := fun z : ℝ => 1 - z ^ 2
    let w := fun z => z ^ (2 * m) * s z ^ n
    let L := 4 * (n : ℝ)
    let H := fun z => (2 * (m : ℝ) + 1) * s z - 2 * (n : ℝ) * z ^ 2
    let u := fun z => G z / (z ^ (2 * m + 1) * s z ^ (n + 1))
    HasDerivAt (fun z => L * G z * (H z * u z - 2 * f z))
      (w t * D ^ 2 - L * w t * (f t) ^ 2 -
        (w t * (D + L * t * u t) ^ 2 + L * w t * (f t - H t * u t) ^ 2)) t := by
  intro s w L H u
  let h := -2 * t * (2 * (m : ℝ) + 1 + 2 * (n : ℝ))
  have hH : HasDerivAt H h t := by
    refine ((((hasDerivAt_pow 2 t).const_sub 1).const_mul (2 * (m : ℝ) + 1)).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (2 * (n : ℝ)))).congr_deriv ?_
    unfold h
    norm_num
    ring
  have hh : t * s t * h + 2 * t ^ 2 * H t = -(L * t ^ 2) := by
    unfold H h s L
    ring
  obtain ⟨hu, hG⟩ := gap_ratio m n ht hs hg
  change HasDerivAt u ((f t - (H t - 2 * t ^ 2) * u t) / (t * s t)) t at hu
  refine ((hg.const_mul L).fun_mul ((hH.fun_mul hu).fun_sub (hf.const_mul 2))).congr_deriv ?_
  rw [hG]
  exact gap_complete ht hs.ne' hh (w t) (f t) D (u t)

end HarmonicMap
