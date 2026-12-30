module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharing the even interaction cost

III.5G.2 of `main.tex`. Allocate the fraction 0.42 r x to the radial
derivative. The weighted Cauchy estimate remains valid at zero weight.
-/

public section

namespace HarmonicMap

private theorem ec_price_mix {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (X T : ℝ) :
    (Real.sqrt (p * a) * X + Real.sqrt (q * b) * T) ^ 2 ≤ a * X ^ 2 + b * T ^ 2 := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq]
  calc
    _ ≤ _ + (Real.sqrt q * Real.sqrt a * X - Real.sqrt p * Real.sqrt b * T) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (Real.sqrt p ^ 2 + Real.sqrt q ^ 2) *
        (Real.sqrt a ^ 2 * X ^ 2 + Real.sqrt b ^ 2 * T ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt ha, Real.sq_sqrt hb, h, one_mul]

/-- The bound (5G.1) and the derivative estimate together give the cost in (5G.2). -/
theorem self_ec_price {r g σ : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 ≤ σ)
    (hg : σ ≤ 0.60 * g) (X T : ℝ) (hx : 0 ≤ X) (ht : 0 ≤ T) :
    let x := 1 - r ^ 2
    (Real.sqrt (400 * 3.1 * g * (1 / r - 0.42 * x)) * X +
      Real.sqrt (0.655 * (4 * x) * (31.7 * σ)) * T) ^ 2 ≤
      400 * r * (g / r ^ 2 * (0.30 * T ^ 2 + 3.1 * X ^ 2)) := by
  intro x
  have h₀ : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr.le hr')
  have h₁ : x ≤ 1 := sub_le_self _ (sq_nonneg r)
  have h₂ : 0 ≤ g := by linarith only [hs, hg]
  let q := 0.42 * r * x
  let a := 400 * 3.1 * (g / r)
  let b := 400 * 0.30 * (g / r)
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : 0 ≤ 1 - q := by
    unfold q
    linarith only [mul_le_of_le_one_left h₀ hr', h₁]
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : 400 * 3.1 * g * (1 / r - 0.42 * x) = (1 - q) * a := by
    unfold q a
    field_simp
  have hd : 0.655 * (4 * x) * (31.7 * σ) ≤ q * b := by
    have h : q * b = 50.4 * x * g := by
      unfold q b
      field_simp
      ring
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hg h₀, mul_nonneg h₀ hs]
  rw [he]
  refine (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) ht) _) 2).trans ?_
  refine (ec_price_mix hp hq (sub_add_cancel _ _) ha hb X T).trans_eq ?_
  unfold a b
  field_simp
  ring

end HarmonicMap
