module

public import HarmonicMap.SixSphere.SelfECSpend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The cost of the cubic correction for the degree-two estimate

III.5G.2 of `main.tex`. Optimize the price of the multiplier in (EC2).
When g = 0 use the estimate for arbitrarily large positive parameters.
-/

public section

namespace HarmonicMap

private theorem price {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    0.684 * r / (0.60 + 0.80 * r ^ 2 / g) ≤ 0.494 * Real.sqrt g := by
  have hs := Real.sqrt_pos.mpr hg
  have he : 0.684 * r * Real.sqrt g ≤ 0.494 * (0.60 * g + 0.80 * r ^ 2) := by
    linarith only [Real.sq_sqrt hg.le, sq_nonneg (Real.sqrt g - 1.154 * r),
      sq_nonneg r, mul_pos hr hs]
  apply (div_le_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right _ hs
  refine he.trans_eq ?_
  rw [mul_right_comm (0.494 * Real.sqrt g), mul_assoc (0.494 : ℝ) (Real.sqrt g),
    ← sq, Real.sq_sqrt hg.le]
  field_simp

/-- The two losses in (EC3), including g = 0. -/
theorem self_ec_parameter {g r P A D I : ℝ} (p : ℝ) (hg : 0 ≤ g) (hr : 0 < r)
    (hp : 0 ≤ P) (ha : 0 ≤ A)
    (h : ∀ η : ℝ, 0 < η →
      -I - (0.684 * p ^ 2 * r / η * P + (1 + η) * (g / r ^ 2 * A)) ≤ D) :
    -I - (0.494 * p ^ 2 * Real.sqrt g * P + (1.60 * g / r ^ 2 + 0.80) * A) ≤ D := by
  rcases hg.eq_or_lt with h₀ | hg
  · subst g
    simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_div, zero_add, add_zero] at h ⊢
    by_contra! he
    let C := 0.684 * p ^ 2 * r * P
    have hc : 0 ≤ C := by unfold C; positivity
    have hd : 0 < -I - D := by linarith only [ha, he]
    let η := 1 + C / (-I - D)
    have hη : 0 < η := by unfold η; positivity
    have hu : C / η < -I - D := by
      rw [div_lt_iff₀ hη, show (-I - D) * η = -I - D + C by
        unfold η
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd.ne']]
      linarith only [hd]
    rw [show C / η = 0.684 * p ^ 2 * r / η * P by unfold C; ring] at hu
    linarith only [hu, h η hη]
  let η := 0.60 + 0.80 * r ^ 2 / g
  have he : 0 < η := by unfold η; positivity
  refine le_trans (sub_le_sub_left (add_le_add ?_ (le_of_eq ?_)) _) (h η he)
  · apply mul_le_mul_of_nonneg_right _ hp
    calc
      _ = 0.684 * r / η * p ^ 2 := by ring
      _ ≤ 0.494 * Real.sqrt g * p ^ 2 :=
        mul_le_mul_of_nonneg_right (price hg hr) (sq_nonneg _)
      _ = _ := by ring
  · unfold η
    field_simp
    ring

end HarmonicMap
