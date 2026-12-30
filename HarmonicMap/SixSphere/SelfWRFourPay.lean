module

public import HarmonicMap.SixSphere.SelfWRFourLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing charges for the odd weak average

III.4B.6, `main.tex` lines 14496–14534. Use the squared projection
bounds without division by a norm or a moment.
-/

public section

namespace HarmonicMap

private theorem four_charge {x X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : x ^ 2 ≤ X * Y) : -(X + Y) ≤ 2 * x := by
  by_contra! hn
  have hh : X + Y < -(2 * x) := by linarith only [hn]
  linarith only [sq_nonneg (X - Y), pow_lt_pow_left₀ hh (add_nonneg hx hy) (by decide : 2 ≠ 0), h]

/-- Costs of the three entries with the axial trace projection Z. -/
theorem self_wr_four_axial (b v α Z R E L a u j : ℝ)
    (hr : 0 ≤ R) (he : 0 ≤ E) (hl : 0 ≤ L)
    (ha : a ^ 2 ≤ 0.26 * R * E) (hu : u ^ 2 ≤ 0.65 * L)
    (hj : |j| ≤ 0.06 * (|b| + |v|)) :
    let l := α ^ 2
    (-(0.26 + 0.65 * l + 0.06)) * Z ^ 2 - R * E - L -
      l * (0.10 * b ^ 2 + 0.50 * v ^ 2) ≤
      2 * Z * (α * u - a) + 2 * α * Z * j := by
  intro l
  have h₁ : -(0.26 * Z ^ 2 + R * E) ≤ 2 * (-Z * a) := by
    apply four_charge (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg Z)]
  have h₂ : -(0.65 * l * Z ^ 2 + L) ≤ 2 * (Z * α * u) := by
    unfold l
    apply four_charge (by positivity) hl
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (Z * α))]
  have hj' : j ^ 2 ≤ 0.06 * (0.10 * b ^ 2 + 0.50 * v ^ 2) := by
    have h := pow_le_pow_left₀ (abs_nonneg j) hj 2
    rw [sq_abs] at h
    linarith only [h, (self_wr_four_losses b v).1]
  have h₃ : -(0.06 * Z ^ 2 + l * (0.10 * b ^ 2 + 0.50 * v ^ 2)) ≤ 2 * (α * Z * j) := by
    unfold l
    apply four_charge (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hj' (sq_nonneg (α * Z))]
  linarith only [h₁, h₂, h₃]

/-- The three linear pairings with the orthogonal remainders. -/
theorem self_wr_four_transverse (b v α R E L X k w c : ℝ)
    (hr : 0 ≤ R) (he : 0 ≤ E) (hl : 0 ≤ L) (hx : 0 ≤ X) (hα : α ^ 2 ≤ 0.10)
    (hk : k ^ 2 ≤ (21 * b ^ 2 - 62 * b * v + 57 * v ^ 2) * X)
    (hw : w ^ 2 ≤ R * (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) * E)
    (hc : c ^ 2 ≤ (0.689 * |b| + 2.293 * |v|) ^ 2 * L) :
    let l := α ^ 2
    let K := 21 * b ^ 2 - 62 * b * v + 57 * v ^ 2
    let W := 4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2
    let C := 0.136 * b ^ 2 + 4 * v ^ 2
    (-11) * X - 2.6 * R * E - 0.5 * L - l * (K / 11 + W / 2.6 + C) ≤
      2 * α * k + 2 * α * w + 2 * l * c := by
  intro l K W C
  have hK : 0 ≤ K := by
    unfold K
    linarith only [sq_nonneg (2 * b - 3 * v), sq_nonneg b, sq_nonneg v]
  have hW : 0 ≤ W := by
    unfold W
    linarith only [sq_nonneg (b + 2 * v), sq_nonneg b, sq_nonneg v]
  have h₁ : -(11 * X + l * (K / 11)) ≤ 2 * (α * k) := by
    unfold l
    apply four_charge (by positivity) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hk (sq_nonneg α)).trans_eq ?_
    unfold K
    ring
  have h₂ : -(2.6 * R * E + l * (W / 2.6)) ≤ 2 * (α * w) := by
    unfold l
    apply four_charge (by positivity) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg α)).trans_eq ?_
    unfold W
    ring
  have hc' : l * c ^ 2 ≤ 0.5 * L * C := by
    unfold C l
    linarith only [mul_le_mul_of_nonneg_right hα (sq_nonneg c), hc,
      mul_le_mul_of_nonneg_right (self_wr_four_losses b v).2 hl]
  have h₃ : -(0.5 * L + l * C) ≤ 2 * (l * c) := by
    have hC : 0 ≤ C := by unfold C; positivity
    have h₀ : 0 ≤ l := sq_nonneg _
    apply four_charge (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc' h₀]
  ring_nf at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

end HarmonicMap
