module

public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning the two odd-sector estimates to the height law

III.2D.1, `main.tex` lines 11588–11620. Apply the change of density
before integrating the two terms separately. This also covers the
first projection, which can grow like the reciprocal radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


private theorem affine (a : 𝔼) (ha : ‖a‖ = 1) (b c : ℝ) {f F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1))
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ 2 * f t = F t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (b + c * (1 - t ^ 2)) * f t ∂ν) =
      15 / 16 * (b * (∫ t in (-1 : ℝ)..1, F t) +
        c * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * F t)) := by
  intro ν
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have hi : IntervalIntegrable (fun t => b * F t) volume (-1) 1 :=
    (continuousOn_const.mul hF).intervalIntegrable_of_Icc le
  have hj : IntervalIntegrable (fun t => c * ((1 - t ^ 2) * F t)) volume (-1) 1 :=
    (continuousOn_const.mul (cs.mul hF)).intervalIntegrable_of_Icc le
  unfold ν
  rw [self_signed_law a ha, self_signed_density, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_const_mul c, ← intervalIntegral.integral_add hi hj]
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le le]
  intro t ht
  dsimp only
  rw [← h t ht]
  ring

/-- A pair of interval inequalities implies the affine-weight comparison.
Both squared norms on the open interval may have singular limits. -/
theorem self_gap_lift (a : 𝔼) (ha : ‖a‖ = 1) (b c d e : ℝ) {f g F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hG : ContinuousOn G (Icc (-1) 1))
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ 2 * f t = F t)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ 2 * g t = G t)
    (h₀ : b * (∫ t in (-1 : ℝ)..1, F t) ≤ d * (∫ t in (-1 : ℝ)..1, G t))
    (h₁ : c * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * F t) ≤
      e * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * G t)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (b + c * (1 - t ^ 2)) * f t ∂ν) ≤
      ∫ t, (d + e * (1 - t ^ 2)) * g t ∂ν := by
  intro ν
  unfold ν
  rw [affine a ha b c hF hf, affine a ha d e hG hg]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)

/-- Convert estimates on the centered quotient and its weighted derivative
to the original height law. The two lower bounds can be rounded down. -/
theorem self_gap_affine (a : 𝔼) (ha : ‖a‖ = 1) (n : ℕ) {f g F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1))
    (hG : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ n * G t ^ 2) (Icc (-1) 1))
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) ^ 2 * f t ^ 2 = t ^ 2 * (1 - t ^ 2) ^ n * F t ^ 2)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) ^ 2 * g t ^ 2 = t ^ 2 * (1 - t ^ 2) ^ n * G t ^ 2)
    {b c d e u v : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hb : b ≤ d * u) (hc : c ≤ e * v)
    (h₀ : u * (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * F t ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * G t ^ 2)
    (h₁ : v * (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (n + 1) * F t ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (n + 1) * G t ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (b + c * (1 - t ^ 2)) * f t ^ 2 ∂ν) ≤
      ∫ t, (d + e * (1 - t ^ 2)) * g t ^ 2 ∂ν := by
  intro ν
  have hs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have hP : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ n * F t ^ 2) (Icc (-1) 1) :=
    ((continuousOn_id.pow 2).mul (hs.pow n)).mul (hF.pow 2)
  have hp (m : ℕ) : 0 ≤ ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ m * F t ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have shift (H : ℝ → ℝ) :
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * (t ^ 2 * (1 - t ^ 2) ^ n * H t ^ 2)) =
        ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (n + 1) * H t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [pow_succ (1 - t ^ 2) n]
    ring
  refine self_gap_lift a ha b c d e hP hG hf hg ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hb (hp n)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ hd
  · rw [shift F, shift G]
    refine (mul_le_mul_of_nonneg_right hc (hp (n + 1))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ he

end HarmonicMap
