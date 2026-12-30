module

public import HarmonicMap.SixSphere.SelfWHTenDiagonal
public import HarmonicMap.SixSphere.SelfWHTenWeak
public import HarmonicMap.SixSphere.SelfWHTenAxial
public import HarmonicMap.SixSphere.SelfWHTenMixed
public import HarmonicMap.Defs.SelfWHTen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three comparisons in (WH10)

III.4F.3 of `main.tex`. Apply the scalar estimates after expanding
the four completed squares, before returning to the angular functions.
-/

public section

namespace HarmonicMap

/-- The signed coefficient z represents the product of height and axial coefficient. -/
theorem self_wh_ten_coefficients (b Y x l z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hz : z ^ 2 = l * x) :
    let s := 1 - x
    let u := s / (6 * (10 * s + 2))
    let v := s / (6 * (6 * s + 1))
    let w := 5 * s / 72
    let t := s / 18
    let A := selfAWU 0 x
    let B := selfAWU 6 x
    let P := selfAWC 0 b Y x
    let Q := selfAWC 6 b Y x
    let C := selfWRFourC b Y x
    let D := selfWRSixD b Y x
    let R := selfWRSixR b Y
    let a := D + (v * P ^ 2 + t * Q ^ 2) + z ^ 2 * (u * A ^ 2 + w * B ^ 2)
    let c := D + (u * P ^ 2 + w * Q ^ 2) + z ^ 2 * (v * A ^ 2 + t * B ^ 2)
    let L := C + (u + v) * A * P + (w + t) * B * Q
    a ≤ selfWHTenD false x R l ∧ c ≤ selfWHTenD true x R l ∧
      |z * L| ≤ selfWHTenK x R l := by
  intro s u v w t A B P Q C D R a c L
  have hd := self_wh_ten_diagonal b Y x hx hx'
  obtain ⟨h₁, h₂⟩ := self_wh_ten_weak b Y x hx hx'
  obtain ⟨h₃, h₄⟩ := self_wh_ten_axial x hx hx'
  refine ⟨?_, ?_, ?_⟩
  · unfold a
    dsimp only [selfWHTenD]
    rw [← hz]
    exact add_le_add (add_le_add hd h₁) (mul_le_mul_of_nonneg_left h₃ (sq_nonneg z))
  · unfold c
    dsimp only [selfWHTenD]
    rw [← hz]
    exact add_le_add (add_le_add hd h₂) (mul_le_mul_of_nonneg_left h₄ (sq_nonneg z))
  have hr : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hp : 0 ≤ 46 - 16 * x := by linarith only [hx']
  have h : L ^ 2 ≤ (46 - 16 * x) ^ 2 * R := self_wh_ten_mixed b Y x hx hx'
  unfold selfWHTenK
  rw [← hz]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hp (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg z) hr),
    mul_left_comm _ (z ^ 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg z)

end HarmonicMap
