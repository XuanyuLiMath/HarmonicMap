module

public import HarmonicMap.SixSphere.SelfAxisProducts
import HarmonicMap.SixSphere.EvenSums

/-!
# The two projected products in the full stress trials

III.1.16, `main.tex` lines 8244–8262. Use (AX1) at δ = .40 in one
unit direction. The same slice weight occurs in both projections,
so the net quadratic coefficient can be bounded at ω = 6/7.
-/

open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The scalar cost of one axis before multiplying by the row weight. -/
theorem self_stress_axis_scalar {E q U ω I₁ I₃ : ℝ}
    (hE : 0 ≤ E) (hq : 0 ≤ q) (hU : 0 ≤ U) (hω : 0 ≤ ω) (hω' : ω ≤ 6 / 7)
    (h₁ : I₁ ≤ (√(E / 7) + √(2 / 9 * ω * q)) ^ 2)
    (h₃ : (1 - 0.40) * ((9 + 14 * ω) / 99) * q - (1 / 0.40 - 1) * (32 / 143) * U ≤ I₃) :
    20 * I₁ - 25 * I₃ ≤ 20 / 7 * E + 6.60 * √(E * q) + 0.63 * q + 8.4 * U := by
  have hm : √(E / 7) * √(2 / 9 * ω * q) ≤ 0.165 * √(E * q) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hE hq)]
    have hc : 2 / 9 * ω / 7 ≤ 0.165 ^ 2 := by linarith only [hω']
    linear_combination E * q * hc
  have hp : 20 * (2 / 9) * ω - 15 * ((9 + 14 * ω) / 99) ≤ 0.63 := by
    linarith only [hω']
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h₁
  linarith only [h₁, h₃, hm, mul_le_mul_of_nonneg_right hp hq, hU]

/-- The last column of the diagonal cost table in III.1.16 for any unit axis. -/
theorem self_stress_axis {u : 𝔼 → 𝔼} {x : Fin 7 → ℝ} (hu : IsSmoothLink 6 6 u)
    (ht : 6 < linkEnergy u) {b : 𝔼} (hb : ‖b‖ = 1) {β M A B C F : ℝ}
    (hc : (β = 0.425 ∧ M = 0.0076 ∧ A = 0.051 ∧ B = 0.117 ∧ C = 0.012 ∧ F = 0.15) ∨
          (β = 0.48 ∧ M = 0.0037 ∧ A = 0.028 ∧ B = 0.065 ∧ C = 0.007 ∧ F = 0.082)) :
    let D := sixHarmonics u x
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    β * (49 / 9) * M * (20 * degreeMass g 1 - 25 * degreeMass g 3) ≤
      D.t * (A * D.eStar + B * √(D.eStar * D.q 2) + C * D.q 2 + F * D.U) := by
  intro D g
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hE : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq (j : ℕ) (hj : j ≠ 1) : 0 ≤ D.q j := by
    rw [sixHarmonics_q hj]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4) (by omega)
  have h₂ := hq 2 (by decide)
  obtain ⟨ω, hw, hw', -, h₁, h₃⟩ := self_axis_products (x := x) hu ht hb
  have h := self_stress_axis_scalar hE h₂ hU hw hw' h₁ (h₃ 0.40 (by norm_num) (by norm_num))
  rw [mul_comm D.t, ← div_le_iff₀ ht0, mul_div_assoc, sub_div, mul_div_assoc, mul_div_assoc]
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    linarith only [h, hE, h₂, hU, Real.sqrt_nonneg (D.eStar * D.q 2)]

end HarmonicMap
