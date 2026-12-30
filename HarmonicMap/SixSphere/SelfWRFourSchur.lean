module

public import HarmonicMap.SixSphere.SelfWRFourBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Schur complement for the two radial parities

III.4B.5, `main.tex` lines 14388–14440. Use the cleared
comparison with a nonnegative multiplier, allowing R to vanish.
-/

public section

namespace HarmonicMap

private theorem four_compare {ρ d N H R D H' : ℝ} (hr : 0 < ρ)
    (hR : 0 ≤ R) (hh : 0 < H) (hh' : H ≤ H') (hn : 0 ≤ N)
    (he : 0 ≤ (10 - ρ * d) * H - ρ * N) (hd : D ≤ d * R) :
    N * R ≤ (10 * (R / ρ) - D) * H' := by
  have he' : ρ * (N * R) ≤ ρ * ((10 * (R / ρ) - D) * H) := by
    have h₀ : R / ρ * ρ = R := div_mul_cancel₀ _ hr.ne'
    linarith only [mul_nonneg he hR, mul_le_mul_of_nonneg_right hd (mul_pos hr hh).le,
      congrArg (fun z => z * H) h₀]
  have h := (mul_le_mul_iff_right₀ hr).mp he'
  have hpos : 0 ≤ 10 * (R / ρ) - D := nonneg_of_mul_nonneg_left ((mul_nonneg hn hR).trans h) hh
  exact h.trans (mul_le_mul_of_nonneg_left hh' hpos)

private theorem four_product {A C R P T : ℝ} (ha : A ^ 2 ≤ T * R)
    (hc : C ^ 2 ≤ P * R) :
    2 * A * C ≤ (0.7 * P + 1.429 * T) * R := by
  linarith only [ha, hc, sq_nonneg (A - 0.7 * C), sq_nonneg A]

/-- Determinant and Schur comparison with the exact parameters of (W4b). -/
theorem self_wr_four_schur (x l U R A C D : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hu : 0 ≤ U) (hu' : U ≤ 29.062) (hr : 0 ≤ R) :
    let s := 1 - x
    let ρ := 1 - 1.63 * l
    let d := 2.7 - 1.6 * x + 3.1 * x ^ 2
    let P := 88 + 62 * x + 286 * x ^ 2
    let T := 65 + 23 * x + 87 * x ^ 2
    C ^ 2 ≤ P * R → A ^ 2 ≤ T * R → D ≤ d * R →
    0 < 108 - l * s * x * U ^ 2 ∧
      8 * s * A ^ 2 + 13.5 * l * x * C ^ 2 + 2 * l * s * x * U * A * C ≤
        (10 * (R / ρ) - D) * (108 - l * s * x * U ^ 2) := by
  intro s ρ d P T hc ha hd
  have hρ : 0 < ρ := by unfold ρ; linarith only [hl']
  have hs : 0 ≤ s := sub_nonneg.mpr hx'
  have hp : 0 ≤ P := by unfold P; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hsx : s * x ≤ 1 / 4 := by unfold s; linarith only [sq_nonneg (x - 1 / 2)]
  have hh : 0 < 108 - 845 * l * s * x := by
    linarith only [hl', mul_le_mul_of_nonneg_left hsx hl]
  have hu₂ : U ^ 2 ≤ 845 := by
    linarith only [pow_le_pow_left₀ hu hu' 2]
  have hh' : 108 - 845 * l * s * x ≤ 108 - l * s * x * U ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ l * s * x by positivity)]
  let N := 8 * s * T + 13.5 * l * x * P + 29.062 * l * s * x * (0.7 * P + 1.429 * T)
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨hh.trans_le hh', le_trans ?_ (four_compare hρ hr hh hh' hn
    (self_wr_four_bernstein x l hx hx' hl hl') hd)⟩
  have h₁ := mul_le_mul_of_nonneg_left (four_product ha hc) (show 0 ≤ l * s * x * U by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ l * s * x * (0.7 * P + 1.429 * T) * R by positivity)
  unfold N
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left ha hs,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hl hx)]

end HarmonicMap
