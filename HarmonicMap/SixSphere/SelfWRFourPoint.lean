module

public import HarmonicMap.SixSphere.SelfWRFourBlock
public import HarmonicMap.SixSphere.SelfWRFourTerms
public import HarmonicMap.SixSphere.SelfWRFourSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of the odd weak integrand

III.4B.4–6 of `main.tex`. Complete the simultaneous square
on the part orthogonal to height. This leaves exactly the six
linear pairings and the low potential in (4B.3).
-/

public section

namespace HarmonicMap

/-- Pointwise reduction of (WR4) before the low projections. -/
theorem self_wr_four_point (b v p α z f O Hₑ H Δ Z : ℝ)
    (hz : z ^ 2 ≤ 1) (hl : α ^ 2 ≤ 0.10) (hh : |H| ≤ Hₑ)
    (hΔ : H = f * O + Hₑ * H + Δ) :
    let Y := 10 * v
    let R := selfWRSixR b Y
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let l := α ^ 2
    let t := R / (1 - 1.63 * l)
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let F := selfWRSixF b Y x
    let A := selfWRSixA b Y x
    let D := selfWRSixD b Y x
    let U := selfWRU x
    let B := selfWRFourB b Y x
    let C := selfWRFourC b Y x
    let M := selfWRFourM b Y x
    let G := selfWRFourG b Y x
    let m := selfWRFourMoment b Y
    let X := H - Z * z
    let e := O - α * z
    let η := f - F
    R ≤ 1 - 1.63 * l →
    2 * α * (z * m * Δ) - Q * Hₑ ^ 2 + (7.90 * p ^ 2 - 1.6 * x) * H ^ 2 +
      (l * (x * (2 * C * F - D)) + 2 * l * (x * C * η) + 2 * α * (z * G * e) +
        2 * α * (z * (r * M - m) * X + Z * (x * (r * M - m))) +
        2 * Z * (α * (x * r * U * η) - z * r * A * e)) -
      (13.5 * X ^ 2 + 10 * t * e ^ 2 + 8 * η ^ 2) ≤
      -D * O ^ 2 + 2 * α * z * B * f * O + 2 * r * H * (α * z * U * f - A * O) := by
  intro Y R x r l t Q F A D U B C M G m X e η hr
  have hf : F + η = f := by unfold η; ring
  have ho : α * z + e = O := by unfold e; ring
  have hm : (7.90 * p ^ 2 - 1.6 * x) * H ^ 2 ≤ Q * Hₑ ^ 2 + 2 * α * z * m * Hₑ * H :=
    self_wr_four_square b (Y / 10 - 0.2 * b) p α z Hₑ H hr hh
  have hb : 0 ≤ 13.5 * X ^ 2 + (10 * t - D) * e ^ 2 + 8 * η ^ 2 +
      2 * X * (α * r * z * U * η - r * A * e) + 2 * α * z * C * e * η :=
    self_wr_four_block b Y α z X e η hz hl
  have h : -D * O ^ 2 + 2 * α * z * B * f * O + 2 * r * H * (α * z * U * f - A * O) =
      2 * α * z * m * Δ + 2 * α * z * m * Hₑ * H +
      l * x * (2 * C * F - D) + 2 * l * x * C * η + 2 * α * z * G * e +
      2 * α * z * (r * M - m) * H + 2 * H * (α * r * z * U * η - r * A * e) +
      (2 * α * z * C * e * η - D * e ^ 2) := by
    have h₁ := self_wr_four_terms D A B F m α z U r H Hₑ η e Δ
    dsimp only at h₁
    rw [hf, ho] at h₁
    exact h₁ hΔ
  rw [h]
  unfold X at hb ⊢
  unfold x at hm ⊢
  linarith only [hm, hb]

end HarmonicMap
