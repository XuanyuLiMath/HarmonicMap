module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.Defs.SelfAKOdd
public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accounting for the first-mode potentials

III.5F.1–2 of `main.tex`. The factor from (5F.1) on the skew
part is used only up to the constant −0.734. The
symmetric part also pays the term in (AW2).
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_recover_scalar {y g h p : ℝ} (hy : 0 ≤ y) (hh : h ≤ 1 + 0.60 * g)
    (a b d r u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let δ := 0.05 + 0.19 * p ^ 2
    a + (C - 1.30 * r) * u - 0.734 * v + b + 0.7104 * y * u +
      (8.88 * δ - 1) * d + 1.30 * r * u ≤
        a + b + (8.88 * (δ + 0.08 * y) + 0.60 * g - h) * (d + u + v) := by
  intro C δ
  have hw := mul_le_mul_of_nonneg_right hh (add_nonneg (add_nonneg hd hu) hv)
  unfold C δ
  linarith only [hw, mul_nonneg hy hd, mul_nonneg hy hv, mul_nonneg (sq_nonneg p) hv, hu, hv]

/-- The first odd matrix cost of (5F.1) including the linear derivative of the trace. -/
theorem self_os_recover_point (O E : 𝕄) (t p : ℝ) {y g h : ℝ}
    (hy : 0 ≤ y) (hh : h ≤ 1 + 0.60 * g) :
    let r := Real.sqrt (1 - t ^ 2)
    let S := selfAKSym O
    let N := selfAKSkew O
    let U := selfAKSym E
    let V := selfAKSkew E
    let H := selfAKTrace O
    let D := selfAKTrace E
    let B := selfWRBc + 1.14 * (1 - t ^ 2)
    let δ := 0.05 + 0.19 * p ^ 2
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let Z := B * ‖U - selfAKShift t • S‖ ^ 2 + B * ‖V - selfAKShift t • N‖ ^ 2
    let J := Z + selfAKOddBound p S N 0 t + (C - 1.30 * r) * ‖S‖ ^ 2 - 0.734 * ‖N‖ ^ 2
    let A := B * D ^ 2 - (r * (39.6812 - 9.8865 * t ^ 2) + 8.76 * p ^ 2 * r) * H ^ 2
    let G := Z + B * D ^ 2 + selfAKOddBound p S N H t
    J + A + 0.7104 * y * ‖S‖ ^ 2 + (8.88 * δ - 1) * H ^ 2 + 1.30 * r * ‖S‖ ^ 2 ≤
      G + (8.88 * (δ + 0.08 * y) + 0.60 * g - h) * (‖O‖ ^ 2 / 6) := by
  intro r S N U V H D B δ C Z J A G
  have he : G = Z + selfAKOddBound p S N 0 t + A := by
    unfold G A selfAKOddBound r
    ring
  rw [he, (self_ak_frame O).2.2.2.2]
  exact os_recover_scalar (p := p) hy hh _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)

end HarmonicMap
