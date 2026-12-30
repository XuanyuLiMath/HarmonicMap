module

public import HarmonicMap.SixSphere.SelfOSMatrix
public import HarmonicMap.SixSphere.SelfOSExtraMatrix
public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combining the two odd matrix estimates

III.5F.1–2 of `main.tex`. Use the unrounded derivative weight
of (AK1). The amount for the mixed symmetric term in (5F.3)
is still available on the left.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The cost from (5E.2) together with the two remainders used for (FI25). -/
theorem self_os_collect (O E : 𝕄) (p : ℝ) {t g : ℝ}
    (ht : t ≠ 0) (hs : 0 < 1 - t ^ 2) (hg : 0 ≤ g) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let S := selfAKSym O
    let N := selfAKSkew O
    let U := selfAKSym E
    let V := selfAKSkew E
    let B := selfWRBc + 1.14 * s
    let A := 5 / 36 * (‖selfOCFiveSB t r O E‖ ^ 2 / 20 + ‖selfOCFiveSV t r O E‖ ^ 2 / 280)
    let D := 1 / 12 * (‖selfOCFiveNB t r O E‖ ^ 2 / 20 + ‖selfOCFiveNV t r O E‖ ^ 2 / 280)
    let W := selfOSCorrection t r (selfOSU r) (selfOSU' r) S U +
      selfOSCorrection t r (selfONZ r) (selfONZ' r) N V + g * selfOSMove t S U
    let R := (0.83 + 1.375 * t ^ 2 / s) * (‖S‖ ^ 2 + ‖N‖ ^ 2) +
      0.60 / s * (‖U - (s / t) • S‖ ^ 2 + ‖V - (s / t) • N‖ ^ 2)
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let G := B * ‖U - selfAKShift t • S‖ ^ 2 + B * ‖V - selfAKShift t • N‖ ^ 2 +
      selfAKOddBound p S N 0 t + (C - 1.30 * r) * ‖S‖ ^ 2 - 0.734 * ‖N‖ ^ 2
    let T := 3 * ‖U - (1 / t) • S‖ ^ 2 +
      (selfOSPotential r + (5.64 - 6.70 * p) * r + C) * ‖S‖ ^ 2 + 1.55 * ‖N‖ ^ 2
    (0.014 + 0.009 * g) * A + 0.030 * D + T ≤ G + g * R + W := by
  intro s r S N U V B A D W R C G T
  have hr : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs.le
  have hr' : r ≤ 1 := by nlinarith only [hr, sq_nonneg t]
  have h₁ := self_on_matrix O E ht hr hr'
  have h₂ := self_os_matrix O E ht hr hr'
  have h₃ := self_os_extra_matrix O E ht hs
  have hR : 0.009 * A ≤ R + selfOSMove t S U := by
    have hs' : 0 < s := hs
    have h₄ : 0 ≤ (0.83 + 1.375 * t ^ 2 / s) * ‖N‖ ^ 2 +
        0.60 / s * ‖V - (s / t) • N‖ ^ 2 := by positivity
    unfold A R S N U V r s
    unfold N V s at h₄
    simp only [div_eq_mul_inv] at h₃ h₄ ⊢
    linarith only [h₃, h₄]
  have hb : selfOSB r ≤ B := by
    unfold selfOSB B s
    rw [hr]
    norm_num [selfWRBc]
  have hU := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖U - selfAKShift t • S‖)
  have hV := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖V - selfAKShift t • N‖)
  have hφ : selfAKOddBound p S N 0 t =
      ((6.94 - 6.70 * p + 0.60 * (1 - r ^ 2)) * r + selfOSPhi r) * ‖S‖ ^ 2 +
      (13 * r + selfOSPhi r) * ‖N‖ ^ 2 := by
    rw [hr]
    unfold selfAKOddBound selfOSPhi r s
    ring
  have hG := mul_le_mul_of_nonneg_left hR hg
  unfold G T W
  rw [hφ]
  unfold A at hG ⊢
  unfold D
  unfold U S r s at hU
  unfold V N r s at hV
  unfold S U r s at hG
  unfold S N U V r s
  linarith only [h₁, h₂, hG, hU, hV]

end HarmonicMap
