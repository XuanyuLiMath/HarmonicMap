module

public import HarmonicMap.SixSphere.SelfOSEntry
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two matrix inequalities for the first mode

III.5F.1–2 of `main.tex`. The first two weights in
(5E.2) contribute 1/144 and 1/240 in these coordinates.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Sum the shifted skew comparison on the first angular mode. -/
theorem self_on_matrix (O E : 𝕄) {t : ℝ} (ht : t ≠ 0)
    (hr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2) (hr' : Real.sqrt (1 - t ^ 2) ≤ 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let f := selfAKSkew O
    let F := selfAKSkew E
    let b := selfOCFiveNB t r O E
    let v := selfOCFiveNV t r O E
    1.55 * ‖f‖ ^ 2 ≤
      selfOSB r * ‖F - selfAKShift t • f‖ ^ 2 +
      (13 * r + selfOSPhi r - 0.734) * ‖f‖ ^ 2 -
      0.030 / 240 * (‖b‖ ^ 2 + ‖v‖ ^ 2 / 14) +
      selfOSCorrection t r (selfONZ r) (selfONZ' r) f F := by
  intro r f F b v
  simp only [selfOSCorrection, self_ak_frobenius, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    self_on_entry O E i j ht hr hr'

/-- Sum the shifted symmetric comparison on the first angular mode. -/
theorem self_os_matrix (O E : 𝕄) {t : ℝ} (ht : t ≠ 0)
    (hr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2) (hr' : Real.sqrt (1 - t ^ 2) ≤ 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let f := selfAKSym O
    let F := selfAKSym E
    let b := selfOCFiveSB t r O E
    let v := selfOCFiveSV t r O E
    3 * ‖F - (1 / t) • f‖ ^ 2 + selfOSPotential r * ‖f‖ ^ 2 ≤
      selfOSB r * ‖F - selfAKShift t • f‖ ^ 2 +
      (selfOSPhi r + 0.60 * r * (1 - r ^ 2)) * ‖f‖ ^ 2 -
      0.014 / 144 * (‖b‖ ^ 2 + ‖v‖ ^ 2 / 14) +
      selfOSCorrection t r (selfOSU r) (selfOSU' r) f F := by
  intro r f F b v
  simp only [selfOSCorrection, self_ak_frobenius, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    self_os_entry O E i j ht hr hr'

end HarmonicMap
