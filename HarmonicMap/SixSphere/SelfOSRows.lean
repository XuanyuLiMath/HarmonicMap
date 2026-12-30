module

public import HarmonicMap.Defs.SelfOCFiveRows
public import HarmonicMap.Defs.SelfOS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted angular-one rows

III.5F.1–2 of `main.tex`, (5F.2). In each row of (OC5) the derivative
occurs multiplied by height. The shift is therefore valid at the equator.
-/

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two symmetric numerators after the unit shift. -/
theorem self_os_rows (O E : 𝕄) (i j : Fin 6) {t r : ℝ} (ht : r ^ 2 = 1 - t ^ 2)
    {K : ℝ} (hk : t * K = t * selfAKSym E i j - (1 - t ^ 2) * selfAKSym O i j) :
    let f := selfAKSym O i j
    let Y := K - t * f
    selfOCFiveSB t r O E i j = selfOSCB r * f + 2 * (19 - 6 * r ^ 2) * t * Y ∧
      selfOCFiveSV t r O E i j = selfOSCV r * f + 32 * t * Y := by
  intro f Y
  have hx : t ^ 2 = 1 - r ^ 2 := by linarith only [ht]
  have hy : t * Y = t * K - (1 - r ^ 2) * f := by
    unfold Y
    rw [mul_sub, ← mul_assoc, ← sq, hx]
  simp only [selfOCFiveSB, selfOCFiveSV, selfOCFiveS, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, ← hk]
  constructor
  · rw [mul_assoc _ t Y, hy, selfOCFiveGB, hx]
    unfold selfWJCoeffB selfWJD selfOCFiveMB selfOSCB f
    ring
  · rw [mul_assoc _ t Y, hy, selfOCFiveGV, hx]
    unfold selfWJCoeffV selfWJD selfOCFiveMV selfOSCV f
    ring

/-- The two skew numerators after the variable shift. -/
theorem self_on_rows (O E : 𝕄) (i j : Fin 6) {t r : ℝ} (ht : r ^ 2 = 1 - t ^ 2)
    {K : ℝ} (hk : t * K = t * selfAKSkew E i j - (1 - t ^ 2) * selfAKSkew O i j) :
    let f := selfAKSkew O i j
    let Y := K - selfONEta r * t * f
    selfOCFiveNB t r O E i j = selfONB r * f + 2 * (19 - 6 * r ^ 2) * t * Y ∧
      selfOCFiveNV t r O E i j = selfONV r * f + 32 * t * Y := by
  intro f Y
  have hx : t ^ 2 = 1 - r ^ 2 := by linarith only [ht]
  have hy : t * Y = t * K - selfONEta r * (1 - r ^ 2) * f := by
    unfold Y
    rw [← hx]
    ring
  simp only [selfOCFiveNB, selfOCFiveNV, selfOCFiveN, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, ← hk]
  constructor
  · rw [mul_assoc _ t Y, hy, selfOCFiveGB, hx]
    unfold selfWJCoeffB selfWJD selfOCFiveMB selfONB selfONEta f
    ring
  · rw [mul_assoc _ t Y, hy, selfOCFiveGV, hx]
    unfold selfWJCoeffV selfWJD selfOCFiveMV selfONV selfONEta f
    ring

end HarmonicMap
