module

public import HarmonicMap.SixSphere.SelfOSPoint
public import HarmonicMap.SixSphere.SelfOSRows
public import HarmonicMap.Defs.SelfOSDiv
public import HarmonicMap.Defs.SelfAKOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The signed odd estimates in the original rows

III.5F.1–2 of `main.tex`. Multiplication by height identifies
the shifted derivative with the expressions in (OC5).
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The skew estimate for one entry in the original matrix coordinates. -/
theorem self_on_entry (O E : 𝕄) (i j : Fin 6) {t : ℝ} (ht : t ≠ 0)
    (hr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2) (hr' : Real.sqrt (1 - t ^ 2) ≤ 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let f := selfAKSkew O i j
    let F := selfAKSkew E i j
    let b := selfOCFiveNB t r O E i j
    let v := selfOCFiveNV t r O E i j
    1.55 * f ^ 2 ≤
      selfOSB r * (F - selfAKShift t * f) ^ 2 +
      (13 * r + selfOSPhi r - 0.734) * f ^ 2 - 0.030 / 240 * (b ^ 2 + v ^ 2 / 14) +
      selfOSDiv t r (selfONZ r) (selfONZ' r) f F := by
  intro r f F b v
  let K := F - (1 - t ^ 2) / t * f
  have hk : t * K = t * F - (1 - t ^ 2) * f := by
    unfold K
    field_simp
  obtain ⟨hb, hv⟩ := self_on_rows O E i j hr hk
  have he : F - selfAKShift t * f = K - selfOSNu r * t * f := by
    unfold K r selfAKShift selfOSNu
    ring
  unfold b v
  rw [hb, hv, he]
  exact self_on_point (Real.sqrt_nonneg _) hr' hr f K

/-- The symmetric estimate for one entry in the original matrix coordinates. -/
theorem self_os_entry (O E : 𝕄) (i j : Fin 6) {t : ℝ} (ht : t ≠ 0)
    (hr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2) (hr' : Real.sqrt (1 - t ^ 2) ≤ 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let f := selfAKSym O i j
    let F := selfAKSym E i j
    let b := selfOCFiveSB t r O E i j
    let v := selfOCFiveSV t r O E i j
    3 * (F - 1 / t * f) ^ 2 + selfOSPotential r * f ^ 2 ≤
      selfOSB r * (F - selfAKShift t * f) ^ 2 +
      (selfOSPhi r + 0.60 * r * (1 - r ^ 2)) * f ^ 2 - 0.014 / 144 * (b ^ 2 + v ^ 2 / 14) +
      selfOSDiv t r (selfOSU r) (selfOSU' r) f F := by
  intro r f F b v
  let K := F - (1 - t ^ 2) / t * f
  have hk : t * K = t * F - (1 - t ^ 2) * f := by
    unfold K
    field_simp
  obtain ⟨hb, hv⟩ := self_os_rows O E i j hr hk
  have he : F - selfAKShift t * f = K - selfOSNu r * t * f := by
    unfold K r selfAKShift selfOSNu
    ring
  have he' : F - 1 / t * f = K - t * f := by
    unfold K
    field_simp
    ring
  unfold b v
  rw [hb, hv, he, he']
  exact self_os_point (Real.sqrt_nonneg _) hr' hr f K

end HarmonicMap
