module

public import HarmonicMap.SixSphere.SelfOSShift
public import HarmonicMap.SixSphere.SelfOSBernstein
public import HarmonicMap.SixSphere.SelfONPhi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two pointwise comparisons before integration

III.5F.1–2 of `main.tex`. The last parenthesis on the right of
each inequality integrates to zero by (OC6).
-/

public section

namespace HarmonicMap

/-- The skew row, with the amount required for (FI25) on the left. -/
theorem self_on_point {t r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : r ^ 2 = 1 - t ^ 2)
    (f K : ℝ) :
    let Y := K - selfONEta r * t * f
    let b := selfONB r * f + 2 * (19 - 6 * r ^ 2) * t * Y
    let v := selfONV r * f + 32 * t * Y
    let Z := selfONZ r
    1.55 * f ^ 2 ≤ selfOSB r * (K - selfOSNu r * t * f) ^ 2 +
      (13 * r + selfOSPhi r - 0.734) * f ^ 2 - 0.030 / 240 * (b ^ 2 + v ^ 2 / 14) +
      (t * Z * (K * f + f * K) -
        ((6 - 9 * (1 - t ^ 2)) * Z - t * (-t * r * selfONZ' r)) * f * f) := by
  intro Y b v Z
  have hφ : 0.57 < r + selfOSPhi r := self_on_phi hr hr'
  have h : 1.55 ≤ selfONPotential r + (r + selfOSPhi r) := by
    linarith only [hφ, self_on hr hr']
  have hY := mul_nonneg (self_os_leading hr hr').1.le (sq_nonneg Y)
  have he := self_os_shift ht f K (selfOSB r) (selfOSNu r) (selfONEta r)
    (0.030 / 240) (selfONB r) (selfONV r) (2 * (19 - 6 * r ^ 2)) 0 (selfONZ' r)
  simp only [add_zero, mul_zero, zero_mul] at he
  have hl := mul_le_mul_of_nonneg_right h (sq_nonneg f)
  unfold selfONPotential at hl
  unfold b v Z
  unfold selfONZ at hl ⊢
  unfold Y at hY ⊢
  linarith only [he, hl, hY]

/-- The symmetric row, retaining three times the shifted energy in (5F.3). -/
theorem self_os_point {t r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : r ^ 2 = 1 - t ^ 2)
    (f K : ℝ) :
    let Y := K - t * f
    let b := selfOSCB r * f + 2 * (19 - 6 * r ^ 2) * t * Y
    let v := selfOSCV r * f + 32 * t * Y
    let Z := selfOSU r
    3 * Y ^ 2 + selfOSPotential r * f ^ 2 ≤ selfOSB r * (K - selfOSNu r * t * f) ^ 2 +
      (selfOSPhi r + 0.60 * r * (1 - r ^ 2)) * f ^ 2 - 0.014 / 144 * (b ^ 2 + v ^ 2 / 14) +
      (t * Z * (K * f + f * K) -
        ((6 - 9 * (1 - t ^ 2)) * Z - t * (-t * r * selfOSU' r)) * f * f) := by
  intro Y b v Z
  have hY := mul_le_mul_of_nonneg_right (self_os_leading hr hr').2.le (sq_nonneg Y)
  have he := self_os_shift ht f K (selfOSB r) (selfOSNu r) 1
    (0.014 / 144) (selfOSCB r) (selfOSCV r) (2 * (19 - 6 * r ^ 2)) (selfOSM r) (selfOSU' r)
  have hs := sq_nonneg (3.2 * Y + t * selfOSM r * f)
  have ht' := congrArg (fun x => x * selfOSM r ^ 2 * f ^ 2) ht
  unfold b v Z selfOSPotential
  unfold selfOSU
  unfold Y at hY hs ⊢
  linarith only [he, hY, hs, ht']

end HarmonicMap
