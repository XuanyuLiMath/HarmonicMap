module

public import HarmonicMap.Defs.SelfWRWeight
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the radial multiplier for (AK1)

III.5A.2 of `main.tex`, lines 16419–16431. Away from the equator,
the pole in the derivative of the multiplier cancels its square.
-/

open Set

public section

namespace HarmonicMap

private theorem ak_derivative_cancel (z n c : ℝ) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let L := s / z + n * z
    let d := -2 - s / z ^ 2 + n - c * z ^ 2 / s
    6 * z * L - s * d - L ^ 2 =
      n * (6 - n) + (8 - n) * (1 - n) * s + c * z ^ 2 ∧
    8 * z * L - s * d - L ^ 2 =
      n * (8 - n) + (10 - n) * (1 - n) * s + c * z ^ 2 := by
  intro s L d
  unfold L d s
  constructor <;> field_simp <;> ring

/-- The signed-height derivative of the boundary term in the (AK1) square. -/
theorem self_ak_derivative {f : ℝ → ℝ} {z D : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1)
    (h₀ : z ≠ 0) (hd : HasDerivAt f (D / (1 - z ^ 2)) z) :
    let s := fun u : ℝ => 1 - u ^ 2
    let r := fun u => Real.sqrt (s u)
    let B := fun u => selfWRBc + 1.14 * s u
    let ν := fun u => 0.8875 - 0.30 * (1 - r u) ^ 2
    let L := fun u => s u / u + ν u * u
    let P := selfWRBc * (ν z * (6 - ν z) + (8 - ν z) * (1 - ν z) * s z) +
      1.14 * s z * (ν z * (8 - ν z) + (10 - ν z) * (1 - ν z) * s z) +
      B z * r z * z ^ 2 * (0.60 * (1 - r z))
    HasDerivAt (fun u => s u ^ 3 * B u * L u * f u ^ 2)
      (s z ^ 2 * (B z * D ^ 2 - B z * (D - L z * f z) ^ 2 - P * f z ^ 2)) z := by
  intro s r B ν L P
  have hs : 0 < s z := by
    unfold s
    linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
  have ds : HasDerivAt s (-2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have dr : HasDerivAt r (-z * r z / s z) z := by
    have hr : r z ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hr₂ : r z ^ 2 = s z := Real.sq_sqrt hs.le
    refine (ds.sqrt hs.ne').congr_deriv ?_
    change -2 * z / (2 * r z) = _
    rw [← hr₂]
    field_simp
  let c := r z * (0.60 * (1 - r z))
  let d := -2 - s z / z ^ 2 + ν z - c * z ^ 2 / s z
  have dn : HasDerivAt ν (-c * z / s z) z := by
    refine ((((dr.const_sub 1).pow 2).const_mul 0.30).const_sub 0.8875).congr_deriv ?_
    unfold c
    ring
  have dL : HasDerivAt L d z := by
    have hi := hasDerivAt_id' z
    refine ((ds.div hi h₀).add (dn.mul hi)).congr_deriv ?_
    unfold d
    field_simp
    ring
  have dB : HasDerivAt B (-2.28 * z) z := by
    refine ((ds.const_mul 1.14).const_add selfWRBc).congr_deriv ?_
    ring
  have hP : P = 6 * z * B z * L z - s z * ((-2.28 * z) * L z + B z * d) -
      B z * L z ^ 2 := by
    obtain ⟨h₆, h₈⟩ := ak_derivative_cancel z (ν z) c h₀ hs
    change 6 * z * L z - s z * d - L z ^ 2 =
      ν z * (6 - ν z) + (8 - ν z) * (1 - ν z) * s z + c * z ^ 2 at h₆
    change 8 * z * L z - s z * d - L z ^ 2 =
      ν z * (8 - ν z) + (10 - ν z) * (1 - ν z) * s z + c * z ^ 2 at h₈
    unfold P B
    rw [← sub_eq_of_eq_add h₆, ← sub_eq_of_eq_add h₈]
    unfold c
    ring
  change HasDerivAt f (D / s z) z at hd
  refine ((((ds.pow 3).mul dB).mul dL).mul (hd.pow 2)).congr_deriv ?_
  rw [hP]
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

end HarmonicMap
