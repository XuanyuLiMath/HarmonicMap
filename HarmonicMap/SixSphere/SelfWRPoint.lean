module

public import HarmonicMap.Defs.SelfWRDensity
import HarmonicMap.SixSphere.SelfWRPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise bounds for both radial parities

III.4A.1–3, `main.tex` lines 13640–13679 and 13818–13837.
Apply the potential estimate to the whole odd profile. The
kinetic tangent is used only for its degree-one complement.
-/

public section

namespace HarmonicMap

/-- The pointwise potential estimate at signed height. -/
theorem self_wr_point {t : ℝ} (ht : 0 < 1 - t ^ 2) :
    -89.74 + 42.45 * t ^ 2 ≤ selfWRPotential t := by
  have hr : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [sq_nonneg t]⟩
  have h := (self_wr_potential _ (Real.sqrt_nonneg _) hr).1
  rw [Real.sq_sqrt ht.le, sub_sub_cancel] at h
  exact h

/-- The radial kinetic tangent at squared radius .30. -/
theorem self_wr_tangent {s : ℝ} (hs : 0 < s) (d : ℝ) :
    7.0376 * d ^ 2 + 0.6763 * (d ^ 2 / s) ≤
      (selfWRBc + 1.14 * s) * d ^ 2 + selfWRSigma * (d ^ 2 / s) := by
  have hc : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  have hσ : 0.7789 ≤ selfWRSigma := by norm_num [selfWRSigma]
  have h := mul_nonneg (sq_nonneg (s - 0.30)) (div_nonneg (sq_nonneg d) hs.le)
  have hr : s * (d ^ 2 / s) = d ^ 2 := mul_div_cancel₀ _ hs.ne'
  linarith only [h, hr, congrArg (s * ·) hr, mul_le_mul_of_nonneg_right hc (sq_nonneg d),
    mul_le_mul_of_nonneg_right hσ (div_nonneg (sq_nonneg d) hs.le)]

/-- Linear, mixed and remainder terms of the odd form, before integration by parts. -/
theorem self_wr_odd_point {t : ℝ} (ht : 0 < 1 - t ^ 2) (α d y : ℝ) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let V := -89.74 + 42.45 * t ^ 2
    7.0376 * d ^ 2 + 0.6763 * (d ^ 2 / s) + V * y ^ 2 + α ^ 2 * selfWRLinear t +
        2 * α * (selfWRFlux t * d + t * (V - r * selfWRU (t ^ 2)) * y) ≤
      selfWRDensity α t (α * s + d) (α * t + y) := by
  intro s r V
  let K := fun z => (selfWRBc + 1.14 * s) * z ^ 2 + selfWRSigma * (z ^ 2 / s)
  have hk : K (α * s + d) = K d +
      α ^ 2 * (selfWRBc * s ^ 2 + 1.14 * s ^ 3 + selfWRSigma * s) +
      2 * α * selfWRFlux t * d := by
    have hs : 0 < s := ht
    unfold K
    change _ = _ + 2 * α * (selfWRBc * s + 1.14 * s ^ 2 + selfWRSigma) * d
    field_simp
    ring
  have hv := mul_le_mul_of_nonneg_right (self_wr_point ht) (sq_nonneg (α * t + y))
  change _ ≤ K (α * s + d) + selfWRPotential t * (α * t + y) ^ 2 -
    2 * α * r * t * selfWRU (t ^ 2) * (α * t + y)
  rw [hk]
  unfold K selfWRLinear V r s
  linarith only [self_wr_tangent ht d, hv]

end HarmonicMap
