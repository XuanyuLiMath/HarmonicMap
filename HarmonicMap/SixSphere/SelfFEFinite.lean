module

public import HarmonicMap.SixSphere.SelfFEAffine
public import HarmonicMap.SixSphere.SelfFEInterpolate
public import HarmonicMap.SixSphere.SelfFEFactors
public import HarmonicMap.SixSphere.SelfFELow
public import HarmonicMap.SixSphere.SelfFEMinors
public import HarmonicMap.SixSphere.SelfFERows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The finite part of the even radial estimate

III.5C.2 of `main.tex`. Combine the two low degrees with the signed
recurrence through degree eighteen and interpolate.
-/

public section

namespace HarmonicMap

/-- The truncated expression in (5C.2) already dominates the right side of (FE2). -/
theorem self_fe_finite {d : ℝ} (hd : 0.01 ≤ d) (b v : ℝ) (f : ℕ → ℝ) (hf : f 2 = 0) :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    let γ := selfZonalC 4 * selfZonalC 5
    (selfFEValue d + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      0.65 * (v - 0.2 * b) ^ 2 + (45.53 / 7 - 7.1) * b * (v - 0.2 * b) +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * f 4 +
      1.25 * f 4 ^ 2 + 1.14 * (40 / 11 * f 4 - 3 * β * b - 22 / 3 * γ * f 6) ^ 2 +
      (selfFERow d f 4 + selfFERow d f 6 +
      ∑ i ∈ Finset.range 6, selfFERow d f (2 * i + 8)) := by
  intro β γ
  obtain ⟨c, m, hm, he⟩ := self_fe_affine f
  let A := 0.65 * (v - 0.2 * b) ^ 2 + (45.53 / 7 - 7.1) * b * (v - 0.2 * b) +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * f 4 +
      1.25 * f 4 ^ 2 + 1.14 * (40 / 11 * f 4 - 3 * β * b - 22 / 3 * γ * f 6) ^ 2
  let B := 0.011 * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v
  have hkn {t G L : ℝ} (ht : selfFEMinors t G L)
      (hg : G * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow t f (2 * i + 8)) :
      L * b ^ 2 ≤ A + c - B + t * m := by
    obtain ⟨hb, hγ, _, _, h₄, h₆, h₆', ha, _⟩ := self_fe_factors
    have hw : (L + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
        A + (selfFERow t f 4 + selfFERow t f 6 + G * f 6 ^ 2) :=
      self_fe_low ht b v f hf hb hγ h₄ h₆ h₆' ha
    unfold B
    linarith only [he t, hw, hg]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := self_fe_minors
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := self_fe_rows f
  have h := self_fe_interpolate hm (sq_nonneg b) hd
    (hkn p1 r1) (hkn p2 r2) (hkn p3 r3) (hkn p4 r4) (hkn p5 r5)
    (hkn p6 r6) (hkn p7 r7) (hkn p8 r8) (hkn p9 r9)
  rw [he d]
  change _ ≤ A + (c + d * m)
  unfold B at h
  linarith only [h]

end HarmonicMap
