module

public import HarmonicMap.SixSphere.SelfSecondEnvelope
public import HarmonicMap.SixSphere.SelfSecondTangents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The upper energy exclusion in row II

III.1.8, `main.tex` lines 6442–6497. The change from z to Z₀ in the
projection cost is bounded by the term 0.216 Z₀ e. The interpolation
and the lower tangents then give the contradiction at each fixed v.
-/

public section

namespace HarmonicMap

local notation "bCost" => (fun H d : ℝ => (max (10 * H - 7.73 +
  166 * (0.098 * d + 0.036) / (12 * H + 4.15 - 0.48 * d)) 0 + 1.02 * d) / 8)

private theorem second_conflict {z Z e R u v b F A M B T : ℝ}
    (hR : R = 1 + 6 * e) (hZ : Z = z * R) (hZ₀ : 0 ≤ Z)
    (hZ' : Z ≤ 2.323) (he : 0 ≤ e) (ht : u ≤ 1.8)
    (hl : B ≤ F - A)
    (h : F + (M - 2.7 * u - 3.6) * e ≤
      A + R * ((0.131 + 0.144 * Z) * v * (1 - v) + v * b))
    (hc : (0.131 + 0.144 * z) * v * (1 - v) + v * b ≤ T)
    (hs : T < B ∧ 2.7 * 1.8 + 3.6 + 6 * T + 0.216 * 2.323 ≤ M) : False := by
  have hR0 : 0 ≤ R := by linarith only [hR, he]
  have hp : R * ((0.131 + 0.144 * Z) * v * (1 - v) + v * b) =
      R * ((0.131 + 0.144 * z) * v * (1 - v) + v * b) +
        0.864 * Z * e * (v * (1 - v)) := by rw [hZ, hR]; ring
  have hq : 0.864 * Z * e * (v * (1 - v)) ≤ 0.216 * Z * e := by
    linarith only [mul_nonneg (mul_nonneg hZ₀ he) (sq_nonneg (v - 0.5))]
  have hm : 6 * T + 0.216 * Z ≤ M - 2.7 * u - 3.6 := by
    linarith only [hs.2, ht, hZ']
  linarith only [hl, hs.1, h, hp, hq, mul_le_mul_of_nonneg_left hc hR0,
    mul_le_mul_of_nonneg_right hm he, congrArg (· * T) hR]

/-- The high-energy comparison of row II implies the first part of (G2). -/
theorem self_second_energy {z d Z e R u v H F A : ℝ}
    (hR : R = 1 + 6 * e) (hZ : Z = z * R) (hZ₀ : 0 ≤ Z)
    (hZ' : Z ≤ 2.323) (he : 0 ≤ e) (ht : u ≤ 1.8)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hz' : z ≤ 2.323) (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (hH : 0.53452 ≤ H)
    (hu : H ≤ 1.4 * (0.3818 + 0.00558 * max 0.60 z + 0.02509 * max (max 0.60 z / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * max 0.60 z) *
        min (max 0.60 z / (1 - 8 * max 0.60 z / 27)) 3.858) + 0.03978 * d)
    (hl : 1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d ≤ F - A)
    (h : F + ((8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) - 2.7 * u - 3.6) * e ≤
      A + R * ((0.131 + 0.144 * Z) * v * (1 - v) + v * bCost H d)) : z < 0.94 := by
  apply lt_of_not_ge
  intro hz
  rw [max_eq_right (show 0.60 ≤ z by linarith only [hz])] at hu
  obtain ⟨ha, hb, hc, hf⟩ := self_second_envelope hv hv' hz hz' hd hd' hH hu
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_second_tangents hz hz' hd hd'
  rcases le_total z 1.20 with h1 | h1
  · exact second_conflict hR hZ hZ₀ hZ' he ht hl h (ha h1) (h₁ h1)
  rcases le_total z 1.50 with h2 | h2
  · exact second_conflict hR hZ hZ₀ hZ' he ht hl h (hb h1 h2) (h₂ h1 h2)
  rcases le_total z 1.80 with h3 | h3
  · exact second_conflict hR hZ hZ₀ hZ' he ht hl h (hc h2 h3) (h₃ h2 h3)
  exact second_conflict hR hZ hZ₀ hZ' he ht hl h (hf h3) (h₄ h3)

end HarmonicMap
