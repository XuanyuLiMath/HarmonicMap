module

public import HarmonicMap.Defs.SelfMI
public import HarmonicMap.SixSphere.SelfMMB
public import HarmonicMap.SixSphere.SelfMMRange
public import HarmonicMap.SixSphere.SelfMMMove
public import HarmonicMap.SixSphere.SelfMMLow
public import HarmonicMap.SixSphere.SelfMMHigh
import Mathlib.Tactic.Linarith

/-!
# A common lower bound for all three symmetric terms

III.7C.4 of `main.tex`. Interpolate at
q = 0 and q = 14.2 after increasing the two inverse weights.
-/

public section

namespace HarmonicMap

/-- The interpolated bound on the minimum in (FI6) used for (FR1). -/
theorem self_mm_min {g p ν ξ ζ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hν : 0 ≤ ν)
    (hν' : ν ≤ g / (4 + 112 * g)) (hν₀ : g / (112 * g + 29.2) ≤ ν)
    (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) (hx : ξ ≤ g / (244 + 60 * g)) (hz : ζ ≤ g / (188 + 60 * g)) :
    let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
    let b := q / 14.2
    10.81 - 9.76 * b - (1032 - 330 * b) * ν - 0.48 * b * g -
      (1626 - 492 * b) * (g / (188 + 60 * g)) ≤ selfMIMin p ν ξ ζ := by
  intro q b
  let x := g / (244 + 60 * g)
  let z := g / (188 + 60 * g)
  let J := 10.81 - 1032 * ν - 1007 * x - 782 * z
  let K := 1.05 - 702 * ν - 778 * x - 481 * z - 0.48 * g
  obtain ⟨hx₀, hxz, hx₁, hn, hl, hu, he⟩ := self_mm_range hg hg' hν hν' hν₀
  obtain ⟨hq, hq', hb, hj, hk, hqb⟩ := self_mm_b hp hp'
  change 0 ≤ b at hb
  have hb' : b ≤ 1 := (hj.trans hk).trans hp'
  apply le_trans (b := (1 - b) * J + b * K)
  · have hi : x ≤ 0.838 * z := hx₁
    have hv : 0 ≤ z := hx₀.trans hxz
    have h₁ : 10.81 - 1032 * ν - 1626 * z ≤ J := by
      unfold J
      linarith only [hi, hv]
    have h₂ : 1.05 - 702 * ν - 1134 * z - 0.48 * g ≤ K := by
      unfold K
      linarith only [hi, hv]
    unfold z at h₁ h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb'),
      mul_le_mul_of_nonneg_left h₂ hb]
  · have h₁ := self_mm_low hg hν hx₀ hxz hx hz hn hb hb'
    have h₂ := self_mm_high hb hb' hν hx₀ (hx₀.trans hxz) hn hl hu he
    have h₃ := self_mm_move hq hq' hν hξ hζ hx hz hxz
    dsimp only [selfMIMin]
    refine le_min ?_ (le_trans ?_ h₃)
    · rw [hqb]
      exact h₁
    · rw [hqb]
      exact h₂

end HarmonicMap
