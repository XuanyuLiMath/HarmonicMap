module

public import HarmonicMap.SixSphere.SelfWDSelect
public import HarmonicMap.SixSphere.SelfWJExpansion
public import HarmonicMap.SixSphere.SelfWJDual
import HarmonicMap.SixSphere.SelfGPRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The diagonal prices for the adjacent multiplier of (2B.2)

III.4E.4 of `main.tex`. Use the same two moments for j, J,
the two dual estimates in (WJ), and the strong budget P.
-/

open Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The actual profile satisfies the uniform bound and the two inequalities of (4E.1). -/
theorem self_wd_slice (m b : 𝔽) (t R α p : ℝ) (ht : t ^ 2 < 1)
    (hR : 0 ≤ R) (hl : α ^ 2 ≤ 0.10) (hp : p ^ 2 ≤ 1) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * t ^ 2) + 0.369 * Real.sqrt R)
    let U := selfWDD false (r t) R (α ^ 2) (p ^ 2) (Q ^ 2 / 8)
    let V := selfWDD true (r t) R (α ^ 2) (p ^ 2) (Q ^ 2 / 8)
    S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
      ‖J t‖ ^ 2 ≤ 84.2 ^ 2 * σ ∧
      selfWDPair (r t) (‖J t‖ ^ 2) σ U V (selfWDHO (t ^ 2) σ) (selfWDHE (t ^ 2)) := by
  intro v j x s q Pq W E r M L d P J S σ Q U V hb
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  have hr : 0 < r t := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have he : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht.le)
  have hS : 0 ≤ S := by unfold S; positivity
  have hs : 0 ≤ σ := by unfold σ; positivity
  have hj : ‖j‖ ^ 2 ≤ 0.11030 * S := (self_gp_ratio b m).2.2.1
  have hj' : ‖j‖ ^ 2 ≤ 0.1104 * S := by linarith only [hj, hS]
  have hJ : ‖J t‖ ^ 2 ≤ min (selfWJA (r t) * σ) (selfWJB (r t) * S) := by
    have hu : J t = selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v :=
      self_wj_expansion m b t ht'
    rw [hu]
    exact self_wj_dual m b (r t)
  have hb' : R + S + 1.63 * α ^ 2 ≤ min (1 - 0.414 * p ^ 2) (1.825 - 1.568 * p ^ 2) := by
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp (le_sub_iff_add_le.mp hb)
    exact le_min (by linarith only [h₁, sq_nonneg p]) (by linarith only [h₂])
  exact ⟨(le_min_iff.mp hJ).1.trans
    (mul_le_mul_of_nonneg_right (self_wj_two hr.le (sq_nonneg t) he).1 hs),
    self_wd_select hr (sq_nonneg t) he hR (sq_nonneg α) hl (sq_nonneg p) hp hS hj'
      hb' (sq_nonneg ‖J t‖) hs hJ⟩

end HarmonicMap
