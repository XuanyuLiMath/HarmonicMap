module

public import HarmonicMap.Defs.SelfMIParameters
import HarmonicMap.SixSphere.SelfNYJ
import HarmonicMap.SixSphere.SelfMNTraceRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Common ranges of the scalar costs

III.7D.1–4 of `main.tex`. Use the common parameter bounds for the
width and the two caps, and the projected budget for the trace coefficient.
-/

open Set

public section

namespace HarmonicMap

/-- The simultaneous parameter ranges used in (FI21)–(FI24). -/
theorem self_of_range (b v : EuclideanSpace ℝ (Fin 6)) (p l R m : ℝ) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    let u := hB + 0.494 * p ^ 2 * Real.sqrt g
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let Z := 13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g -
      (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
    selfMIParameters p l R g m → R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * (10 * l) →
      0.05 ≤ t ∧ t ≤ 2.71 ∧ g ≤ t ∧ u ∈ Icc 0 (5 * t) ∧
      0 < Z ∧ Z ≤ 28 ∧ max (40 * m - 6.72) 0 ≤ 3 := by
  intro g j hB u t Z h hR'
  obtain ⟨hp, hp', hl, hl', hR, -, hg, hg', -, -, hm, ht, -, ht', -⟩ := h
  have ha : g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l) ≤ t := by
    refine le_trans ?_ ht
    exact le_mul_of_one_le_left (by positivity)
      (by linarith only [hp, sq_nonneg p])
  have hu := self_ny_u b v hp hp'.le hl hR ha
  obtain ⟨hZ, hZ'⟩ := self_mn_trace_range hp hp'.le hg hg'.le hR
    (L := 10 * l) (by positivity) (by linarith only [hl']) hR'
  refine ⟨?_, ht'.le, ?_, hu, hZ, hZ', max_le (by linarith only [hm]) (by norm_num)⟩
  · linarith only [ha, hg, hl, hR, sq_nonneg p]
  · linarith only [ha, hl, hR, sq_nonneg p]

end HarmonicMap
