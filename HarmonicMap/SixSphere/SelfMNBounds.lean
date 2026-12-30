module

public import HarmonicMap.Defs.SelfMNBalance
public import HarmonicMap.SixSphere.SelfMNCoeff
public import HarmonicMap.SixSphere.SelfMNFRThree
public import HarmonicMap.SixSphere.SelfMNSymBlock
public import HarmonicMap.SixSphere.SelfMNTraceRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three positive coefficients for the radial completion

III.7C.4 of `main.tex`. The moment estimates
yield the range of the trace bound and the upper bound on R
needed for the symmetric weak charge.
-/

public section

namespace HarmonicMap

/-- The symmetric estimate and the positivity checks of (FI28) and (FR3). -/
theorem self_mn_bounds {p l R g m hB β r : ℝ} (h : selfMIParameters p l R g m)
    (h₀ : selfMLBounds p l R g m hB) (hr : 0 ≤ r) (hr' : 0.114 * g ≤ r)
    (h₁ : r + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l)
    (h₂ : r + R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * (10 * l))
    (hT : 14.4 * p ^ 2 + 9.6 * (R + 10 * l) ≤ 25.2)
    (hB' : hB ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    (hb : β ≤ 5.4 * (10 * l) * R / (4.52 - 2.23 * p ^ 2)) :
    selfMNBounds p l R g m hB β := by
  unfold selfMNBounds
  intro y δ δ₁ t c C ν ξ ζ Y Z u X V D k Q
  obtain ⟨hp, hp', hl, hl', hR, hw, hg, hg', -, -, -, ht, -, ht', -, hx, hz, -, hx', hz',
    -, -, -, -, -, -, hμ⟩ := h
  have hL : 0 ≤ 10 * l := by positivity
  have hL' : 10 * l ≤ 1 := by linarith only [hl']
  have hy : p ^ 2 ≤ 1 := by linarith only [hp', mul_le_mul_of_nonneg_left hp'.le hp]
  have he : R ≤ selfMNR (p ^ 2) g (10 * l) := by
    obtain ⟨ha, hd⟩ := le_min_iff.mp (le_sub_iff_add_le.mp h₁)
    unfold selfMNR
    rcases le_total (p ^ 2) 0.725 with hq | hq
    · rw [max_eq_right (sub_nonpos.mpr hq)]
      linarith only [ha, hr']
    · rw [max_eq_left (sub_nonneg.mpr hq)]
      linarith only [hd, hr']
  have hf := self_mn_weak (sq_nonneg p) hy hg hg'.le hL hL' hR he hb
  obtain ⟨-, -, -, hq, hq', -⟩ := self_mm_b hp hp'.le
  have h₃ := self_mn_coeff hp hp'.le hg hg'.le hl hl' hR hT hB' hx hz hx' hz' hμ.le β t
  refine ⟨self_mn_trace_range hp hp'.le hg hg'.le hR hL hL' ?_, ?_,
    self_mn_sym_block h₀.1 ht'.le⟩
  · linarith only [h₂, hr]
  · exact self_mn_fr_three hp hp'.le hg hg'.le hq (hq.trans hq') (add_nonneg hR hL)
      hw ht ht'.le hf h₃

end HarmonicMap
