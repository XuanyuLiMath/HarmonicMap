module

public import HarmonicMap.Defs.SelfMLBalance
public import HarmonicMap.SixSphere.SelfMLBound
public import HarmonicMap.SixSphere.SelfMLTrace
public import HarmonicMap.SixSphere.SelfMKSkew
public import HarmonicMap.SixSphere.SelfMKSkewBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The fixed lower bounds on the two radial rows

III.7C.2–3 of `main.tex`. Keep the two upper
bounds for the interaction separate and use each on its own row.
-/

public section

namespace HarmonicMap

/-- Choose H and control the two rows using the same fixed parameters. -/
theorem self_ml_bounds {p l R g m hB : ℝ} (h : selfMIParameters p l R g m)
    (hr : R ≤ 1) (hT : 14.4 * p ^ 2 + 9.6 * (R + 10 * l) ≤ 25.2)
    (h₁ : hB ≤ 1 + 0.60 * g) (h₂ : hB ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l)) :
    selfMLBounds p l R g m hB := by
  unfold selfMLBounds
  intro y δ δ₁ t c C ν ξ ζ Y N u H Z D k Q
  obtain ⟨hp, hp', hl, -, hR, -, hg, -, -, -, -, ht, -, -, -, hx, -, hν, hx', hζ,
    -, -, -, hY, -, hN, -⟩ := h
  have hd : 0 ≤ δ₁ := by unfold δ₁; positivity
  have ha : (1 + 0.28 * p + 0.04 * y) * (g + δ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd)
      (by unfold y; positivity)) ht
  have ht₀ : 0.05 ≤ t := by
    have hb : 1 ≤ 1 + 0.28 * p + 0.04 * y := by unfold y; linarith only [hp, sq_nonneg p]
    have hδ : 0.05 ≤ g + δ := by unfold δ y; linarith only [hg, sq_nonneg p]
    have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ g + δ by unfold δ y; positivity)
    linarith only [ha, hδ, he]
  refine ⟨ht₀, self_ml_bound hp hp'.le hg hR hr hl hT hx hx', ?_, ?_,
    self_mk_skew_block ht₀⟩
  · exact self_ml_trace hp hg hR hl ht (add_le_add h₂ le_rfl) hY.le le_rfl
  · exact self_mk_skew hp hp'.le hg hν hζ ha (add_le_add h₁ le_rfl) hN.le

end HarmonicMap
