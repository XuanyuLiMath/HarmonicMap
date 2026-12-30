module

public import HarmonicMap.SixSphere.SelfWJTwo
import Mathlib.Tactic.NormNum

/-!
# Height intervals for the degree-two interactions

III.4E.4 of `main.tex`. Combine the finer squared-height estimates
of (WJ2) into the seven rows of the last column in (WH12).
-/

public section

namespace HarmonicMap

/-- Bounds on the moment multiplier throughout each closed interval of (WH12). -/
theorem self_wd_window {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x) :
    (0 ≤ x → x ≤ 0.1 → selfWJA r ≤ 3844) ∧
    (0.1 ≤ x → x ≤ 0.4 → selfWJA r ≤ 1850) ∧
    (0.4 ≤ x → x ≤ 0.5 → selfWJA r ≤ 1150) ∧
    (0.5 ≤ x → x ≤ 0.7 → selfWJA r ≤ 3090) ∧
    (0.7 ≤ x → x ≤ 0.75 → selfWJA r ≤ 3690) ∧
    (0.75 ≤ x → x ≤ 0.8 → selfWJA r ≤ 4310) ∧
    (0.8 ≤ x → x ≤ 1 → selfWJA r ≤ 7090) := by
  obtain ⟨hg, -, h₁, h₂, h₃, h₄, -⟩ := self_wj_two hr hx he
  obtain ⟨ha, hb, hc, hd, he', -, -⟩ := self_wj_refined hr he
  refine ⟨?_, fun h h' => (h₃ h h').1, h₄, ?_, hd, he', fun _ _ => hg.trans (by norm_num)⟩
  · intro h h'
    rcases le_total x 0.025 with hu | hl
    · exact (h₁ h hu).1
    · exact (h₂ hl h').1.trans (by norm_num)
  · intro h h'
    rcases le_total x 0.6 with hu | hl
    · exact (ha h hu).trans (by norm_num)
    rcases le_total x 0.65 with hu | hl'
    · exact (hb hl hu).trans (by norm_num)
    · exact hc hl' h'

end HarmonicMap
