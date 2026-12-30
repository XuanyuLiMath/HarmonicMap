module

public import HarmonicMap.Defs.SelfMIParameters
public import HarmonicMap.SixSphere.SelfMHWidth
public import HarmonicMap.SixSphere.SelfMIWeights
public import HarmonicMap.SixSphere.SelfMIEta
public import HarmonicMap.SixSphere.SelfMIMu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The common parameter estimates

III.7A.1 and III.7C.1 of `main.tex`. Use the width bounds and the total
moment ratio before estimating the three inverse corrections.
-/

public section

namespace HarmonicMap

/-- (FI18) and the common controls in (FI5)–(FI7) from the moment and spread bounds. -/
theorem self_mi_parameters {p l R g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hR : 0 ≤ R) (hR' : R + 10 * l ≤ 1.734)
    (hg : 0 ≤ g) (hg' : g < 5 / 3)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m ≤ (0.290 + 0.0344 * p) * p)
    (hm₀ : m < 0.243) : selfMIParameters p l R g m := by
  unfold selfMIParameters
  intro y δ δ₁ a t c C ν ξ ζ Y Z N
  have hd : 0 ≤ δ₁ := by unfold δ₁; positivity
  have h₁ : δ₁ ≤ 0.08 * 1.734 := by unfold δ₁; linarith only [hR']
  have hc : 0 ≤ c := le_max_right _ _
  have hc' : c ≤ 3 := max_le (by linarith only [hm₀]) (by norm_num)
  have hC : 28 * g + 1 ≤ C := by unfold C y; linarith only [hd, sq_nonneg p]
  obtain ⟨ht, ht', ht₀⟩ := self_mh_width hp hp'.le hg hg'.le hd h₁ hm hm' hm₀
  obtain ⟨hν, hξ, hζ, hν', hξ', hζ'⟩ := self_mi_weights hp hp'.le hg hc hc' hC
  obtain ⟨he, he', he''⟩ := self_mi_eta hg hg'.le hν' hξ' hζ'
  exact ⟨hp, hp', hl, hl', hR, hR', hg, hg', hm, hm', hm₀, ht, ht', ht₀,
    hν, hξ, hζ, hν', hξ', hζ', he, he', he'', self_mi_mu hp hp'.le hg hc hc'⟩

end HarmonicMap
