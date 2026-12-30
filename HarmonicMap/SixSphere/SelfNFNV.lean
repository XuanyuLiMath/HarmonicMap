module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.SixSphere.SelfNFCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed shift bounds for K_v

III.7B.4 of `main.tex`. Enclose the reduced numerator and
the first coordinate before bounding the second.
-/

open Set

public section

namespace HarmonicMap

/-- The K_v row of (FI13), on the intervals for the full inverse. -/
theorem self_nf_nv {A P E D x y z : ℝ} (ha : A ∈ Icc 49.75 70.44)
    (he : E ∈ Icc 88 121.68) (hd : D ∈ Icc 55 88.80)
    (hb : 48.85 ≤ A - P ^ 2 / E) (hq : P / E ∈ Icc (-0.101) (-0.0278))
    (hx : x ∈ Icc 301.7 303.7) (hy : y ∈ Icc 4.5 6.5) (hz : z ∈ Icc (-5.95) (-5.05)) :
    selfNFWithin (selfNFShift A P E D x y z) (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055 := by
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have hB : A - P ^ 2 / E ∈ Icc 48.85 70.44 :=
    ⟨hb, (sub_le_self _ (div_nonneg (sq_nonneg P) hE.le)).trans ha.2⟩
  have h₁ : P / E * y ∈ Icc (-0.6565002) (-0.1250999) :=
    self_nf_product hq hy (by norm_num [mem_Icc])
  have h₂ : -(x - P / E * y) ∈ Icc (-304.3565003) (-301.8250998) := by
    constructor <;> linarith only [hx.1, hx.2, h₁.1, h₁.2]
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  have hu : u ∈ Icc (-3.1152151) (-2.1424267) :=
    self_nf_div h₂ hB (by norm_num) (by norm_num [mem_Icc])
  have h₃ : P / E * u ∈ Icc 0.0595593 0.3146369 :=
    self_nf_product hq hu (by norm_num [mem_Icc])
  have h₄ : -y ∈ Icc (-6.5) (-4.5) := by
    constructor <;> linarith only [hy.1, hy.2]
  have h₅ : (-y) / (2 * E) ∈ Icc (-0.036932) (-0.018491) :=
    self_nf_div h₄ he (by norm_num) (by norm_num [mem_Icc])
  have h₆ : -z ∈ Icc 5.05 5.95 := by
    constructor <;> linarith only [hz.1, hz.2]
  have h₇ : u ∈ Icc (-3.12) (-2.13) := by
    constructor <;> linarith only [hu.1, hu.2]
  refine ⟨h₇, ⟨?_, ?_⟩, self_nf_div h₆ hd (by norm_num) (by norm_num [mem_Icc])⟩
  · change _ ≤ (-y) / (2 * E) - P / E * u
    linarith only [h₅.1, h₃.2]
  · change (-y) / (2 * E) - P / E * u ≤ _
    linarith only [h₅.2, h₃.1]

end HarmonicMap
