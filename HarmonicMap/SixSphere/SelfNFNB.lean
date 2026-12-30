module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.SixSphere.SelfNFCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed shift bounds for K_b

III.7B.4 of `main.tex`. Enclose the reduced numerator and
the first coordinate before bounding the second.
-/

open Set

public section

namespace HarmonicMap

/-- The K_b row of (FI13), on the intervals for the full inverse. -/
theorem self_nf_nb {A P E D x y z : ℝ} (ha : A ∈ Icc 49.75 70.44)
    (he : E ∈ Icc 88 121.68) (hd : D ∈ Icc 55 88.80)
    (hb : 48.85 ≤ A - P ^ 2 / E) (hq : P / E ∈ Icc (-0.101) (-0.0278))
    (hx : x ∈ Icc 97.43 99.43) (hy : y ∈ Icc (-48.3) (-46.3)) (hz : z ∈ Icc 17.94 18.84) :
    selfNFWithin (selfNFShift A P E D x y z) (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1) := by
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have hB : A - P ^ 2 / E ∈ Icc 48.85 70.44 :=
    ⟨hb, (sub_le_self _ (div_nonneg (sq_nonneg P) hE.le)).trans ha.2⟩
  have h₁ : P / E * y ∈ Icc 1.2871399 4.8783001 :=
    self_nf_product hq hy (by norm_num [mem_Icc])
  have h₂ : -(x - P / E * y) ∈ Icc (-98.1428603) (-92.5516998) := by
    constructor <;> linarith only [hx.1, hx.2, h₁.1, h₁.2]
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  have hu : u ∈ Icc (-1.004533) (-0.656954) :=
    self_nf_div h₂ hB (by norm_num) (by norm_num [mem_Icc])
  have h₃ : P / E * u ∈ Icc 0.0182632 0.101458 :=
    self_nf_product hq hu (by norm_num [mem_Icc])
  have h₄ : -y ∈ Icc 46.3 48.3 := by
    constructor <;> linarith only [hy.1, hy.2]
  have h₅ : (-y) / (2 * E) ∈ Icc 0.190253 0.274432 :=
    self_nf_div h₄ he (by norm_num) (by norm_num [mem_Icc])
  have h₆ : -z ∈ Icc (-18.84) (-17.94) := by
    constructor <;> linarith only [hz.1, hz.2]
  have h₇ : u ∈ Icc (-1.02) (-0.65) := by
    constructor <;> linarith only [hu.1, hu.2]
  refine ⟨h₇, ⟨?_, ?_⟩, self_nf_div h₆ hd (by norm_num) (by norm_num [mem_Icc])⟩
  · change _ ≤ (-y) / (2 * E) - P / E * u
    linarith only [h₅.1, h₃.2]
  · change (-y) / (2 * E) - P / E * u ≤ _
    linarith only [h₅.2, h₃.1]

end HarmonicMap
