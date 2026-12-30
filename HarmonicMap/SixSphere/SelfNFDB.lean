module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.SixSphere.SelfNFCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed shift bounds for V_b

III.7B.4 of `main.tex`. Enclose the reduced numerator and
the first coordinate before bounding the second.
-/

open Set

public section

namespace HarmonicMap

/-- The V_b row of (FI13), on the intervals for the full inverse. -/
theorem self_nf_db {A P E D x y z : ℝ} (ha : A ∈ Icc 30.55 55.97)
    (he : E ∈ Icc 81 120.69) (hd : D ∈ Icc 63 104.96)
    (hb : 30.38 ≤ A - P ^ 2 / E) (hq : P / E ∈ Icc (-0.0455) 0.0223)
    (hx : x ∈ Icc 63.99 64.59) (hy : y ∈ Icc 1.13 1.73) (hz : z ∈ Icc (-6.35) (-6.15)) :
    selfNFWithin (selfNFShift A P E D x y z) (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051 := by
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have hB : A - P ^ 2 / E ∈ Icc 30.38 55.97 :=
    ⟨hb, (sub_le_self _ (div_nonneg (sq_nonneg P) hE.le)).trans ha.2⟩
  have h₁ : P / E * y ∈ Icc (-0.0787151) 0.0385791 :=
    self_nf_product hq hy (by norm_num [mem_Icc])
  have h₂ : -(x - P / E * y) ∈ Icc (-64.6687152) (-63.9514208) := by
    constructor <;> linarith only [hx.1, hx.2, h₁.1, h₁.2]
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  have hu : u ∈ Icc (-1.0643306) (-0.5713007) :=
    self_nf_div h₂ hB (by norm_num) (by norm_num [mem_Icc])
  have h₃ : P / E * u ∈ Icc (-0.0237347) 0.0484272 :=
    self_nf_product hq hu (by norm_num [mem_Icc])
  have h₄ : -y ∈ Icc (-1.73) (-1.13) := by
    constructor <;> linarith only [hy.1, hy.2]
  have h₅ : (-y) / (2 * E) ∈ Icc (-0.0106792) (-0.0046813) :=
    self_nf_div h₄ he (by norm_num) (by norm_num [mem_Icc])
  have h₆ : -z ∈ Icc 6.15 6.35 := by
    constructor <;> linarith only [hz.1, hz.2]
  have h₇ : u ∈ Icc (-1.07) (-0.57) := by
    constructor <;> linarith only [hu.1, hu.2]
  refine ⟨h₇, ⟨?_, ?_⟩, self_nf_div h₆ hd (by norm_num) (by norm_num [mem_Icc])⟩
  · change _ ≤ (-y) / (2 * E) - P / E * u
    linarith only [h₅.1, h₃.2]
  · change (-y) / (2 * E) - P / E * u ≤ _
    linarith only [h₅.2, h₃.1]

end HarmonicMap
