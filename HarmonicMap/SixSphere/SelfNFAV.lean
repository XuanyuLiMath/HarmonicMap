module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.SixSphere.SelfNFCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed shift bounds for J_v

III.7B.4 of `main.tex`. Enclose the reduced numerator and
the first coordinate before bounding the second.
-/

open Set

public section

namespace HarmonicMap

/-- The J_v row of (FI13), on the intervals for the full inverse. -/
theorem self_nf_av {A P E D x y z : ℝ} (ha : A ∈ Icc 32.85 53.54)
    (he : E ∈ Icc 76 109.68) (hd : D ∈ Icc 49 82.80)
    (hb : 32.24 ≤ A - P ^ 2 / E) (hq : P / E ∈ Icc (-0.0894) (-0.0118))
    (hx : x ∈ Icc 216.7 218.7) (hy : y ∈ Icc 16.2 18.2) (hz : z ∈ Icc (-7.89) (-6.99)) :
    selfNFWithin (selfNFShift A P E D x y z) (-3.43) (-2.02) (-0.43) (-0.096) 0.042 0.081 := by
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have hB : A - P ^ 2 / E ∈ Icc 32.24 53.54 :=
    ⟨hb, (sub_le_self _ (div_nonneg (sq_nonneg P) hE.le)).trans ha.2⟩
  have h₁ : P / E * y ∈ Icc (-1.6270801) (-0.1911599) :=
    self_nf_product hq hy (by norm_num [mem_Icc])
  have h₂ : -(x - P / E * y) ∈ Icc (-220.3270802) (-216.8911598) := by
    constructor <;> linarith only [hx.1, hx.2, h₁.1, h₁.2]
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  have hu : u ∈ Icc (-3.4169834) (-2.0255056) :=
    self_nf_div h₂ hB (by norm_num) (by norm_num [mem_Icc])
  have h₃ : P / E * u ∈ Icc 0.0239008 0.3054785 :=
    self_nf_product hq hu (by norm_num [mem_Icc])
  have h₄ : -y ∈ Icc (-18.2) (-16.2) := by
    constructor <;> linarith only [hy.1, hy.2]
  have h₅ : (-y) / (2 * E) ∈ Icc (-0.119737) (-0.0738511) :=
    self_nf_div h₄ he (by norm_num) (by norm_num [mem_Icc])
  have h₆ : -z ∈ Icc 6.99 7.89 := by
    constructor <;> linarith only [hz.1, hz.2]
  have h₇ : u ∈ Icc (-3.43) (-2.02) := by
    constructor <;> linarith only [hu.1, hu.2]
  refine ⟨h₇, ⟨?_, ?_⟩, self_nf_div h₆ hd (by norm_num) (by norm_num [mem_Icc])⟩
  · change _ ≤ (-y) / (2 * E) - P / E * u
    linarith only [h₅.1, h₃.2]
  · change (-y) / (2 * E) - P / E * u ≤ _
    linarith only [h₅.2, h₃.1]

end HarmonicMap
