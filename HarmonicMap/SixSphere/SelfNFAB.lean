module

public import HarmonicMap.Defs.SelfNF
public import HarmonicMap.SixSphere.SelfNFCorners
public import HarmonicMap.SixSphere.SelfNFUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed shift bounds for J_b

III.7B.4 of `main.tex`. Enclose the reduced numerator and
the first coordinate before bounding the second.
-/

open Set

public section

namespace HarmonicMap

/-- The J_b row of (FI13), on the intervals for the full inverse. -/
theorem self_nf_ab {A P E D x y z : ℝ} (ha : A ∈ Icc 32.85 53.54)
    (he : E ∈ Icc 76 109.68) (hd : D ∈ Icc 49 82.80)
    (hb : 32.24 ≤ A - P ^ 2 / E) (hq : P / E ∈ Icc (-0.0894) (-0.0118)) (hp : -6.786 ≤ P)
    (hx : x ∈ Icc (-213.8) (-211.8)) (hy : y ∈ Icc 174 176) (hz : z ∈ Icc (-21.62) (-20.72)) :
    selfNFWithin (selfNFShift A P E D x y z) 1.82 3.3 (-1.14) (-0.58) 0.124 0.221 := by
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have hB : A - P ^ 2 / E ∈ Icc 32.24 53.54 :=
    ⟨hb, (sub_le_self _ (div_nonneg (sq_nonneg P) hE.le)).trans ha.2⟩
  have h₁ : P / E * y ∈ Icc (-15.7344001) (-2.0531999) :=
    self_nf_product hq hy (by norm_num [mem_Icc])
  have h₂ : -(x - P / E * y) ∈ Icc 196.0655998 211.7468002 := by
    constructor <;> linarith only [hx.1, hx.2, h₁.1, h₁.2]
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  have hu : u ∈ Icc 1.8310196 3.2839145 :=
    self_nf_div h₂ hB (by norm_num) (by norm_num [mem_Icc])
  have h₃ : P / E * u ∈ Icc (-0.2935821) (-0.0216059) :=
    self_nf_product hq hu (by norm_num [mem_Icc])
  have h₄ : -y ∈ Icc (-176) (-174) := by
    constructor <;> linarith only [hy.1, hy.2]
  have h₅ : (-y) / (2 * E) ∈ Icc (-1.1578949) (-0.7932165) :=
    self_nf_div h₄ he (by norm_num) (by norm_num [mem_Icc])
  have h₆ : -z ∈ Icc 20.72 21.62 := by
    constructor <;> linarith only [hz.1, hz.2]
  have h₇ : u ∈ Icc 1.82 3.3 := by
    constructor <;> linarith only [hu.1, hu.2]
  refine ⟨h₇, ⟨?_, ?_⟩, self_nf_div h₆ hd (by norm_num) (by norm_num [mem_Icc])⟩
  · change _ ≤ (-y) / (2 * E) - P / E * u
    linarith only [h₅.1, h₃.2]
  · have hp' : P ≤ 0 := by
      have h := (div_le_iff₀ hE).mp hq.2
      linarith only [h, hE]
    exact self_nf_upper ha.1 hp hp' hE he.2 (by linarith only [hb]) hx.1 hy.1

end HarmonicMap
