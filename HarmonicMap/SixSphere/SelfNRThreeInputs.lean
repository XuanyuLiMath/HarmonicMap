module

public import HarmonicMap.Defs.SelfNR
public import HarmonicMap.SixSphere.SelfNQThreeRU
public import HarmonicMap.SixSphere.SelfNQThreeRV
public import HarmonicMap.SixSphere.SelfNQThreeAJ
public import HarmonicMap.SixSphere.SelfNQThreeBK
public import HarmonicMap.SixSphere.SelfNQThreeNU
public import HarmonicMap.SixSphere.SelfNQThreeNV
public import HarmonicMap.SixSphere.SelfNQThreeDK

/-!
# Ordered products at degree 3

III.7B.7 of `main.tex`. Retain both mixed terms from each input
using the unrounded shift and the full product intervals.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Seven coefficient blocks from the degree 3 rows, before angular contraction. -/
theorem self_nr_three_inputs {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 281.73 282.13 871.69 872.09 (-394.92) (-394.52))
    (hr₂ : selfNFWithin r₂ 163.36 163.76 (-2185.55) (-2185.15) 631.72 632.12)
    (ha₁ : selfNFWithin a₁ 59.56 59.96 15.67 16.07 126.69 127.09)
    (ha₂ : selfNFWithin a₂ 9.17 9.57 (-69.9) (-69.5) 103.97 104.37)
    (hb₁ : selfNFWithin b₁ 129.19 129.59 13.85 14.25 21.69 22.09)
    (hb₂ : selfNFWithin b₂ 88.02 88.42 742.15 742.55 (-319.65) (-319.25))
    (hn₁ : selfNFWithin n₁ 204.34 204.74 443.19 443.59 (-216.39) (-215.99))
    (hn₂ : selfNFWithin n₂ 136.51 136.91 (-617.11) (-616.71) 95.82 96.22)
    (hd₁ : selfNFWithin d₁ 83.18 83.58 16.45 16.85 93.21 93.61)
    (hd₂ : selfNFWithin d₂ 34.62 35.02 210.97 211.37 (-40.48) (-40.08)) :
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ u₁ u₂)
      (-11.1974) (-5.7623) (-6.1275) (-2.344) 17.2475 28.5044 (-4.3032) 0.3549 ∧
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ v₁ v₂)
      (-34.1731) (-14.0755) 35.9104 93.6302 (-18.3713) 6.4136 (-1.6719) 69.0919 ∧
    selfNRWithin (selfNRDots 1 a₁ a₂ j₁ j₂)
      105.7888 216.8664 (-207.2521) (-111.5211) 69.8915 134.3329 (-21.7865) 19.9877 ∧
    selfNRWithin (selfNRDots 1 b₁ b₂ k₁ k₂)
      (-134.7903) (-82.4658) (-408.7581) (-275.026) 5.5613 189.3449 (-556.314) (-253.567) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ u₁ u₂)
      (-11.3454) (-5.3533) (-8.5477) (-3.6098) 9.6639 16.399 (-5.8539) (-1.6147) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ v₁ v₂)
      (-46.8712) (-20.7494) 55.7328 131.0935 (-28.5096) (-6.55) 27.7993 92.1717 ∧
    selfNRWithin (selfNRDots 1 d₁ d₂ k₁ k₂)
      (-99.938) (-59.0405) (-264.1248) (-173.2913) (-13.5691) 38.9932 (-186.3139) (-91.1074) := by
  obtain ⟨hu₁, hu₂, hv₁, hv₂, hj₁, hj₂, hk₁, hk₂⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact self_nq_three_ru hr₁ hr₂ hu₁ hu₂
  · exact self_nq_three_rv hr₁ hr₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_three_aj ha₁ ha₂ hj₁ hj₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_three_bk hb₁ hb₂ hk₁ hk₂
  · exact self_nq_three_nu hn₁ hn₂ hu₁ hu₂
  · exact self_nq_three_nv hn₁ hn₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_three_dk hd₁ hd₂ hk₁ hk₂

end HarmonicMap
