module

public import HarmonicMap.Defs.SelfNR
public import HarmonicMap.SixSphere.SelfNQFiveRU
public import HarmonicMap.SixSphere.SelfNQFiveRV
public import HarmonicMap.SixSphere.SelfNQFiveAJ
public import HarmonicMap.SixSphere.SelfNQFiveBK
public import HarmonicMap.SixSphere.SelfNQFiveNU
public import HarmonicMap.SixSphere.SelfNQFiveNV
public import HarmonicMap.SixSphere.SelfNQFiveDK

/-!
# Ordered products at degree 5

III.7B.7 of `main.tex`. Retain both mixed terms from each input
using the unrounded shift and the full product intervals.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Seven coefficient blocks from the degree 5 rows, before angular contraction. -/
theorem self_nr_five_inputs {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 53.69 54.09 478.55 478.95 752.71 753.11)
    (hr₂ : selfNFWithin r₂ 37.83 38.23 321.29 321.69 (-2033.77) (-2033.37))
    (ha₁ : selfNFWithin a₁ (-0.53) (-0.13) 67.59 67.99 47.06 47.46)
    (ha₂ : selfNFWithin a₂ (-2.26) (-1.86) (-0.57) (-0.17) (-43.16) (-42.76))
    (hb₁ : selfNFWithin b₁ 21.64 22.04 211.9 212.3 14.4 14.8)
    (hb₂ : selfNFWithin b₂ 12.36 12.76 148.7 149.1 656.6 657)
    (hn₁ : selfNFWithin n₁ 42.07 42.47 355.37 355.77 377.93 378.33)
    (hn₂ : selfNFWithin n₂ 28.24 28.64 258.52 258.92 (-599.33) (-598.93))
    (hd₁ : selfNFWithin d₁ 6.78 7.18 115.8 116.2 37.85 38.25)
    (hd₂ : selfNFWithin d₂ 2.48 2.88 47.6 48 199.46 199.86) :
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ u₁ u₂)
      (-4.271) (-0.8416) (-1.4732) (-0.2767) (-10.2415) (-5.6985) (-1.0162) (-0.1664) ∧
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ v₁ v₂)
      (-5.9829) 1.5871 1.9705 20.6602 (-14.9648) (-6.5783) 4.9369 19.4412 ∧
    selfNRWithin (selfNRDots 1 a₁ a₂ j₁ j₂)
      (-73.4223) (-28.95) (-26.9967) (-0.8263) (-16.8979) (-8.0375) 0.2774 6.2011 ∧
    selfNRWithin (selfNRDots 1 b₁ b₂ k₁ k₂)
      (-6.8032) 39.2676 (-143.516) (-61.5953) (-113.2312) (-35.226) (-74.208) (-1.6415) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ u₁ u₂)
      (-6.9684) (-2.3851) (-2.2686) (-0.455) (-9.861) (-5.592) (-1.5553) (-0.2615) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ v₁ v₂)
      (-10.2621) 0.4439 4.4082 32.4288 (-14.012) (-5.055) 4.9802 25.5042 ∧
    selfNRWithin (selfNRDots 1 d₁ d₂ k₁ k₂)
      (-3.944) 21.7878 (-62.4768) (-21.2541) (-33.2201) (-9.1738) (-20.3929) 2.0449 := by
  obtain ⟨hu₁, hu₂, hv₁, hv₂, hj₁, hj₂, hk₁, hk₂⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact self_nq_five_ru hr₁ hr₂ hu₁ hu₂
  · exact self_nq_five_rv hr₁ hr₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_five_aj ha₁ ha₂ hj₁ hj₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_five_bk hb₁ hb₂ hk₁ hk₂
  · exact self_nq_five_nu hn₁ hn₂ hu₁ hu₂
  · exact self_nq_five_nv hn₁ hn₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_five_dk hd₁ hd₂ hk₁ hk₂

end HarmonicMap
