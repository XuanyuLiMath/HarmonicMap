module

public import HarmonicMap.Defs.SelfNR
public import HarmonicMap.SixSphere.SelfNQSevenRU
public import HarmonicMap.SixSphere.SelfNQSevenRV
public import HarmonicMap.SixSphere.SelfNQSevenAJ
public import HarmonicMap.SixSphere.SelfNQSevenBK
public import HarmonicMap.SixSphere.SelfNQSevenNU
public import HarmonicMap.SixSphere.SelfNQSevenNV
public import HarmonicMap.SixSphere.SelfNQSevenDK

/-!
# Ordered products at degree 7

III.7B.7 of `main.tex`. Retain both mixed terms from each input
using the unrounded shift and the full product intervals.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Seven coefficient blocks from the degree 7 rows, before angular contraction. -/
theorem self_nr_seven_inputs {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁ r₂ a₁ a₂ b₁ b₂ n₁ n₂ d₁ d₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hr₁ : selfNFWithin r₁ 20.739 20.751 132.77 132.82 594.9 595.18)
    (hr₂ : selfNFWithin r₂ 15.166 15.178 94.163 94.213 428.88 429.16)
    (ha₁ : selfNFWithin a₁ 1.1 1.112 1.102 1.152 64.05 64.33)
    (ha₂ : selfNFWithin a₂ (-0.598) (-0.586) (-5.023) (-4.973) (-11.71) (-11.43))
    (hb₁ : selfNFWithin b₁ 8.545 8.557 53.571 53.621 258.06 258.34)
    (hb₂ : selfNFWithin b₂ 5.171 5.183 31.422 31.472 186.46 186.74)
    (hn₁ : selfNFWithin n₁ 15.9 15.912 102.889 102.939 445.11 445.39)
    (hn₂ : selfNFWithin n₂ 11.223 11.235 70.022 70.072 339.8 340.08)
    (hd₁ : selfNFWithin d₁ 3.582 3.594 18.451 18.501 128.49 128.77)
    (hd₂ : selfNFWithin d₂ 1.304 1.316 6.88 6.93 52.31 52.59) :
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ u₁ u₂)
      (-0.5078) 1.0269 (-0.5244) (-0.1354) (-0.3477) 0.7529 (-0.3808) (-0.1005) ∧
    selfNRWithin (selfNRDots (Real.sqrt 120)⁻¹ r₁ r₂ v₁ v₂)
      (-1.2339) 1.9345 0.6185 6.9864 (-0.9025) 1.381 0.4948 5.0822 ∧
    selfNRWithin (selfNRDots 1 a₁ a₂ j₁ j₂)
      8.6308 17.2475 (-1.6196) 2.8831 (-1.6771) 3.2425 0.7125 3.7311 ∧
    selfNRWithin (selfNRDots 1 b₁ b₂ k₁ k₂)
      (-48.5557) (-17.5259) (-38.4541) (-8.117) (-34.7038) (-13.8872) (-22.0913) (-3.1629) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ u₁ u₂)
      (-0.8428) 1.4887 (-0.8057) (-0.2064) (-0.4451) 1.2531 (-0.5651) (-0.1485) ∧
    selfNRWithin (selfNRDots (Real.sqrt 30)⁻¹ n₁ n₂ v₁ v₂)
      (-1.9608) 2.8685 0.9739 10.7646 (-1.2255) 2.2547 0.6268 7.4827 ∧
    selfNRWithin (selfNRDots 1 d₁ d₂ k₁ k₂)
      (-24.2277) (-10.4039) (-14.1651) (-1.9679) (-9.7963) (-4.2905) (-5.0946) (-0.4147) := by
  obtain ⟨hu₁, hu₂, hv₁, hv₂, hj₁, hj₂, hk₁, hk₂⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact self_nq_seven_ru hr₁ hr₂ hu₁ hu₂
  · exact self_nq_seven_rv hr₁ hr₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_seven_aj ha₁ ha₂ hj₁ hj₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_seven_bk hb₁ hb₂ hk₁ hk₂
  · exact self_nq_seven_nu hn₁ hn₂ hu₁ hu₂
  · exact self_nq_seven_nv hn₁ hn₂ hv₁ hv₂
  · simpa only [selfNRWithin, selfNRDots, one_mul] using
      self_nq_seven_dk hd₁ hd₂ hk₁ hk₂

end HarmonicMap
