module

public import HarmonicMap.Defs.SelfLAProduct
import HarmonicMap.SixSphere.SelfModeSplit
import HarmonicMap.SixSphere.SelfModeOrthogonality
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum

/-!
# Tangential pairing of degree-two products

III.6A.3 of `main.tex`, (EV8). The two scalar embeddings pair with a product
through its normalized raising and lowering coordinates.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Each coordinate of the projected product has degree two. -/
theorem self_la_product_mem (M : 𝕄) (a : 𝔽) (k : Fin 6) :
    selfLAProduct M a k ∈ sphericalHarmonic 5 2 :=
  Submodule.smul_mem _ (Real.sqrt 6)
    (dirStep_mem (d := 5) 2 a (selfLALinear (WithLp.toLp 2 (M k))))

/-- The two scalar degrees and the vanishing contraction of the tangent remainder. -/
theorem self_la_tangent_split (M : 𝕄) (a : 𝔽) :
    selfLARaise M a ∈ sphericalHarmonic 5 3 ∧
    selfLALower M a ∈ sphericalHarmonic 5 1 ∧
    (∀ k, selfLATangent M a k ∈ sphericalHarmonic 5 2) ∧
    selfModeContract (selfLATangent M a) = 0 := by
  obtain ⟨hA, hL, -, -, -, -, hN, -, -, hz, -⟩ := self_mode_split 1 (self_la_product_mem M a)
  have hv : selfModeV 2 = Real.sqrt (((1 : ℕ) + 4 : ℝ) / (2 * (1 : ℕ) + 4)) := by
    norm_num [selfModeV]
  unfold selfLATangent selfLALower
  rw [hv]
  exact ⟨hA, hL, hN, hz⟩

private theorem la_embed_pair {j : ℕ} {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 j)
    (r : ℝ) (R : 𝕄) (b : 𝔽) :
    (∑ k, ⟪selfModeEmbed 2 r φ k, selfLAProduct R b k⟫) =
      ⟪φ, r⁻¹ • (∑ k, degreeStep 5 j k (selfLAProduct R b k))⟫ := by
  rw [self_mode_embed_pair (self_la_product_mem R b), real_inner_smul_right]
  have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic 5 j)
    φ (selfModeContract (selfLAProduct R b))
  rw [Submodule.starProjection_eq_self_iff.mpr hφ, selfModeContract, map_sum] at h
  exact congrArg (fun z : ℝ => r⁻¹ * z) h

/-- Subtract the two scalar pairings from the product pairing to obtain (EV8). -/
theorem self_la_product_split (M R : 𝕄) (a b : 𝔽) :
    (∑ k, ⟪selfLATangent M a k, selfLATangent R b k⟫) =
      (∑ k, ⟪selfLAProduct M a k, selfLAProduct R b k⟫) -
        ⟪selfLARaise M a, selfLARaise R b⟫ - ⟪selfLALower M a, selfLALower R b⟫ := by
  obtain ⟨hA, hL, hn, hz⟩ := self_la_tangent_split M a
  have he (r : ℝ) (φ : 𝓛) :
      (∑ k, ⟪selfLATangent M a k, selfModeEmbed 2 r φ k⟫) = 0 := by
    calc
      _ = ∑ k, ⟪selfModeEmbed 2 r φ k, selfLATangent M a k⟫ :=
        sum_congr rfl fun _ _ => real_inner_comm _ _
      _ = 0 := by rw [self_mode_embed_pair hn, hz, inner_zero_right, mul_zero]
  have hh : (∑ k, ⟪selfLATangent M a k, selfLATangent R b k⟫) =
      ∑ k, ⟪selfLATangent M a k, selfLAProduct R b k⟫ := by
    change (∑ k, ⟪selfLATangent M a k, selfLAProduct R b k -
      (selfModeEmbed 2 (selfModeU 2) (selfLARaise R b) k +
        selfModeEmbed 2 (selfModeV 2) (selfLALower R b) k)⟫) = _
    simp only [inner_sub_right, inner_add_right,
      sum_sub_distrib, sum_add_distrib, he, add_zero, sub_zero]
  rw [hh, selfLATangent]
  simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_add_left,
    sum_sub_distrib, sum_add_distrib]
  rw [la_embed_pair hA, la_embed_pair hL]
  exact (sub_sub _ _ _).symm

end HarmonicMap
