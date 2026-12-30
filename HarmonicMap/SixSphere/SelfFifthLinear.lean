module

public import HarmonicMap.SixSphere.CoreUses
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.SixSphere.Projection
public import HarmonicMap.Link.FiveGram

/-!
# The linear denominator in the fifth comparison

III.1.9, `main.tex` lines 6684–6689. The mass outside degree one
is below 0.135, so the linear product estimate from Part II suffices.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The linear bound for (FM) on the shorter interval of (G2). -/
theorem isLinearBound_self_68 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hs : 0.865 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u < 6.94) :
    IsLinearBound u 6 68 := by
  refine isLinearBound_of_unit (c₀ := 1.375) (by norm_num) (fun b hb => ?_) (by norm_num)
  obtain ⟨hsum, -, h₀, h₁, hnn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hm := sum_le_hasSum (Finset.range 3) (fun j _ => hnn j) hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₁] at hm
  have hgap := energy_linear_ge hu.toIsSmoothLink hu.harmonic hb
  rcases eq_or_ne (firstHarmonic u b) 0 with h | h
  · rw [h, norm_zero] at hgap
    linarith only [hm, hs, hnn 2, hgap]
  have hn := norm_pos_iff.mpr h
  let c := ‖firstHarmonic u b‖⁻¹ • firstHarmonic u b
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have he : ⟪firstHarmonic u b, c⟫ = ‖firstHarmonic u b‖ := by
    unfold c
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hg := energy_gram_le hu.toIsSmoothLink hu.harmonic b c
  rw [he] at hg
  simp_rw [← real_inner_comm c] at hg
  push_cast at hg
  have hp := (projection_energy_lt le_rfl hu ht.le hc).le.trans
    (show 0.394 * linkEnergy u ≤ 0.394 * 6.94 by linarith only [ht'])
  have hM : 0 ≤ ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼) :=
    integral_nonneg fun ξ => mul_nonneg (gradNormSq_nonneg _ _) (sq_nonneg _)
  linarith only [hm, hs, hnn 2, hgap, hg.trans (mul_le_mul_of_nonneg_left hp hM)]

end HarmonicMap
