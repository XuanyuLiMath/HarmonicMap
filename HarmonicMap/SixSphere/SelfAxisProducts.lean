module

public import HarmonicMap.SixSphere.SelfAxisLinear
public import HarmonicMap.SixSphere.SelfAxisCubic
public import HarmonicMap.SixSphere.SelfSpectral
import HarmonicMap.SixSphere.EvenSums

/-!
# The two projection bounds of (AX1)

III.1.12. Use the same lowering norm in the degree-one and degree-three
estimates for a unit direction. When the quadratic mass vanishes, both
terms containing the parameter vanish for every choice of the parameter.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem axis_weight {L q : ℝ} (hl : 0 ≤ L) (hq : 0 ≤ q)
    (hu : L ≤ 4 / 21 * q) :
    ∃ ω₂ : ℝ, 0 ≤ ω₂ ∧ ω₂ ≤ 6 / 7 ∧ L = 2 / 9 * ω₂ * q := by
  rcases hq.eq_or_lt with h | h
  · exact ⟨0, le_rfl, by norm_num, by linarith only [hl, h, hu]⟩
  refine ⟨9 * L / (2 * q), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  · field_simp

private theorem axis_sqrt_scale {B L t : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ht : 0 < t) :
    (Real.sqrt (B / 7) + Real.sqrt L) ^ 2 / t =
      (Real.sqrt (B / t / 7) + Real.sqrt (L / t)) ^ 2 := by
  rw [div_right_comm B t, Real.sqrt_div (by positivity : 0 ≤ B / 7), Real.sqrt_div hL,
    ← add_div, div_pow, Real.sq_sqrt ht.le]

/-- The last two bounds of (AX1), in any unit direction. The direction
parameter is chosen before the loss parameter `δ`. -/
theorem self_axis_products {k : ℕ} {u : 𝔼 6 → 𝔼 k} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    let D := sixHarmonics u x
    let g := fun ξ : 𝔼 6 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    let L := ∑ α, ‖dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α))‖ ^ 2
    ∃ ω₂ : ℝ, 0 ≤ ω₂ ∧ ω₂ ≤ 6 / 7 ∧ L = 2 / 9 * ω₂ * degreeMass u 2 ∧
      degreeMass g 1 / D.t ≤ (Real.sqrt (D.eStar / 7) + Real.sqrt (2 / 9 * ω₂ * D.q 2)) ^ 2 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (1 - δ) * ((9 + 14 * ω₂) / 99) * D.q 2 - (1 / δ - 1) * (32 / 143) * D.U ≤
          degreeMass g 3 / D.t := by
  intro D g L
  have ht0 : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hL, h₁⟩ := self_axis_linear hu hb
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ω₂, hw, hw', he⟩ := axis_weight hL0 (degreeMass_nonneg u 2) hL
  have hq : D.q 2 = degreeMass u 2 / D.t := sixHarmonics_q (by norm_num)
  refine ⟨ω₂, hw, hw', he, ?_, ?_⟩
  · refine (div_le_div_of_nonneg_right h₁ ht0.le).trans_eq ?_
    rw [axis_sqrt_scale (sq_nonneg _) hL0 ht0, hq, he, mul_div_assoc (2 / 9 * ω₂)]
    rfl
  intro δ hδ hδ'
  have h4 : degreeMass u 4 / D.t ≤ D.U := by
    have hs : Summable fun i : ℕ => D.q (2 * i + 4) :=
      (self_spectral_parseval (x := x) hu ht).1.summable.comp_injective
        (i := fun i : ℕ => 2 * i + 4) (fun _ _ h => by simpa using h)
    have hq4 : D.q 4 = degreeMass u 4 / D.t := sixHarmonics_q (by norm_num)
    rw [← hq4]
    refine le_hasSum hs.hasSum 0 fun i _ => ?_
    simp only [D, sixHarmonics, ite_eq_right (show 2 * i + 4 ≠ 1 by omega)]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have h₃ := div_le_div_of_nonneg_right (self_axis_cubic hu hb hδ hδ') ht0.le
  have hp : 0 ≤ 1 / δ - 1 := sub_nonneg.mpr ((one_le_div hδ).mpr hδ'.le)
  rw [sub_div] at h₃
  change (1 - δ) * ((degreeMass u 2 + 7 * L) / 11) / D.t -
      (1 / δ - 1) * (32 / 143) * degreeMass u 4 / D.t ≤ _ at h₃
  rw [he] at h₃
  rw [hq]
  linear_combination h₃ + (1 / δ - 1) * (32 / 143) * h4

end HarmonicMap
