module

public import HarmonicMap.SixSphere.SelfCenteredWeighted
public import HarmonicMap.SixSphere.SelfCenteredDiagonal
public import HarmonicMap.SixSphere.SelfCenteredZero
public import HarmonicMap.SixSphere.SelfCenteredPayment
import HarmonicMap.SixSphere.SelfSpectral
import HarmonicMap.SixSphere.EvenSums

/-!
# The cost of the adverse quadratic weight

III.1.14, `main.tex` lines 7963–7981. Charge the mean, degree two and
the high even part separately, including the two adjacent pairings.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- Cost of the negative weight after absorbing the degree two to four pairing. -/
theorem self_centered_negative {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) {W : Fin 7 → ℝ} (hW : ∑ i, W i ≤ 0.102)
    (hw : ∀ i, 0 ≤ W i) (hwx : ∀ i, W i ≤ 0.026 * x i) (hw' : ∀ i, W i ≤ 0.0492) :
    let D := sixHarmonics u x
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    12.18 * (∫ ξ, F ξ * ‖evenPart u ξ‖ ^ 2 ∂μ) ≤
      D.t * (0.178 * D.eStar + (0.148 + 0.116 * D.θ) * D.q 2 + 1.25 * D.U +
        0.261 * √(D.eStar * D.q 2)) := by
  intro D F
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : 0 ≤ D.q 2 := by
    rw [sixHarmonics_q (by norm_num : 2 ≠ 1)]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have h4 : degreeMass u 4 / D.t ≤ D.U := by
    have hsum : Summable fun i : ℕ => D.q (2 * i + 4) :=
      (self_spectral_parseval (x := x) hu ht).1.summable.comp_injective
        (i := fun i : ℕ => 2 * i + 4) (fun _ _ h => by simpa using h)
    have hq4 : D.q 4 = degreeMass u 4 / D.t := sixHarmonics_q (by norm_num)
    rw [← hq4]
    refine le_hasSum hsum.hasSum 0 fun i _ => ?_
    simp only [D, sixHarmonics, ite_eq_right (show 2 * i + 4 ≠ 1 by omega)]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have hU := (div_nonneg (degreeMass_nonneg u 4) ht0.le).trans h4
  have h₀ : degreeMass u 0 = D.t * D.eStar :=
    (degreeMass_sums hu).2.2.1.trans (mul_div_cancel₀ _ ht0.ne').symm
  have h₂ : degreeMass u 2 = D.t * D.q 2 := by
    rw [sixHarmonics_q (by norm_num : 2 ≠ 1)]
    exact (mul_div_cancel₀ _ ht0.ne').symm
  have h₄ : degreeMass u 4 ≤ D.t * D.U :=
    ((div_le_iff₀ ht0).mp h4).trans_eq (mul_comm _ _)
  obtain ⟨hmean, hm⟩ := self_centered_zero u e hW hw hw'
  have hd := self_centered_diagonal hF hs ht hW hwx
  have hc := self_centered_cross u e hw hw'
  have hc' := hc.trans (mul_le_mul_of_nonneg_left h₄
    (mul_nonneg (by norm_num) (degreeMass_nonneg u 2)))
  dsimp only at hd
  rw [h₀, h₂] at hm
  rw [h₂] at hc' hd
  rw [h₀] at hmean
  have hp := self_centered_payment (θ := D.θ) ht0 he hq hU hm hc'
  have hband := self_centered_weighted hu e hw'
  dsimp only at hband
  have hhigh : (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - degreeMass u 0 - degreeMass u 2 = D.t * D.U := by
    rw [(degreeMass_sums hu).2.2.1]
    exact (reducedScalar_relations hu x hs ht).2.1.symm
  rw [hhigh] at hband
  unfold F
  linarith only [hband, hp, hmean, hd]

end HarmonicMap
