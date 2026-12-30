module

public import HarmonicMap.SixSphere.SelfG12Slice
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import HarmonicMap.SixSphere.DegreeSums

/-!
# The localized quadratic moment in (J10)

III.1.23, `main.tex` lines 9713–9714. On the first six axes each
deviation from the mean is bounded in absolute value by .587.
Apply this bound to the same slices that give the angle in (Q).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- Upper bound for the centered moment of the degree-two component. -/
theorem self_g_fifteen_slice {u : 𝔼 → 𝔼}
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    (∫ ξ, ζ ξ * ‖harmonicPart u 2 ξ‖ ^ 2 ∂μ) / D.t ≤
      0.587 / 0.563 * (4 / 11 * D.θ * D.q 2) := by
  intro y r ζ D
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  let a := fun i : Fin 6 => x i.castSucc - y
  have ha : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [a, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hsum]
  have hra (i : Fin 6) : r i.castSucc = a i := ite_eq_right (Fin.castSucc_lt_last i).ne
  have hr : ∑ i, -r i = 0 := by
    rw [sum_neg_distrib, Fin.sum_univ_castSucc]
    simp only [hra, ha, show r (Fin.last 6) = 0 from ite_eq_left rfl, add_zero, neg_zero]
  have ha' : ∑ i, a i ^ 2 = 7 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) :=
    (self_ea_split hsum (hl.trans (by norm_num))).1
  have hb (i) : -r i ≤ 0.587 / 0.563 * x i := by
    induction i using Fin.lastCases with
    | last =>
      rw [show r (Fin.last 6) = 0 from ite_eq_left rfl, neg_zero]
      exact mul_nonneg (by norm_num) (hx _)
    | cast i =>
      have hmin := h₆.trans (hF.antitone (show i.castSucc ≤ (5 : Fin 7) from
        Nat.le_of_lt_succ i.isLt))
      have hsq := (self_g_eight_moments ha ha').2.2 i
      rw [hra]
      linarith only [hsq, hv, hmin, sq_nonneg (a i + 0.587)]
  obtain ⟨ω, hω, -, -, hθ, -, -, hw, -⟩ := self_quadratic_projection hF hs ht
  have hζ := self_polarized_slice (x := x) (e := e) (ω := ω) ht (j := 2) le_rfl
    (by norm_num; exact hw) hr
  have hq : 0 ≤ D.q 2 := div_nonneg (degreeMass_nonneg u 2) (sub_pos.mpr ht).le
  have hω' : (∑ i, -r i * ω i) ≤ 0.587 / 0.563 * D.θ := by
    rw [show D.θ = _ from hθ, Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i) (hω i)
  refine hζ.trans_le ?_
  push_cast
  unfold D at hq hω' ⊢
  linarith only [mul_le_mul_of_nonneg_left hω' hq]

end HarmonicMap
