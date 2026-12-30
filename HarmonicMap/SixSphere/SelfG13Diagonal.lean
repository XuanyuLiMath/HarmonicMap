module

public import HarmonicMap.SixSphere.SelfStressQuadratic
public import HarmonicMap.SixSphere.SelfZCurrent
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SpreadBasic

/-!
# Diagonal stress costs for the improved least-axis estimate

III.1.21, `main.tex` lines 9281–9287. The quadratic column estimate
from III.1.16 is homogeneous in the correction. Scale its mass by
.95 to use row I, then recover the new axis costs by dividing by .95.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_thirteen_diagonal_cost {s t d q e T X : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hT : 0 ≤ T) (hT' : T ≤ 0.008) (hX : 0.10 ≤ X)
    (hr : 1 - s ≤ t * (1 / 18 + 5 * q / 9 + 4 * e / 3)) :
    let H : ℝ := 49 / 9
    0.425 * (6 * 0.030 * (1 - X) * (1 - s) +
      (5.5 + 5 * (1 - s) + H * (1 / 7 + t / 2)
        + 2 * t * (7 * q + 4 * (1 + 6 * e) / 9 - 32 * q / 9)) * T
      + (5 + 5 * H - 2) * s / 7 * (7 * 0.030 ^ 2 * d)) ≤
      s * (2.669 * T + 0.01157 * d) + t * (0.004 + 1.803 * T + 0.085 * q + 0.163 * e) := by
  intro H
  have hxl := mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hs')
  have hrt := mul_le_mul_of_nonneg_right hr hT
  have hqT := mul_le_mul_of_nonneg_left hT' (mul_nonneg ht hq)
  have heT := mul_le_mul_of_nonneg_left hT' (mul_nonneg ht he)
  unfold H
  linarith only [hxl, hr, hrt, hqT, heT, ht, mul_nonneg hs hd, mul_nonneg hs hT,
    mul_nonneg ht hT, mul_nonneg ht hq, mul_nonneg ht he]

private theorem g_thirteen_quadratic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hx : ∀ i, 0 < x i) (hT : correctionMass 0.030 x ≤ 0.008) :
    let D := sixHarmonics u x
    let N := fun i => x i * (sevenTest 0.030 x).p i ^ 2
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    let H : ℝ := 49 / 9
    let a := 5.5 + 5 * (1 - D.s) + H * (1 / 7 + D.t / 2)
      + 2 * D.t * (7 * D.q 2 + 4 * (1 + 6 * D.eStar) / 9 - 32 * D.q 2 / 9)
    let b := (5 + 5 * H - 2) * D.s / 7
    0.425 * ((∑ i, N i * (5.5 + 5 * Y i + H * G i)) + 2 * ∑ i, N i * J i) ≤
      0.425 * (a * correctionMass 0.030 x + b * (7 * 0.030 ^ 2 * spread x)) +
      D.t * (0.054 * D.eStar + 0.124 * √(D.eStar * D.q 2) + 0.013 * D.q 2 + 0.158 * D.U) := by
  intro D N Y G J H a b
  let τ : ℝ := 0.030 * √0.95
  have hτ : τ ^ 2 = 0.95 * 0.030 ^ 2 := by
    unfold τ
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have hn (i) : x i * (sevenTest τ x).p i ^ 2 = 0.95 * N i := by
    simp only [N, sevenTest, mul_pow, hτ]
    ring
  have hsum (Q : Fin 7 → ℝ) :
      (∑ i, x i * (sevenTest τ x).p i ^ 2 * Q i) = 0.95 * ∑ i, N i * Q i := by
    simp only [hn, mul_assoc (0.95 : ℝ), Finset.mul_sum]
  have hmass : correctionMass τ x = 0.95 * correctionMass 0.030 x := by
    change (∑ i, x i * (sevenTest τ x).p i ^ 2) = 0.95 * ∑ i, N i
    simp only [hn, Finset.mul_sum]
  have h := self_stress_quadratic hu hharm hF hs ht hA hx
    (τ := τ) (β := 0.425) (M := 0.0076) (A := 0.051) (B := 0.117) (Cq := 0.012) (Cu := 0.15)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by linarith only [hT, hmass])
  dsimp only at h
  rw [hsum, hsum, hmass, hτ] at h
  have ht0 : 0 ≤ D.t := (sub_pos.mpr ht).le
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  unfold a b H Y G J
  linarith only [h, mul_nonneg ht0 he, mul_nonneg ht0 (hq 2), mul_nonneg ht0 hU,
    mul_nonneg ht0 (Real.sqrt_nonneg (D.eStar * D.q 2))]

/-- Row I with least axis at least .10 and correction mass at most .008,
including the current and the two projected axis products. -/
theorem self_g_thirteen_diagonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hl : ∀ i, 0.10 ≤ x i) (hT : correctionMass 0.030 x ≤ 0.008) :
    let D := sixHarmonics u x
    let U := sevenTest 0.030 x
    let k : ℝ := 14 / 9
    let R := 13.5 * (1 + k) / 7
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let L := fun i => x i * U.p i
    let N := fun i => x i * U.p i ^ 2
    let S := ∑ i, L i
    let T := correctionMass 0.030 x
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let W := corrMap u e U
    let I := ∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.60 * (5.5 + 5 * Y i) + 1.4 * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + 49 / 9 * G i)) - 2 * I +
      R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    D.s * (13 * 0.425 * 0.030 * spread x - (2.669 * T + 0.01157 * spread x)) +
      D.t * (7 * 0.425 * 0.030 * (1 - D.deltaPhi) - (0.004 + 1.803 * T + 0.098 * D.q 2
        + 0.217 * D.eStar + 0.124 * √(D.eStar * D.q 2) + 0.158 * D.U)) ≤ 0.425 * ZA := by
  intro D U k R d₀ L N S T Y G W I ZA
  have hx (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hl i)
  have hS : S = 0 := (self_stress_moments hx (frame_weights hF hs).2.2 0.030).2.1
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  obtain ⟨hdeg, -, -, hq, ho⟩ := even_degree_identity (x := x) hu hs ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hr : 1 - D.s ≤ D.t * (1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3) := by
    have heven : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4) :=
      tsum_nonneg fun i => mul_nonneg
        (sub_nonneg.mpr (le_trans (by norm_num) (sphericalEigenvalue_six_ge (by omega)))) (hq _)
    have h : D.w / D.z ≤ 1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3 := by
      unfold D at heven ⊢
      linarith only [hdeg, ho, heven]
    have hw : 1 - D.s = D.t * (D.w / D.z) := by
      change 1 - D.s = D.t * ((1 - D.s) / D.s / (D.t / D.s))
      field_simp
    exact hw.trans_le (mul_le_mul_of_nonneg_left h ht0.le)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
  have hcost := g_thirteen_diagonal_cost hs0.le hs1 ht0.le (spread_nonneg x)
    (hq 2) he hT0 hT (hl 6) hr
  have hlin := self_stress_linear hu hharm hF hs ht hA hx (by norm_num : (0 : ℝ) ≤ 0.030)
  have hquad := g_thirteen_quadratic hu hharm hF hs ht hA hx hT
  let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
    harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
  have hcur : I ≤ D.s * S ^ 2 / 7 + ∑ i, N i * J i := self_z_current hu hF hs hA U
  rw [hS, zero_pow (by decide), mul_zero, zero_div, zero_add] at hcur
  unfold ZA
  rw [hS, mul_zero, zero_pow (by decide), mul_zero, zero_div, add_zero]
  dsimp only at hcost hlin hquad
  unfold J N U at hcur
  unfold L N U T Y G
  unfold D T at hcost
  unfold D
  linarith only [hlin, hquad, hcost, hcur]

end HarmonicMap
