module

public import HarmonicMap.SixSphere.SelfG13Diagonal
public import HarmonicMap.SixSphere.SelfG13MeanGain
import HarmonicMap.SixSphere.EvenSums

/-!
# Mixed stress costs for the improved least-axis estimate

III.1.21, `main.tex` lines 9281–9308. Combine the mixed axis term
and projected mean contribution using 3.28 of the mean coefficient
and .188 times the remaining even mass.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_thirteen_mixed_cost {e q u : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    0.124 * √(e * q) + 1.442 * √(e * (q + u)) ≤ 3.28 * e + 0.188 * (q + u) := by
  have h : √(e * q) ≤ √(e * (q + u)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) he)
  rw [Real.sqrt_mul he, Real.sqrt_mul he] at h ⊢
  linarith only [h, Real.sq_sqrt he, Real.sq_sqrt (add_nonneg hq hu),
    sq_nonneg (6.56 * √e - 1.566 * √(q + u)), add_nonneg hq hu]

/-- The diagonal and mean stress terms at least axis .10, before dividing by `t`. -/
theorem self_g_thirteen_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0.932 < firstHarmonicMass u)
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
    let v := sphereAverage u
    let MZ := 2 * 1.55 * (37.5 * R * D.s * S * D.B / (13.5 - 4 * D.t) -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    D.s * (13 * 0.425 * 0.030 * spread x - (2.669 * T + 0.01157 * spread x)) +
      D.t * (7 * 0.425 * 0.030 * (1 - D.deltaPhi) - (0.004 + 1.803 * T + 0.286 * D.q 2
        + 3.497 * D.eStar + 0.346 * D.U)) ≤ 0.425 * (ZA + MZ / D.s) := by
  intro D U k R d₀ L N S T Y G W I ZA v MZ
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs0 ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hx (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hl i)
  have hS : S = 0 := (self_stress_moments hx (frame_weights hF hs0).2.2 0.030).2.1
  have hD : D.s * (13 * 0.425 * 0.030 * spread x - (2.669 * T + 0.01157 * spread x)) +
      D.t * (7 * 0.425 * 0.030 * (1 - D.deltaPhi) - (0.004 + 1.803 * T + 0.098 * D.q 2
        + 0.217 * D.eStar + 0.124 * √(D.eStar * D.q 2) + 0.158 * D.U)) ≤ 0.425 * ZA :=
    self_g_thirteen_diagonal hu hharm hF hs0 ht hA hl hT
  have hZ : D.t * (-1.442 * √(D.eStar * (D.q 2 + D.U))) ≤ 0.425 * MZ / D.s :=
    self_g_thirteen_mean_gain hu hF hs ht U hS hT
  rw [mul_div_assoc] at hZ
  linarith only [hD, hZ,
    mul_le_mul_of_nonneg_left (g_thirteen_mixed_cost he (hq 2) hU) ht0.le]

end HarmonicMap
