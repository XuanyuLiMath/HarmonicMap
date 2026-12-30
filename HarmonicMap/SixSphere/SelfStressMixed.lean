module

public import HarmonicMap.SixSphere.SelfStressDiagonal
public import HarmonicMap.SixSphere.SelfStressMeanGain
import HarmonicMap.SixSphere.EvenSums

/-!
# Combining the diagonal and mean stress gains

III.1.16, `main.tex` lines 8243–8261 and 8330–8341. Use 3.28 and
3.68 of the mean coefficient on the mixed terms from the diagonal
cost and the projected mean. The variance is handled separately.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem stress_mixed_cost {e q u Zq Ze A B Cq Cu Mz ZQ ZE ZU : ℝ}
    (he : 0 ≤ e) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hrow : (Zq = 0.080 ∧ Ze = 0.153 ∧ A = 0.051 ∧ B = 0.117 ∧ Cq = 0.012 ∧ Cu = 0.15 ∧
         Mz = 1.406 ∧ ZQ = 0.269 ∧ ZE = 3.484 ∧ ZU = 0.327) ∨
        (Zq = 0.077 ∧ Ze = 0.164 ∧ A = 0.028 ∧ B = 0.065 ∧ Cq = 0.007 ∧ Cu = 0.082 ∧
         Mz = 1.108 ∧ ZQ = 0.178 ∧ ZE = 3.872 ∧ ZU = 0.176)) :
    (Zq + Cq) * q + (Ze + A) * e + B * √(e * q) + Cu * u + Mz * √(e * (q + u)) ≤
      ZQ * q + ZE * e + ZU * u := by
  have h : √(e * q) ≤ √(e * (q + u)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) he)
  rw [Real.sqrt_mul he, Real.sqrt_mul he] at h ⊢
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · linarith only [h, Real.sq_sqrt he, Real.sq_sqrt (add_nonneg hq hu),
      sq_nonneg (6.56 * √e - 1.523 * √(q + u)), add_nonneg hq hu]
  · linarith only [h, Real.sq_sqrt he, Real.sq_sqrt (add_nonneg hq hu),
      sq_nonneg (7.36 * √e - 1.173 * √(q + u)), add_nonneg hq hu]

/-- Diagonal costs including the mixed mean contribution, before division by t. -/
theorem self_stress_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0.932 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {β τ l M Zt Zd Zc Zm ZQ ZE ZU : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ ZQ = 0.269 ∧ ZE = 3.484 ∧ ZU = 0.327) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ ZQ = 0.178 ∧ ZE = 3.872 ∧ ZU = 0.176))
    (hl : ∀ i, l ≤ x i) (hT : correctionMass τ x ≤ M) :
    let D := sixHarmonics u x
    let U := sevenTest τ x
    let k : ℝ := 14 / 9
    let R := 13.5 * (1 + k) / 7
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let L := fun i => x i * U.p i
    let N := fun i => x i * U.p i ^ 2
    let S := ∑ i, L i
    let T := correctionMass τ x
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
    D.s * (13 * β * τ * spread x - (Zt * T + Zd * spread x)) +
      D.t * (7 * β * τ * (1 - D.deltaPhi) - (Zc + Zm * T + ZQ * D.q 2
        + ZE * D.eStar + ZU * D.U)) ≤ β * (ZA + MZ / D.s) := by
  intro D U k R d₀ L N S T Y G W I ZA v MZ
  obtain ⟨Zq, Ze, A, B, Cq, Cu, Mz, hdiag, hmean, hmix⟩ :
      ∃ Zq Ze A B Cq Cu Mz : ℝ,
      ((β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ Zq = 0.080 ∧ Ze = 0.153 ∧ A = 0.051 ∧ B = 0.117 ∧
         Cq = 0.012 ∧ Cu = 0.15) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ Zq = 0.077 ∧ Ze = 0.164 ∧ A = 0.028 ∧ B = 0.065 ∧
         Cq = 0.007 ∧ Cu = 0.082)) ∧
      ((β = 0.425 ∧ M = 0.0076 ∧ Mz = 1.406) ∨
        (β = 0.48 ∧ M = 0.0037 ∧ Mz = 1.108)) ∧
      ((Zq = 0.080 ∧ Ze = 0.153 ∧ A = 0.051 ∧ B = 0.117 ∧ Cq = 0.012 ∧ Cu = 0.15 ∧
         Mz = 1.406 ∧ ZQ = 0.269 ∧ ZE = 3.484 ∧ ZU = 0.327) ∨
        (Zq = 0.077 ∧ Ze = 0.164 ∧ A = 0.028 ∧ B = 0.065 ∧ Cq = 0.007 ∧ Cu = 0.082 ∧
         Mz = 1.108 ∧ ZQ = 0.178 ∧ ZE = 3.872 ∧ ZU = 0.176)) := by
    rcases hrow with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨0.080, 0.153, 0.051, 0.117, 0.012, 0.15, 1.406, ?_, ?_, ?_⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨0.077, 0.164, 0.028, 0.065, 0.007, 0.082, 1.108, ?_, ?_, ?_⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs0 ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hx (i) : 0 < x i := by
    rcases hrow with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> linarith only [hl i]
  have hS : S = 0 := (self_stress_moments hx (frame_weights hF hs0).2.2 τ).2.1
  have hD : D.s * (13 * β * τ * spread x - (Zt * T + Zd * spread x)) +
      D.t * (7 * β * τ * (1 - D.deltaPhi) - (Zc + Zm * T + (Zq + Cq) * D.q 2
        + (Ze + A) * D.eStar + B * √(D.eStar * D.q 2) + Cu * D.U)) ≤ β * ZA :=
    self_stress_diagonal hu hharm hF hs0 ht hA hdiag hl hT
  have hZ : D.t * (-Mz * √(D.eStar * (D.q 2 + D.U))) ≤ β * MZ / D.s :=
    self_stress_mean_gain hu hF hs ht U hS hmean hT
  rw [mul_div_assoc] at hZ
  linarith only [hD, hZ,
    mul_le_mul_of_nonneg_left (stress_mixed_cost he (hq 2) hU hmix) ht0.le]

end HarmonicMap
