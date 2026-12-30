module

public import HarmonicMap.SixSphere.SelfStressQuadratic
public import HarmonicMap.SixSphere.SelfStressDiagonalCost
public import HarmonicMap.SixSphere.SelfZCurrent
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SpreadBasic

/-!
# The stress term and diagonal costs

III.1.16, `main.tex` lines 8202–8261. Combine the gain from
the conformal stress identity with all three diagonal costs.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The two full stress trials, before accounting for exterior products. -/
theorem self_stress_diagonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {β τ l M Zt Zd Zc Zm Zq Ze A B Cq Cu : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ Zq = 0.080 ∧ Ze = 0.153 ∧ A = 0.051 ∧ B = 0.117 ∧
         Cq = 0.012 ∧ Cu = 0.15) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ Zq = 0.077 ∧ Ze = 0.164 ∧ A = 0.028 ∧ B = 0.065 ∧
         Cq = 0.007 ∧ Cu = 0.082))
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
    D.s * (13 * β * τ * spread x - (Zt * T + Zd * spread x)) +
      D.t * (7 * β * τ * (1 - D.deltaPhi) - (Zc + Zm * T + (Zq + Cq) * D.q 2
        + (Ze + A) * D.eStar + B * √(D.eStar * D.q 2) + Cu * D.U)) ≤ β * ZA := by
  intro D U k R d₀ L N S T Y G W I ZA
  have hax : (β = 0.425 ∧ M = 0.0076 ∧ A = 0.051 ∧ B = 0.117 ∧ Cq = 0.012 ∧ Cu = 0.15) ∨
        (β = 0.48 ∧ M = 0.0037 ∧ A = 0.028 ∧ B = 0.065 ∧ Cq = 0.007 ∧ Cu = 0.082) := by
    rcases hrow with ⟨rfl, -, -, rfl, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, -, -, rfl, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hr : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ Zq = 0.080 ∧ Ze = 0.153) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ Zq = 0.077 ∧ Ze = 0.164) := by
    rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, -, -⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, -, -⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hβ, hτ, hl'⟩ : 0 ≤ β ∧ 0 ≤ τ ∧ 0 < l := by
    rcases hr with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> norm_num
  have hx (i) := hl'.trans_le (hl i)
  have hS : S = 0 := (self_stress_moments hx (frame_weights hF hs).2.2 τ).2.1
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  obtain ⟨hdeg, -, -, hq, ho⟩ := even_degree_identity (x := x) hu hs ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hr' : 1 - D.s ≤ D.t * (1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3) := by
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
  have hcost := self_stress_diagonal_cost hs0.le hs1 ht0.le (spread_nonneg x)
    (hq 2) he hT0 hT (hl 6) hr' hr
  have hlin := self_stress_linear hu hharm hF hs ht hA hx hτ
  have hquad := self_stress_quadratic hu hharm hF hs ht hA hx hax hT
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
  linarith only [mul_le_mul_of_nonneg_left hlin hβ, hquad, hcost,
    mul_le_mul_of_nonneg_left hcur hβ]

end HarmonicMap
