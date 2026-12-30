module

public import HarmonicMap.SixSphere.SelfStressJW
import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.SpreadBasic

/-!
# The rounded odd gains in the stress comparisons

III.1.16, `main.tex` lines 8431–8457. Round the first and second
moment coefficients in (JW) downwards. The inequality remains valid
at zero spread because neither moment requires division by the spread.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The lower bounds from the two stress rows after summing (JW). -/
theorem self_stress_odd {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {β τ C₀ g₁ g₂ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ C₀ = 0.080 ∧ g₁ = 0.01452 ∧ g₂ = 0.821 ∧
              spread x ≤ 0.25 ∧ ∀ i, 0.16 ≤ x i ∧ x i ≤ 1.89) ∨
            (β = 0.48 ∧ τ = 0.0475 ∧ C₀ = 0.113 ∧ g₁ = 0.0324 ∧ g₂ = 0.954 ∧
              spread x ≤ 0.08 ∧ ∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693)) :
    firstHarmonicMass u * (C₀ * (spread x * pairRatio x) + g₁ * spread x
        + g₂ * correctionMass τ x) ≤
      26.25 * β * oddReserve u e (sevenTest τ x) +
        0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  have hT : 0 ≤ correctionMass τ x :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((frame_weights hF hs).1 i) (sq_nonneg _)
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, hd, hx⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hd, hx⟩
  · refine le_trans ?_ (self_stress_jw hu hF hs (β := 0.425) (τ := 0.030) (X := 1.89)
      (C₀ := 0.080) (C₁ := 0.350) (C₂ := 1.438)
      (.inl ⟨rfl, rfl, rfl, hd, fun i => (hx i).1, rfl, rfl, rfl⟩) fun i => (hx i).2)
    apply mul_le_mul_of_nonneg_left _ hs.le
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (spread_nonneg x)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hT
  · refine le_trans ?_ (self_stress_jw hu hF hs (β := 0.48) (τ := 0.0475) (X := 1.693)
      (C₀ := 0.113) (C₁ := 0.46) (C₂ := 1.67)
      (.inr ⟨rfl, rfl, rfl, hd, fun i => (hx i).1, rfl, rfl, rfl⟩) fun i => (hx i).2)
    apply mul_le_mul_of_nonneg_left _ hs.le
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (spread_nonneg x)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hT

end HarmonicMap
