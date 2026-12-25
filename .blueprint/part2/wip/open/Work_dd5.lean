module

public import P2.Work_dd4b
public import P2.BandOperator
public import P2.ThirdHarmonicScalar
public import P2.Work_C9

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- D5. The fourth-moment cubic test, specialised to the link. -/
theorem cubic_test_le (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {B : Fin 7 → Fin 7 → ℝ} (hB : ∀ i, B i i = 0) (δ : Fin 7 → ℝ) :
    2 * ((∑ i, ∑ j, (x i + 2 * x j) * B i j * cubicEntry u e i j)
          + ∑ i, x i * δ i * cubicEntry u e i i)
        - 2 / 63 * firstHarmonicMass u * ((∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2)
          + ∑ i, x i ^ 2 * δ i ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2 := by
  obtain ⟨β, hβmem, hβae, hβnorm, hβgram⟩ := exists_quadratic_classes e
  exact cubic_test_abstract (sphericalHarmonic 6 2) (fun i => sphereMul 6 (e i))
    (fun α => harmonicProj 6 3 (fun ξ => u ξ α)) hs.le (frame_weights hF hs).1
    hF.inner_firstHarmonic hβmem
    (fun i j => cubic_entry_eq1 hu.contDiffOn i j
      (by filter_upwards [hβae j j] with ξ h; simpa using h))
    (fun i a => cubic_entry_eq2 hu.contDiffOn i a (hβae i a)) hβnorm hβgram hB δ

/-- D6. The square-completion bound (`(E.TC)` in general row form). -/
theorem cubic_square_completion (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    3.96 * ∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j
        - 0.396 / 63 * firstHarmonicMass u * rowCost x F l
      ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) := by
  obtain ⟨B, δ, hB, h1, h2⟩ :=
    exists_row_choice (frame_weights hF hs).1 (fun i => cubic_entry_sum_zero hu.contDiffOn i) F l
  have hD5 := cubic_test_le hu hF hs hB δ
  have hC9 := cubicMass_eq hF hs
  obtain ⟨S, hS⟩ : ∃ S : ℝ, (∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2) = S := ⟨_, rfl⟩
  rw [hS] at hD5 hC9
  rw [h1, h2] at hD5
  nlinarith [hD5, hC9]

end HarmonicMap
