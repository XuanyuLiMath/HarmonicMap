module

public import HarmonicMap.SixSphere.ReductionInputs
public import HarmonicMap.SixSphere.ReductionCoeffs
public import HarmonicMap.SixSphere.ReductionScalar
public import HarmonicMap.SixSphere.AngularInverse
public import HarmonicMap.SixSphere.LengthMoments

/-!
# The variance in the first reductions

`main.tex` lines 1751–1757: with the test (E.10) the radius `r_φ` lies in the range of (E.V), so the
variance of `(φ - r_φ)²` is at most `.018 d`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- The variance of `(φ - r_φ)²` for the reduced test is at most `.018 d`
(`main.tex` lines 1707-1718 and appendix II.C). -/
theorem reductionTest_variance (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (h1 : (sixScalars u x).InitialBounds) {β σ C : ℝ} (hβ : β = 3 / 10 ∨ β = 2 / 5) :
    lengthVariance x (reductionTest β σ C (sixHarmonics u x)).rφ ≤ 0.018 * spread x := by
  have hs : 0 < firstHarmonicMass u :=
    lt_trans (by norm_num) (show 0.759 < firstHarmonicMass u from h1.s_gt)
  have ht : 6 < linkEnergy u := by
    have h := show (0 : ℝ) < linkEnergy u - 6 from h1.t_pos; linarith
  have hsqrt : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  have hXle : ∀ i, x i ≤ 2.6 := fun i => le_trans (hF.antitone (Fin.zero_le i))
    (show x 0 ≤ 2.6 from h1.X_lt.le)
  have hdle : spread x ≤ 1.35 := h1.spread_lt.le
  have hμ := lengthMean_bounds hx hXle hsum
  have hang := (angular_inverse_estimates hu hharm hF hs ht hdle).1
  -- `α = lengthWeight s x / √s`, with `1/μ ≤ α ≤ 1.1402`
  have hα0 : 1 / lengthMean x
      ≤ lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) := by
    rw [div_le_div_iff₀ hμ.1 hsqrt, one_mul]
    have := hang.1
    rw [div_le_iff₀ hμ.1] at this
    linarith [this]
  have hwub : lengthWeight (firstHarmonicMass u) x ≤ 1.1402 * √(firstHarmonicMass u) := by
    refine le_trans hang.2 ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hsqrt.le
    calc √(1 + 2 * spread x / 9) ≤ √(1.1402 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hdle])
      _ = 1.1402 := Real.sqrt_sq (by norm_num)
  have hα1 : lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) ≤ 1.1402 := by
    rw [div_le_iff₀ hsqrt]; linarith [hwub]
  -- `r_φ` in the form of the reciprocal-weight bound
  obtain ⟨hG, -, -, hLc, hW, -, -, -, -, -, -⟩ :=
    reductionTest_constants β σ C (sixHarmonics u x) hβpos
  have hrφ : (reductionTest β σ C (sixHarmonics u x)).rφ
      = (28 * (0.36 + 1.06125 * β) * lengthMean x
          + 58.125 * β * (lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u)))
        / (2 * (11.16 + 32.73 * β)) := by
    simp only [Comparison.rφ, hG, hLc, hW,
      show (reductionTest β σ C (sixHarmonics u x)).D.x = x from rfl,
      show (reductionTest β σ C (sixHarmonics u x)).D.s = firstHarmonicMass u from rfl]
    ring
  obtain ⟨hlo, hhi⟩ := reduced_rphi_bounds hβ hμ.1 hμ.2 hα0 hα1
  exact (lengthVariance_le hx hsum hXle hdle).1 _ (hrφ ▸ hlo) (hrφ ▸ hhi)

end HarmonicMap
