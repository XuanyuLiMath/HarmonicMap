module

public import HarmonicMap.SixSphere.CoreIntegrals
public import HarmonicMap.SixSphere.TestSlopes

/-!
# Paying for the degree-one projection

III.1.7, `main.tex` lines 5989–6002 and 6023–6038. Complete the square
in the slope of the mean before summing the seven directions.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem self_fc_square {β T K Df c L D : ℝ}
    (ha : 0 < β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D) (f p : ℝ) :
    let A := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D
    let C := β * T * K / Df + D
    let F := 26.25 * L + D - β * K ^ 2 / Df + C ^ 2 / A
    0 ≤ β / Df * (T * f + K * p) ^ 2 - (31.25 * β * c ^ 2 + 35 * L) * f ^ 2
      - D * (p ^ 2 - 2 * (f * p) + f ^ 2) + (F - 26.25 * L) * p ^ 2 := by
  intro A C F
  have hA : 0 < A := ha
  have hs : 0 ≤ A * f ^ 2 + 2 * C * (f * p) + C ^ 2 / A * p ^ 2 := by
    have h : A * f ^ 2 + 2 * C * (f * p) + C ^ 2 / A * p ^ 2 = (A * f + C * p) ^ 2 / A := by
      field_simp
      ring
    rw [h]
    positivity
  dsimp only [F]
  generalize C ^ 2 / A = z at hs ⊢
  dsimp only [C, A] at hs
  linear_combination hs

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- **(FC)**. The optimized linear gain pays the two mean terms, the lowered
quadratic mass and the first-harmonic contraction up to the coefficient `DF`. -/
theorem self_first_projection_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {β T K Df c L D : ℝ}
    (ha : 0 < β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D) :
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := T • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let A := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D
    let DF := 26.25 * L + D - β * K ^ 2 / Df + (β * T * K / Df + D) ^ 2 / A
    0 ≤ β * (‖w‖ ^ 2 / (7 * Df))
      - (31.25 * β * c ^ 2 + 35 * L) * (∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ)
      - D * loweredMass u 2 + (DF - 26.25 * L) * firstHarmonicMass (evenContraction u) := by
  intro V v w A DF
  let e := EuclideanSpace.basisFun (Fin 7) ℝ
  let f := fun i => (⟪V (e i), v⟫ : ℝ)
  let p := fun i => firstHarmonic (evenContraction u) (e i)
  have hw : ‖w‖ ^ 2 = ∑ i, (T * f i + K * p i) ^ 2 := by
    rw [← e.sum_sq_inner_right w]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      f, p]
  have he := firstHarmonicMass_evenContraction hu e
  obtain ⟨hf, hfp, -⟩ := slope_pairings hu e 0
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    self_fc_square (K := K) ha (f i) (p i)
  change 0 ≤ ∑ i, (β / Df * (T * f i + K * p i) ^ 2
    - (31.25 * β * c ^ 2 + 35 * L) * f i ^ 2 - D * (p i ^ 2 - 2 * (f i * p i) + f i ^ 2)
    + (DF - 26.25 * L) * p i ^ 2) at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  erw [hw, loweredMass_two_eq hu, he.1, hf, hfp]
  dsimp only [p, f, V, v] at h
  linear_combination h / 7

end HarmonicMap
