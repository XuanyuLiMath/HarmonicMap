module

public import HarmonicMap.SixSphere.OddReservePair
public import HarmonicMap.SixSphere.OddReserveSums
public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.ThirdHarmonicScalar

/-!
# The odd exterior reserve estimate (E.JW)

The gain of the odd part of the exterior square of the test field `(a A + Z) ξ`, proved in
`main.tex` lines 4042–4109. After the cubic coupling of the third harmonic cancels, the
reserve dominates an explicit pair sum, which the pair estimate bounds below by the ratio, the
reciprocal and the correction masses of the singular axes.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The odd exterior reserve dominates the pair sum after the cubic entries of the third
harmonic cancel (E.JW, `main.tex` II.D). -/
theorem oddReserve_cubic_ge (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 < x i) (h7 : ∑ i, x i = 7) (T : TestCoeffs)
    {β τ : ℝ} (hβ : 0 ≤ β) (hp : ∀ i, T.p i = τ * (1 / x i - 1))
    {f : Fin 7 → Fin 7 → ℝ} (hf : ∀ i j, f j i = f i j) :
    firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j))
      ≤ 26.25 * β * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set γ : Fin 7 → Fin 7 → ℝ := fun i j => -(x i - x j) * f i j with hγ_def
  set φ : Fin 7 → Fin 7 → ℝ := fun i j => 52.5 * β / 3.96 * x j * (T.a + T.p j) * f i j with hφ_def
  -- antisymmetry of `γ`
  have hγ : ∀ i j, γ j i = -γ i j := by
    intro i j
    simp only [hγ_def]
    rw [hf j i]; ring
  -- the exterior estimate, scaled by `26.25 β`
  have hJ3 := oddReserve_ge hu hF hs hx T hγ
  have hJ3' : 26.25 * β * (firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j
        * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
      - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
      ≤ 26.25 * β * oddReserve u e T :=
    mul_le_mul_of_nonneg_left hJ3 (by positivity)
  -- the square completion of the third harmonic
  have hD6 := cubic_square_completion hu hF hs (fun i j => 1 - φ i j) (spreadGain x)
  -- the cubic entries cancel termwise
  have hcub0 : -(52.5 * β) * (∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
      + 3.96 * (∑ i, ∑ j, (x i - x j) * (1 - φ i j) * cubicEntry u e i j)
      - 3.96 * (∑ i, ∑ j, (x i - x j) * cubicEntry u e i j) = 0 := by
    have key : ∀ i j, -(52.5 * β) * (γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
        + 3.96 * ((x i - x j) * (1 - φ i j) * cubicEntry u e i j)
        - 3.96 * ((x i - x j) * cubicEntry u e i j) = 0 := by
      intro i j; simp only [hφ_def, hγ_def]; ring
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    linear_combination key i j
  -- `weightedPair u 1` is the plain cubic sum
  have hWP := weightedPair_one hu hF hs
  -- the pair sum equals the exterior quadratic sum plus the row-cost pieces
  have hSpair : ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j)
      = 26.25 * β / 63 * (∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2))
        + 0.792 / 63 * (∑ i, ∑ j, φ i j
            * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j)))
        - 0.396 / 63 * (∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))) := by
    have key : ∀ i j, pairTerm β τ (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j)
        = 26.25 * β / 63 * (x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2))
          + 0.792 / 63 * (φ i j
            * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j)))
          - 0.396 / 63 * (φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))) := by
      intro i j
      simp only [hγ_def, hφ_def]
      rw [hp i, hp j, pairTerm_termwise (hx i).ne' (hx j).ne']
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the row cost in terms of the plain cost and the `φ` corrections
  rw [rowCost_one_sub, rowCost_one hx0 h7] at hD6
  -- assemble: the key equality, then the two inequalities
  have hkey : firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j))
      = 26.25 * β * (firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j
            * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
          - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
        + (3.96 * ∑ i, ∑ j, (x i - x j) * (1 - φ i j) * cubicEntry u e i j
          - 0.396 / 63 * firstHarmonicMass u * (49 * spread x * ((1 - spreadGain x)
                - (3 - 2 * spreadGain x) ^ 2 / 3
                  * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
            - 2 * ∑ i, ∑ j, φ i j
                * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j))
            + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))))
        + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        - 3.96 * weightedPair u 1 := by
    linear_combination firstHarmonicMass u * hSpair - hcub0 + 3.96 * hWP
  linarith [hJ3', hD6, hkey]

/-- The odd exterior reserve of the test field with rotation and diagonal correction is bounded
below by the ratio, reciprocal and correction masses of the axes (E.JW, `main.tex` II.D). -/
theorem oddReserve_gain (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (h7 : ∑ i, x i = 7) {β τ b₁ c : ℝ} (hx : ∀ i, 0 < x i)
    (hd : spread x ≤ 0.1176) (hβ : 0.425 ≤ β) (hτ : 0 ≤ τ)
    (hb : ∀ i, 0.58 ≤ 0.60 + τ * (1 / x i - 1) ∧ 0.60 + τ * (1 / x i - 1) ≤ b₁)
    (hB : 52.5 * β / 3.96 * b₁ ^ 2 ≤ 3.24) (hc : ∀ i, 1 + x i ≤ c) :
    firstHarmonicMass u * (0.1 * (spread x * pairRatio x) + 1.52 * τ / c * spread x
        + 0.828 * correctionMass τ x)
      ≤ 26.25 * β * oddReserve u e (sevenTest τ x)
        + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  have hdnn : 0 ≤ spread x := by rw [spread]; positivity
  have hl0 : 0 ≤ spreadGain x := spreadGain_nonneg x
  have hl : spreadGain x ≤ 0.211 := spreadGain_le_of hd
  have hβ0 : 0 ≤ β := by linarith
  have hc0 : 0 < c := by have := hc 0; have := hx 0; linarith
  -- the diagonal weights of the test
  have hTa : (sevenTest τ x).a = 0.60 := rfl
  have hTp : ∀ i, (sevenTest τ x).p i = τ * (1 / x i - 1) := fun i => rfl
  -- the symmetric pair weight
  have hf : ∀ i j, pairF τ (x j) (x i) = pairF τ (x i) (x j) := fun i j => pairF_symm τ (x i) (x j)
  -- the cubic estimate with the explicit pair weight
  have hJ4 := oddReserve_cubic_ge hu hF hs hx h7 (sevenTest τ x) hβ0 hTp hf
  -- the combined summand of the pair gain
  set G : Fin 7 → Fin 7 → ℝ := fun i j =>
    pairTerm β τ (spreadGain x) (x i) (x j) ((sevenTest τ x).a + (sevenTest τ x).p j)
        (pairF τ (x i) (x j))
      + 0.308 / 98 * (3 - 2 * spreadGain x) ^ 2 / 3 * (x i - x j) ^ 2
        * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))) with hG_def
  -- the pair average expressed as a double sum
  have hPA : ∑ i, ∑ j, (x i - x j) ^ 2 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))
      = 98 * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) :=
    sum_sum_eq_pairAverage (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) (fun a b => by ring)
  -- the inner part is the double sum of `G`
  have hEq : 0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
        * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
      + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j)
          ((sevenTest τ x).a + (sevenTest τ x).p j) (pairF τ (x i) (x j))
      = ∑ i, ∑ j, G i j := by
    have hHterm : ∑ i, ∑ j, 0.308 / 98 * (3 - 2 * spreadGain x) ^ 2 / 3 * (x i - x j) ^ 2
          * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))
        = 0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) := by
      rw [show (∑ i, ∑ j, 0.308 / 98 * (3 - 2 * spreadGain x) ^ 2 / 3 * (x i - x j) ^ 2
            * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))))
          = 0.308 / 98 * (3 - 2 * spreadGain x) ^ 2 / 3
            * ∑ i, ∑ j, (x i - x j) ^ 2 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))
          from by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring]
      rw [hPA]; ring
    simp only [hG_def, Finset.sum_add_distrib]
    linarith [hHterm]
  -- the termwise lower bound from the pair gain
  have hGij : ∀ i j, 0.2 / 98 * ((x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2))
        + 3.04 * τ / 98 * ((x i - x j) ^ 2 / (x i + x j))
        + 2.9 / 98 * ((x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j)))
      ≤ G i j + G j i := by
    intro i j
    have hdij : (sevenTest τ x).a + (sevenTest τ x).p j
        = (sevenTest τ x).a + (sevenTest τ x).p i + τ * (x i - x j) / (x i * x j) := by
      rw [hTp i, hTp j]
      have hxi := (hx i).ne'
      have hxj := (hx j).ne'
      field_simp
      ring
    have h1 := pair_gain (hx i) (hx j) hβ hτ hl0 hl
      (by rw [hTa, hTp i]; exact (hb i).1) (by rw [hTa, hTp i]; exact (hb i).2)
      (by rw [hTa, hTp j]; exact (hb j).1) (by rw [hTa, hTp j]; exact (hb j).2) hdij hB
    calc 0.2 / 98 * ((x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2))
          + 3.04 * τ / 98 * ((x i - x j) ^ 2 / (x i + x j))
          + 2.9 / 98 * ((x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j)))
        = 2 / 98 * (x i - x j) ^ 2 * (0.1 * (4 * x i * x j / (x i + x j) ^ 2)
            + 0.38 * (4 * τ / (x i + x j)) + 1.45 * (4 * τ ^ 2 / (x i * x j))) := by ring
      _ ≤ pairTerm β τ (spreadGain x) (x i) (x j) ((sevenTest τ x).a + (sevenTest τ x).p j)
            (pairF τ (x i) (x j))
          + pairTerm β τ (spreadGain x) (x j) (x i) ((sevenTest τ x).a + (sevenTest τ x).p i)
            (pairF τ (x i) (x j))
          + 2 * (0.308 / 98 * (3 - 2 * spreadGain x) ^ 2 / 3 * (x i - x j) ^ 2
            * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))) := h1
      _ = G i j + G j i := by
          simp only [hG_def]
          rw [pairF_symm τ (x i) (x j)]
          ring
  -- sum the termwise bound
  have hGsum : ∑ i, ∑ j, (0.2 / 98 * ((x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2))
        + 3.04 * τ / 98 * ((x i - x j) ^ 2 / (x i + x j))
        + 2.9 / 98 * ((x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j))))
      ≤ ∑ i, ∑ j, (G i j + G j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hGij i j
  -- the double sum of `G j i` equals that of `G i j`
  have hcomm : ∑ i, ∑ j, G j i = ∑ i, ∑ j, G i j := Finset.sum_comm
  -- evaluate the three component sums
  have hP1 : ∑ i, ∑ j, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)
      = 98 * (spread x * pairRatio x) := sum_sum_pairRatio x
  have hP2 : 98 * spread x / c ≤ ∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j) :=
    sum_sum_recip_ge hx h7 hc
  have hP3 : ∑ i, ∑ j, (x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j)) = 56 * correctionMass τ x :=
    sum_sum_correction hx h7 τ
  -- split the summed lower bound into the three components
  have hsplit : ∑ i, ∑ j, (0.2 / 98 * ((x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2))
        + 3.04 * τ / 98 * ((x i - x j) ^ 2 / (x i + x j))
        + 2.9 / 98 * ((x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j))))
      = 0.2 / 98 * (∑ i, ∑ j, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2))
        + 3.04 * τ / 98 * (∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j))
        + 2.9 / 98 * (∑ i, ∑ j, (x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- lower bound for `∑∑ G`
  have hGlb : 0.1 * (spread x * pairRatio x) + 1.52 * τ / c * spread x
      + 81.2 / 98 * correctionMass τ x ≤ ∑ i, ∑ j, G i j := by
    have h2G : ∑ i, ∑ j, (G i j + G j i) = 2 * ∑ i, ∑ j, G i j := by
      rw [show (∑ i, ∑ j, (G i j + G j i)) = (∑ i, ∑ j, G i j) + ∑ i, ∑ j, G j i from by
        simp only [Finset.sum_add_distrib], hcomm]
      ring
    have hmid2 : 1.52 * τ / c * spread x
        ≤ 1.52 * τ / 98 * (∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j)) := by
      have h := mul_le_mul_of_nonneg_left hP2 (show (0:ℝ) ≤ 1.52 * τ / 98 by positivity)
      have he : 1.52 * τ / 98 * (98 * spread x / c) = 1.52 * τ / c * spread x := by
        field_simp
      linarith [he ▸ h]
    rw [hsplit, hP1, hP3, h2G] at hGsum
    nlinarith [hGsum, hmid2]
  -- assemble
  have hge : 0.1 * (spread x * pairRatio x) + 1.52 * τ / c * spread x + 0.828 * correctionMass τ x
      ≤ 0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j)
            ((sevenTest τ x).a + (sevenTest τ x).p j) (pairF τ (x i) (x j)) := by
    rw [hEq]
    have hTnn : 0 ≤ correctionMass τ x := by
      rw [correctionMass]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
    nlinarith [hGlb, hTnn]
  calc firstHarmonicMass u * (0.1 * (spread x * pairRatio x) + 1.52 * τ / c * spread x
          + 0.828 * correctionMass τ x)
      ≤ firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
            * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
          + ∑ i, ∑ j, pairTerm β τ (spreadGain x) (x i) (x j)
              ((sevenTest τ x).a + (sevenTest τ x).p j) (pairF τ (x i) (x j))) :=
        mul_le_mul_of_nonneg_left hge hs.le
    _ ≤ _ := hJ4

end HarmonicMap
