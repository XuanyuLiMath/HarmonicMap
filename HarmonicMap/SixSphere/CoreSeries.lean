module

public import HarmonicMap.SixSphere.EvenWeighted
public import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.FrameBounds
public import HarmonicMap.SixSphere.TestSlopes
public import HarmonicMap.SixSphere.CoreCollect
public import HarmonicMap.SixSphere.ExteriorProducts

/-!
# The even series in the core inequality

`main.tex` lines 1374–1404 and 1548–1566. The series over the even degrees in (E.B1), in (E.PE), in
`∫ φ² |p|²` and in `1 - 18 w / z` are added; the degrees zero and two are written separately.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `M_j` and `N_j` in terms of the integrals, for `j ≠ 1`. -/
theorem sixHarmonics_MN {j : ℕ} (hj : j ≠ 1) :
    (sixHarmonics u x).M j = weightedMass u j / (linkEnergy u - 6) ∧
      (sixHarmonics u x).N j = weightedPair u j / (linkEnergy u - 6) := by
  constructor
  · change (if j = 1 then (0 : ℝ) else _) = _
    exact ite_eq_right hj
  · change (if j = 1 then (0 : ℝ) else _) = _
    exact ite_eq_right hj

/-- The contraction cost is nonnegative for `j ≥ 1`. -/
theorem contractionCost_nonneg (hs : 0 < firstHarmonicMass u) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ contractionCost u j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h0 : 0 ≤ (j : ℝ) - 1 := by linarith
  have h1 : 0 ≤ transposeMass u j := div_nonneg (integral_nonneg fun ξ => sq_nonneg _) hs.le
  have h2 : 0 ≤ raisedMass u j := sq_nonneg _
  have h3 : 0 ≤ loweredMass u j := by
    rw [loweredMass]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  rw [contractionCost]
  positivity

/-- The convergence of the series of contraction costs. -/
theorem summable_contractionCost (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hx : 0 ≤ x 0) :
    Summable fun i : ℕ => contractionCost u (2 * i) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := exterior_product_estimates hu hharm hF hs ht
  have h1 := (summable_even_weight hu hF hs hx (w := fun _ => 1) (C := 1) fun i => by
    have : 0 ≤ sphericalEigenvalue 6 (2 * i) := by
      rw [sphericalEigenvalue]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [abs_one]; linarith).1
  simp only [one_mul] at h1
  have h2 : Summable fun i : ℕ => degreeMass u (2 * (i + 2)) := (summable_nat_add_iff 2).mpr h1
  refine (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (h2.mul_left (17 / 8 * x 0)))
  · exact contractionCost_nonneg hs (by omega)
  · exact h8 i

/-- The sum of the four series (`main.tex` lines 1548–1566). -/
theorem core_series (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hx : 0 ≤ x 0) (K : Core) (hK : K.D = sixHarmonics u x) :
    (linkEnergy u - 6) * (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6)
            * (sixHarmonics u x).q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1) * (sixHarmonics u x).M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
        + K.L₀ * (∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
          - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
          - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
        + (8 * K.G + K.JStar) * (∑' i : ℕ, (degreeMass u (2 * i) - weightedMass u (2 * i)
          - 2 * weightedPair u (2 * i)))
        + K.H * (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i) - 24) * degreeMass u (2 * i))
      = ((-24 * K.H - 1.8 + 8 * K.G + K.JStar + 61.25 * K.L₀) * ‖sphereAverage u‖ ^ 2
          - 35 * K.L₀ * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (𝔼 6)))
        + ((-10 * K.H + 2.4 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18)) * degreeMass u 2
          - (9 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 18)) * weightedMass u 2
          - 5 * K.L₀ * contractionCost u 2)
        + -((K.W + 2 * K.JStar) * weightedPair u 0)
        + (linkEnergy u - 6) * (∑' i : ℕ,
            K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
        + (linkEnergy u - 6) * ∑' i : ℕ, K.A (2 * i + 2) * K.D.N (2 * i + 2) := by
  have ht0 : linkEnergy u - 6 ≠ 0 := by linarith
  obtain ⟨-, -, hn0, -, -⟩ := degreeMass_sums hu
  obtain ⟨hM0, -, hC0⟩ := weighted_degree_zero hu hF hs
  have hl : ∀ i : ℕ, 0 ≤ sphericalEigenvalue 6 (2 * i) := fun i => by
    rw [sphericalEigenvalue]; push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hν : ∀ i : ℕ, 0 ≤ 1 / nuDegree (2 * i) ∧ 1 / nuDegree (2 * i) ≤ 1 := fun i => by
    have h1 : 1 ≤ nuDegree (2 * i) := by
      rw [nuDegree]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h1⟩
  have hc : ∀ i : ℕ, |cDegree (2 * i)| ≤ 8 * (1 + sphericalEigenvalue 6 (2 * i)) := fun i => by
    rw [cDegree, sphericalEigenvalue, abs_le]; push_cast
    constructor <;> nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  -- the convergence of all series
  have W := fun (w : ℕ → ℝ) (C : ℝ) hw => summable_even_weight hu hF hs hx (w := w) (C := C) hw
  have w1 := (W (fun i => 0.3 * (sphericalEigenvalue 6 (2 * i) - 6)) 3 fun i => by
    rw [abs_le]; constructor <;> linarith [hl i]).1
  have w2 := (W (fun i => 0.13 * (sphericalEigenvalue 6 (2 * i) - 24)
      - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) 10 fun i => by
    rw [abs_le]; constructor <;> linarith [hl i]).2.1
  have w3 := (W (fun i => 0.18 * (cDegree (2 * i) - 22)) 10 fun i => by
    have := abs_le.mp (hc i)
    rw [abs_le]; constructor <;> linarith [hl i, this.1, this.2]).2.2
  have w4 := (W (fun i => 36.25 + 100 / nuDegree (2 * i)) 200 fun i => by
    have h1 : 100 / nuDegree (2 * i) = 100 * (1 / nuDegree (2 * i)) := by ring
    rw [h1, abs_le]; constructor <;> linarith [hl i, (hν i).1, (hν i).2]).1
  have w5 := (W (fun i => 36.25 + 12.5 / nuDegree (2 * i)) 200 fun i => by
    have h1 : 12.5 / nuDegree (2 * i) = 12.5 * (1 / nuDegree (2 * i)) := by ring
    rw [h1, abs_le]; constructor <;> linarith [hl i, (hν i).1, (hν i).2]).2.1
  have w6 := W (fun _ => 1) 1 fun i => by rw [abs_one]; linarith [hl i]
  simp only [one_mul] at w6
  have w7 := (W (fun i => sphericalEigenvalue 6 (2 * i) - 24) 30 fun i => by
    rw [abs_le]; constructor <;> linarith [hl i]).1
  have w8 := (W (fun i => K.A (2 * i)) (10 + 16 * |K.G| + 52.5 * |K.L₀| + 2 * |K.JStar|)
    fun i => by
      have h1 := abs_le.mp (hc i)
      have h2 := abs_le.mp (le_refl |K.G|)
      have h3 := abs_le.mp (le_refl |K.L₀|)
      have h4 := abs_le.mp (le_refl |K.JStar|)
      have h5 : 0 ≤ (16 * |K.G| + 52.5 * |K.L₀| + 2 * |K.JStar|) * sphericalEigenvalue 6 (2 * i) :=
        mul_nonneg (by positivity) (hl i)
      rw [Core.A, abs_le]
      constructor <;> linarith [hl i, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]).2.2
  have hq : ∀ i : ℕ, (linkEnergy u - 6) * (sixHarmonics u x).q (2 * i) = degreeMass u (2 * i) ∧
      (linkEnergy u - 6) * (sixHarmonics u x).M (2 * i) = weightedMass u (2 * i) ∧
      (linkEnergy u - 6) * (sixHarmonics u x).N (2 * i) = weightedPair u (2 * i) := fun i => by
    have h1 : 2 * i ≠ 1 := by omega
    rw [sixHarmonics_q h1, (sixHarmonics_MN h1).1, (sixHarmonics_MN h1).2]
    exact ⟨mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0⟩
  have s1 : Summable fun i : ℕ => (linkEnergy u - 6) * (0.3 * (sphericalEigenvalue 6 (2 * i) - 6)
        * (sixHarmonics u x).q (2 * i)
      + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
          - 2.1) * (sixHarmonics u x).M (2 * i)
      + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)) := by
    refine ((w1.add w2).add w3).congr fun i => ?_
    obtain ⟨q1, q2, q3⟩ := hq i
    rw [← q1, ← q2, ← q3]
    ring
  have s2 : Summable fun i : ℕ => (36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
      - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
      - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i) :=
    ((w4.sub w5).sub ((summable_contractionCost hu hharm hF hs ht hx).mul_left 5)).sub
      (w6.2.2.mul_left 52.5)
  have s3 : Summable fun i : ℕ => degreeMass u (2 * i) - weightedMass u (2 * i)
      - 2 * weightedPair u (2 * i) := (w6.1.sub w6.2.1).sub (w6.2.2.mul_left 2)
  have s5 : Summable fun i : ℕ => (linkEnergy u - 6) * (K.A (2 * i) * K.D.N (2 * i)) := by
    refine w8.congr fun i => ?_
    rw [hK, ← (hq i).2.2]
    ring
  have h := tsum_split_degrees s1 s2 s3 w7 s5 (c₂ := K.L₀) (c₃ := 8 * K.G + K.JStar) (c₄ := K.H)
    (g := fun i => (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i)) fun i => by
    obtain ⟨q1, q2, q3⟩ := hq i
    have c1 : contractionCost u (2 * i)
        = (linkEnergy u - 6) * (contractionCost u (2 * i) / (linkEnergy u - 6)) :=
      (mul_div_cancel₀ _ ht0).symm
    rw [← q1, ← q2, ← q3, Core.tail, Core.A, Comparison.Wj, hK]
    nth_rewrite 1 [c1]
    generalize contractionCost u (2 * i) / (linkEnergy u - 6) = c
    ring
  have e4 : ∀ i : ℕ, 2 * (i + 2) = 2 * i + 4 := fun i => by ring
  have e5 : ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 := fun i => by ring
  simp only [e4, e5, mul_zero, tsum_mul_left] at h
  -- the degrees zero and two
  have n0 : nuDegree 0 = 4 := by norm_num [nuDegree]
  have n2 : nuDegree 2 = 18 := by norm_num [nuDegree]
  have l0 : sphericalEigenvalue 6 0 = 0 := by norm_num [sphericalEigenvalue]
  have l2 : sphericalEigenvalue 6 2 = 14 := by norm_num [sphericalEigenvalue]
  have q0 := hq 0
  have q2 := hq 1
  simp only [mul_zero, mul_one] at q0 q2
  have g0 : (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 0
      = (-24 * K.H - 1.8 + 8 * K.G + K.JStar + 61.25 * K.L₀) * ‖sphereAverage u‖ ^ 2
        - 35 * K.L₀ * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
    have c1 : (linkEnergy u - 6) * (contractionCost u 0 / (linkEnergy u - 6))
        = contractionCost u 0 := mul_div_cancel₀ _ ht0
    rw [hC0] at c1
    have q0' := q0.2.1
    rw [hM0] at q0'
    have q0'' := q0.1
    rw [hn0] at q0''
    rw [Core.tail, Comparison.Wj, hK, n0, l0, hC0]
    linear_combination (-24 * K.H - 1.8 + 8 * K.G + K.JStar + 61.25 * K.L₀) * q0''
      - (0.4 * 0 + 2.1 - 0.13 * (0 - 24) + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 4)) * q0'
      - 5 * K.L₀ * c1
  have g2 : (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 2
      = (-10 * K.H + 2.4 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18)) * degreeMass u 2
        - (9 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 18)) * weightedMass u 2
        - 5 * K.L₀ * contractionCost u 2 := by
    have c1 : (linkEnergy u - 6) * (contractionCost u 2 / (linkEnergy u - 6))
        = contractionCost u 2 := mul_div_cancel₀ _ ht0
    rw [Core.tail, Comparison.Wj, hK, n2, l2]
    linear_combination (-10 * K.H + 2.4 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18)) * q2.1
      - (9 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 18)) * q2.2.1 - 5 * K.L₀ * c1
  have a0 : (linkEnergy u - 6) * (K.A 0 * K.D.N 0) = -((K.W + 2 * K.JStar) * weightedPair u 0) := by
    have c0 : cDegree 0 = -8 := by norm_num [cDegree]
    rw [Core.A, Core.W, hK, c0]
    linear_combination (0.18 * (-8 - 22) - 16 * K.G - 52.5 * K.L₀ - 2 * K.JStar) * q0.2.2
  rw [g0, g2, a0] at h
  linarith

end HarmonicMap
