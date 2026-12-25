module

public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.SixSphere.EightColumns

/-!
# Series over the even degrees in the comparison

`main.tex` lines 1374–1404 and 1548–1566: the identity for `1 - 18 w / z`, and the convergence of
the series of `q_j`, `M_j` and `N_j` with weights of quadratic growth.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {x : Fin 7 → ℝ}

/-- `q_j = n_j / t` for `j ≠ 1`. -/
theorem sixHarmonics_q {j : ℕ} (hj : j ≠ 1) :
    (sixHarmonics u x).q j = degreeMass u j / (linkEnergy u - 6) := by
  change (if j = 1 then (0 : ℝ) else _) = _
  exact ite_eq_right hj

/-- `λ_j ≥ 36` for `j ≥ 4`. -/
theorem sphericalEigenvalue_six_ge {j : ℕ} (hj : 4 ≤ j) : 36 ≤ sphericalEigenvalue 6 j := by
  have h : (4 : ℝ) ≤ j := by exact_mod_cast hj
  rw [sphericalEigenvalue]
  push_cast
  nlinarith

/-- `1 - 18 w / z = r_o - 24 e_* - 10 q_2 + ∑ (λ_j - 24) q_j`, the sum over even `j ≥ 4`
(`main.tex` lines 3007–3009), with the convergence of the series. -/
theorem even_degree_identity (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) :
    1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z)
        = (sixHarmonics u x).rOdd - 24 * (sixHarmonics u x).eStar - 10 * (sixHarmonics u x).q 2
          + ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * (sixHarmonics u x).q (2 * i + 4) ∧
      Summable (fun i : ℕ =>
        sphericalEigenvalue 6 (2 * i + 4) * (sixHarmonics u x).q (2 * i + 4)) ∧
      Summable (fun i : ℕ => (sixHarmonics u x).q (2 * i + 4)) ∧
      (∀ j, 0 ≤ (sixHarmonics u x).q j) ∧ 0 ≤ (sixHarmonics u x).rOdd := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := degreeMass_sums hu
  have hq0 : ∀ j, 0 ≤ (sixHarmonics u x).q j := fun j => by
    by_cases hj : j = 1
    · exact (show (sixHarmonics u x).q j = 0 from ite_eq_left hj).ge
    · rw [sixHarmonics_q hj]
      exact div_nonneg (h5 j) ht0.le
  -- the series of `(λ_j - 24) n_j` from degree four on
  have h6 : HasSum (fun j => (sphericalEigenvalue 6 j - 24) * degreeMass u j)
      (linkEnergy u - 24) := by
    have h := h2.sub (h1.mul_left 24)
    rw [mul_one] at h
    exact h.congr_fun fun j => by ring
  have h7 := (hasSum_nat_add_iff' 4).mpr h6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h3, h4] at h7
  -- the even and the odd terms
  have hpos : ∀ j : ℕ, 0 ≤ (sphericalEigenvalue 6 (j + 4) - 24) * degreeMass u (j + 4) := fun j =>
    mul_nonneg (by linarith [sphericalEigenvalue_six_ge (j := j + 4) (by omega)]) (h5 _)
  have se : Summable fun i : ℕ =>
      (sphericalEigenvalue 6 (2 * i + 4) - 24) * degreeMass u (2 * i + 4) :=
    h7.summable.comp_injective (i := fun i : ℕ => 2 * i) (mul_right_injective₀ two_ne_zero)
  have so : Summable fun i : ℕ =>
      (sphericalEigenvalue 6 (2 * i + 1 + 4) - 24) * degreeMass u (2 * i + 1 + 4) :=
    h7.summable.comp_injective (i := fun i : ℕ => 2 * i + 1) fun a b hab => by
      simpa using hab
  have h8 := tsum_even_add_odd (f := fun j => (sphericalEigenvalue 6 (j + 4) - 24)
    * degreeMass u (j + 4)) se so
  rw [h7.tsum_eq] at h8
  -- the same series for `q_j`
  have e1 : ∀ i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * (sixHarmonics u x).q (2 * i + 4)
      = (sphericalEigenvalue 6 (2 * i + 4) - 24) * degreeMass u (2 * i + 4)
        / (linkEnergy u - 6) := fun i => by
    rw [sixHarmonics_q (by omega), mul_div_assoc]
  have e2 : ∀ i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * (sixHarmonics u x).q (2 * i + 5)
      = (sphericalEigenvalue 6 (2 * i + 1 + 4) - 24) * degreeMass u (2 * i + 1 + 4)
        / (linkEnergy u - 6) := fun i => by
    rw [sixHarmonics_q (by omega), mul_div_assoc]
  have hs1 : Summable fun i : ℕ =>
      (sphericalEigenvalue 6 (2 * i + 4) - 24) * (sixHarmonics u x).q (2 * i + 4) := by
    simp only [e1]
    exact se.div_const _
  have hs2 : Summable fun i : ℕ => (sixHarmonics u x).q (2 * i + 4) :=
    Summable.of_nonneg_of_le (fun i => hq0 _) (fun i => le_mul_of_one_le_left (hq0 _)
      (by linarith [sphericalEigenvalue_six_ge (j := 2 * i + 4) (by omega)])) hs1
  refine ⟨?_, ?_, hs2, hq0, ?_⟩
  · have e3 : (sixHarmonics u x).w / (sixHarmonics u x).z
        = (1 - firstHarmonicMass u) / (linkEnergy u - 6) := by
      change (1 - firstHarmonicMass u) / firstHarmonicMass u
        / ((linkEnergy u - 6) / firstHarmonicMass u) = _
      field_simp
    have e4 : (sixHarmonics u x).eStar = ‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6) := rfl
    rw [SixHarmonics.rOdd, e3, e4, sixHarmonics_q (by norm_num)]
    simp only [e1, e2, tsum_div_const]
    have h9 : ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 1 + 4) - 24) * degreeMass u (2 * i + 1 + 4)
        = linkEnergy u - 24 - ((sphericalEigenvalue 6 0 - 24) * ‖sphereAverage u‖ ^ 2
          + (sphericalEigenvalue 6 1 - 24) * firstHarmonicMass u
          + (sphericalEigenvalue 6 2 - 24) * degreeMass u 2
          + (sphericalEigenvalue 6 3 - 24) * degreeMass u 3)
          - ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * degreeMass u (2 * i + 4) := by
      linarith
    rw [h9]
    generalize (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * degreeMass u (2 * i + 4)) = S₁
    have l0 : sphericalEigenvalue 6 0 = 0 := by norm_num [sphericalEigenvalue]
    have l1 : sphericalEigenvalue 6 1 = 6 := by norm_num [sphericalEigenvalue]
    have l2 : sphericalEigenvalue 6 2 = 14 := by norm_num [sphericalEigenvalue]
    have l3 : sphericalEigenvalue 6 3 = 24 := by norm_num [sphericalEigenvalue]
    rw [l0, l1, l2, l3]
    field_simp
    ring
  · exact (hs1.add (hs2.mul_left 24)).congr fun i => by ring
  · refine tsum_nonneg fun i => mul_nonneg ?_ (hq0 _)
    linarith [sphericalEigenvalue_six_ge (j := 2 * i + 5) (by omega)]

/-- `∫ |u_j|² = n_j`. -/
theorem integral_normSq_harmonicPart (u : (𝔼 6) → 𝔼 k) (j : ℕ) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖harmonicPart u j ξ‖ ^ 2) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, ‖harmonicPart u j ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
        = ∑ α, ‖harmonicProj 6 j fun ξ => u ξ α‖ ^ 2 := by
  have h1 : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (harmonicProj 6 j (fun ξ => u ξ α) ξ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) := fun α =>
    (Lp.memLp (harmonicProj 6 j fun ξ => u ξ α)).integrable_sq
  have h2 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖harmonicPart u j ξ‖ ^ 2
      = ∑ α, (harmonicProj 6 j (fun ξ => u ξ α) ξ : ℝ) ^ 2 := fun ξ => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [harmonicPart, Real.norm_eq_abs, sq_abs]
  simp only [h2]
  refine ⟨integrable_finsetSum _ fun α _ => h1 α, ?_⟩
  rw [integral_finsetSum _ fun α _ => h1 α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- `n_j` is the sum of the squared norms of the degree-`j` components of the coordinates. -/
theorem degreeMass_eq_sum_normSq (u : (𝔼 6) → 𝔼 k) (j : ℕ) :
    degreeMass u j = ∑ α, ‖harmonicProj 6 j fun ξ => u ξ α‖ ^ 2 :=
  Finset.sum_congr rfl fun α _ => harmonicComponentSq_eq_normSq 6 j fun ξ => u ξ α

/-- `|∫ ζ |u_j|²| ≤ (1 + X) n_j` and `|∫ ζ u_j · u_{j+2}| ≤ (1 + X) (n_j + n_{j+2}) / 2`. -/
theorem abs_weighted_le {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hx : 0 ≤ x 0) (j : ℕ) :
    |weightedMass u j| ≤ (1 + x 0) * degreeMass u j ∧
      |weightedPair u j| ≤ (1 + x 0) * ((degreeMass u j + degreeMass u (j + 2)) / 2) := by
  have hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, |lengthDefect u ξ| ≤ 1 + x 0 := fun ξ => by
    have h1 := normSq_normalizedHarmonic_le hF hs (ξ : 𝔼 6)
    rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, mul_one] at h1
    have h2 := sq_nonneg ‖normalizedHarmonic u (ξ : 𝔼 6)‖
    rw [lengthDefect, abs_le]
    constructor <;> linarith
  obtain ⟨i1, e1⟩ := integral_normSq_harmonicPart u j
  obtain ⟨i2, e2⟩ := integral_normSq_harmonicPart u (j + 2)
  rw [← degreeMass_eq_sum_normSq] at e1 e2
  constructor
  · rw [← e1, ← integral_const_mul, weightedMass, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i1.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖harmonicPart u j ξ‖)]
    exact mul_le_mul_of_nonneg_right (hζ ξ) (sq_nonneg _)
  · have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (‖harmonicPart u j ξ‖ ^ 2 + ‖harmonicPart u (j + 2) ξ‖ ^ 2) / 2) (sphereMeasure (𝔼 6)) :=
      (i1.add i2).div_const 2
    rw [← e1, ← e2, ← integral_add i1 i2, ← integral_div, ← integral_const_mul,
      weightedPair, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_real_inner_le_norm (harmonicPart u j ξ) (harmonicPart u (j + 2) ξ)
    have h2 := sq_nonneg (‖harmonicPart u j ξ‖ - ‖harmonicPart u (j + 2) ξ‖)
    exact mul_le_mul (hζ ξ) (by linarith) (abs_nonneg _) (by linarith)

/-- Convergence of the series over even degrees with weights of at most quadratic growth. -/
theorem summable_even_weight (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : 0 ≤ x 0) {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ i, |w i| ≤ C * (1 + sphericalEigenvalue 6 (2 * i))) :
    Summable (fun i => w i * degreeMass u (2 * i)) ∧
      Summable (fun i => w i * weightedMass u (2 * i)) ∧
      Summable (fun i => w i * weightedPair u (2 * i)) := by
  obtain ⟨h1, h2, -, -, h5⟩ := degreeMass_sums hu
  have hl : ∀ j : ℕ, 0 ≤ sphericalEigenvalue 6 j := fun j => by
    rw [sphericalEigenvalue]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      nlinarith
  have hinj : Function.Injective fun i : ℕ => 2 * i := mul_right_injective₀ two_ne_zero
  have s0 : Summable fun j => (1 + sphericalEigenvalue 6 j) * degreeMass u j :=
    (h1.summable.add h2.summable).congr fun j => by ring
  have s1 : Summable fun i : ℕ => (1 + sphericalEigenvalue 6 (2 * i)) * degreeMass u (2 * i) :=
    s0.comp_injective (i := fun i : ℕ => 2 * i) hinj
  have s2 : Summable fun i : ℕ =>
      (1 + sphericalEigenvalue 6 (2 * i + 2)) * degreeMass u (2 * i + 2) :=
    (s0.comp_injective (i := fun i : ℕ => 2 * i + 2) fun a b hab => by simpa using hab)
  have s3 : Summable fun i : ℕ =>
      (1 + sphericalEigenvalue 6 (2 * i)) * degreeMass u (2 * i + 2) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (by linarith [hl (2 * i)]) (h5 _))
      (fun i => mul_le_mul_of_nonneg_right ?_ (h5 _)) s2
    simp only [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hC : ∀ i, 0 ≤ C * (1 + sphericalEigenvalue 6 (2 * i)) := fun i => (abs_nonneg _).trans (hw i)
  refine ⟨Summable.of_norm_bounded (s1.mul_left C) fun i => ?_,
    Summable.of_norm_bounded (s1.mul_left (C * (1 + x 0))) fun i => ?_,
    Summable.of_norm_bounded ((s1.add s3).mul_left (C * (1 + x 0) / 2)) fun i => ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h5 _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i) (h5 _)
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hw i) (abs_weighted_le hF hs hx (2 * i)).1 (abs_nonneg _) (hC i)).trans
      (le_of_eq (by ring))
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hw i) (abs_weighted_le hF hs hx (2 * i)).2 (abs_nonneg _) (hC i)).trans
      (le_of_eq (by ring))

end HarmonicMap
