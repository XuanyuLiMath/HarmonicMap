module

public import P2.Work_D12b
public import P2.AngularVariance
public import P2.AxisIntegrals

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Component extraction for `v - c u`. -/
theorem sub_smul_comp (v w : 𝔼 k) (c : ℝ) (α : Fin (k + 1)) :
    (v - c • w) α = v α - c * w α := by
  rw [show (v - c • w) α = (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) (v - c • w) from rfl,
    map_sub, map_smul]; rfl

/-- Component extraction for `v - u`. -/
theorem sub_comp (v w : 𝔼 k) (α : Fin (k + 1)) : (v - w) α = v α - w α := by
  rw [show (v - w) α = (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) (v - w) from rfl, map_sub]; rfl

/-- `‖V e_i‖² = x_i`. -/
theorem normSq_V_basis (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ‖normalizedHarmonic u (e i)‖ ^ 2 = x i := by
  obtain ⟨-, -, hinner, -, -⟩ := frame_facts hF hs
  rw [← real_inner_self_eq_norm_sq, hinner i i]; simp

/-- **D12.** The first (E.ID) estimate. -/
theorem inverse_defect_bound (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35)
    {C : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    ∫ ξ, ‖weightedOdd u ξ - lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u) := by
  obtain ⟨hxnn, hsum7, hinner, hVnorm, hadj⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  obtain ⟨η, cinv, hη, hcinv, hχ, hν, hcC, hc2, hc3⟩ := hC
  have hgamma_pos : ∀ i, 0 < lengthGamma x i :=
    fun i => (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
  set s := firstHarmonicMass u with hsdef
  set gbar := ∑ j, x j / (7 * lengthGamma x j) with hgbardef
  set hf : Fin (k + 1) → sphere (0 : 𝔼 6) 1 → ℝ :=
    fun α ξ => (weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α with hfdef
  set hi : Fin 7 → sphere (0 : 𝔼 6) 1 → ℝ :=
    fun i ξ => ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)
    with hidef
  set T : Fin 7 → Fin (k + 1) → ℝ :=
    fun i α => √s * ((lengthGamma x i)⁻¹ - gbar) * (normalizedHarmonic u (e i)) α with hTdef
  set E : Fin 7 → Fin (k + 1) → ℝ :=
    fun i α => 7 * ∫ ξ, hi i ξ * hf α ξ ∂(sphereMeasure (𝔼 6)) with hEdef
  -- component identity
  have hAcomp : ∀ i α, (firstHarmonic u (e i)) α = √s * (normalizedHarmonic u (e i)) α := fun i α => by
    rw [firstHarmonic_eq_smul_normalized hs (e i)]; rfl
  have hTE : ∀ i α, (firstHarmonic (weightedOdd u) (e i)
      - lengthWeight s x • normalizedHarmonic u (e i)) α = T i α - E i α := fun i α => by
    rw [sub_smul_comp, firstHarmonic_weightedOdd_identity hu hF hs hd i α, hAcomp i α, hTdef,
      hEdef, hidef, hfdef]
    show (lengthGamma x i)⁻¹ * (√s * (normalizedHarmonic u (e i)) α)
        - 7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
          ∂(sphereMeasure (𝔼 6))
        - lengthWeight s x * (normalizedHarmonic u (e i)) α
      = √s * ((lengthGamma x i)⁻¹ - gbar) * (normalizedHarmonic u (e i)) α
        - 7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
          ∂(sphereMeasure (𝔼 6))
    rw [show lengthWeight s x = √s * gbar from rfl]; ring
  -- norm² of the difference as a sum of squares
  have hnormexp : ∀ i, ‖firstHarmonic (weightedOdd u) (e i)
        - lengthWeight s x • normalizedHarmonic u (e i)‖ ^ 2 = ∑ α, (T i α - E i α) ^ 2 := fun i => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun α _ => by rw [hTE i α]
  -- the decomposition S = X - 2Z + Y, so ∫‖w-aV‖² = ℱ + X - 2Z + Y
  have hexpand : ∀ i, ∑ α, (T i α - E i α) ^ 2
      = (∑ α, (T i α) ^ 2) - 2 * (∑ α, (T i α) * (E i α)) + (∑ α, (E i α) ^ 2) := fun i => by
    rw [Finset.sum_congr rfl (fun α _ =>
      show (T i α - E i α) ^ 2 = (T i α) ^ 2 - 2 * ((T i α) * (E i α)) + (E i α) ^ 2 from by ring),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hABCD : (∑ i, ∑ α, (T i α - E i α) ^ 2)
      = (∑ i, ∑ α, (T i α) ^ 2) - 2 * (∑ i, ∑ α, (T i α) * (E i α))
        + (∑ i, ∑ α, (E i α) ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have heq : (∫ ξ, ‖weightedOdd u (ξ : 𝔼 6) - lengthWeight s x • normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
          ∂(sphereMeasure (𝔼 6)))
      = cubicTail u + ((1 / 7) * ∑ i, ∑ α, (T i α) ^ 2
        - 2 * ((1 / 7) * ∑ i, ∑ α, (T i α) * (E i α))
        + (1 / 7) * ∑ i, ∑ α, (E i α) ^ 2) := by
    rw [normSq_sub_smul_decomp hu (lengthWeight s x)]
    congr 1
    rw [Finset.sum_congr rfl (fun i _ => hnormexp i), hABCD]; ring
  -- X value and bound (D9)
  have hTsq : ∀ i, (∑ α, (T i α) ^ 2) = s * ((lengthGamma x i)⁻¹ - gbar) ^ 2 * x i := fun i => by
    rw [Finset.sum_congr rfl (fun α _ =>
      show (T i α) ^ 2 = (√s * ((lengthGamma x i)⁻¹ - gbar)) ^ 2
          * ((normalizedHarmonic u (e i)) α) ^ 2 from by rw [hTdef]; ring),
      ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, normSq_V_basis hF hs i, mul_pow,
      Real.sq_sqrt hs.le]
  have hXval : (1 / 7) * ∑ i, ∑ α, (T i α) ^ 2
      = s * ∑ i, (x i / 7) * ((lengthGamma x i)⁻¹ - gbar) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hTsq i), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hXnn : 0 ≤ (1 / 7) * ∑ i, ∑ α, (T i α) ^ 2 := by positivity
  have hXbound : (1 / 7) * ∑ i, ∑ α, (T i α) ^ 2 ≤ s * cinv * angularDefect u x := by
    rw [hXval, mul_assoc]
    have hD9 := variance_le_defect hF hs hd hcinv hν
    rw [← hgbardef] at hD9
    exact mul_le_mul_of_nonneg_left hD9 hs.le
  -- Y bound (DB)
  have hwc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) :=
    continuous_weightedOdd hu
  have hfc : ∀ α, Continuous (hf α) := fun α => by
    simp only [hfdef]
    exact ((EuclideanSpace.proj α).continuous.comp hwc).sub
      ((EuclideanSpace.proj α).continuous.comp
        ((firstHarmonic (weightedOdd u)).continuous.comp continuous_subtype_val))
  have hfint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (hf α ξ) ^ 2)
      (sphereMeasure (𝔼 6)) := fun α => integrable_sphere_of_continuous 6 _ ((hfc α).pow 2)
  have hnorm_i : ∀ i, ∫ ξ, (hi i ξ) ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ η / 7 := fun i => by
    have h := h_sq_integral hF hs hd i
    simp only [hidef]
    have hΓ2 : (0 : ℝ) < (lengthGamma x i) ^ 2 := pow_pos (hgamma_pos i) 2
    have hle : lengthChi x i / (lengthGamma x i) ^ 2 ≤ 1 + η := by
      rw [div_le_iff₀ hΓ2]; linarith [hχ i]
    nlinarith [h, hle]
  have hdb : ∀ α, ∑ i, (∫ ξ, hi i ξ * hf α ξ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (η / 7) * ∫ ξ, (hf α ξ) ^ 2 ∂(sphereMeasure (𝔼 6)) := fun α =>
    sum_sq_integral_le_of_orthogonal (by positivity)
      (fun i => by simp only [hidef]; exact memLp_hfun hF hs hd i)
      ((memLp_two_iff_integrable_sq (hfc α).aestronglyMeasurable).mpr (hfint α))
      (fun i j hij => by simp only [hidef]; exact h_ortho hF hs i j hij) hnorm_i
  have hYnn : 0 ≤ (1 / 7) * ∑ i, ∑ α, (E i α) ^ 2 :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => sq_nonneg _)
  have hcub : (∫ ξ, ∑ α, (hf α ξ) ^ 2 ∂(sphereMeasure (𝔼 6))) = cubicTail u := by
    have hpteq : ∀ ξ : sphere (0 : 𝔼 6) 1, ∑ α, (hf α ξ) ^ 2
        = ‖weightedOdd u (ξ : 𝔼 6) - firstHarmonic (weightedOdd u) (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun α _ => by simp only [hfdef]; rw [sub_comp]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpteq),
      integral_normSq_sub_firstHarmonic hwc]
    rfl
  have hYbound : (1 / 7) * ∑ i, ∑ α, (E i α) ^ 2 ≤ η * cubicTail u := by
    have hstep : ∀ α, ∑ i, (E i α) ^ 2 ≤ 7 * η * ∫ ξ, (hf α ξ) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      fun α => by
        rw [Finset.sum_congr rfl (fun i _ =>
          show (E i α) ^ 2 = 49 * (∫ ξ, hi i ξ * hf α ξ ∂(sphereMeasure (𝔼 6))) ^ 2 from by
            rw [hEdef]; ring), ← Finset.mul_sum]
        nlinarith [hdb α]
    rw [Finset.sum_comm (f := fun i α => (E i α) ^ 2)]
    have hbd : (∑ α, ∑ i, (E i α) ^ 2) ≤ 7 * η * cubicTail u := by
      rw [← hcub, show (7 * η * ∫ ξ, ∑ α, (hf α ξ) ^ 2 ∂(sphereMeasure (𝔼 6)))
          = ∑ α, 7 * η * ∫ ξ, (hf α ξ) ^ 2 ∂(sphereMeasure (𝔼 6)) from by
        rw [integral_finsetSum _ (fun α _ => hfint α), Finset.mul_sum]]
      exact Finset.sum_le_sum fun α _ => hstep α
    linarith [hbd]
  -- Z bound (Cauchy–Schwarz)
  have hZbound : (-((1 / 7) * ∑ i, ∑ α, (T i α) * (E i α))) ^ 2
      ≤ ((1 / 7) * ∑ i, ∑ α, (T i α) ^ 2) * ((1 / 7) * ∑ i, ∑ α, (E i α) ^ 2) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 7 × Fin (k + 1)))
      (fun p => T p.1 p.2) (fun p => E p.1 p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hCS
    nlinarith [hCS]
  -- nonnegativity
  have hInn : 0 ≤ angularDefect u x := (angularDefect_eq hF hs hd).2
  have hFnn : 0 ≤ cubicTail u := by
    have hh := integral_normSq_sub_firstHarmonic hwc
    rw [show cubicTail u
        = ∫ ξ, ‖weightedOdd u (ξ : 𝔼 6) - firstHarmonic (weightedOdd u) (ξ : 𝔼 6)‖ ^ 2
          ∂(sphereMeasure (𝔼 6)) from hh.symm]
    exact integral_nonneg fun ξ => sq_nonneg _
  -- D11
  have hD11 := inverse_moment_scalar hs hcinv hη hInn hFnn hcC hc2 hc3 hXnn hYnn hXbound hYbound
    hZbound
  rw [heq]
  linarith [hD11]

end HarmonicMap
