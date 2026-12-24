module

public import HarmonicMap.Defs.SixSphereHarmonics
public import HarmonicMap.Sphere.QuadraticEnergy
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Link.ArrayLinear

/-!
# II.B.1: multiplication by `|V|²` between harmonic degrees

`main.tex` lines 2883–2996. Used by II.4.2, II.5.3 and II.D.3. The moment formulas (E.L) behind it
are restated in Part III (lines 4838–4850).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- `ζ = ∑ (1 - x_i) ⟨ξ, e_i⟩²` on the sphere, in the singular frame `e`. -/
theorem lengthDefect_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {ξ : EuclideanSpace ℝ (Fin 7)} (hξ : ‖ξ‖ = 1) :
    lengthDefect u ξ = ∑ i, (1 - x i) * ⟪ξ, e i⟫ ^ 2 := by
  have hrepr : firstHarmonic u ξ = ∑ i, ⟪e i, ξ⟫ • firstHarmonic u (e i) := by
    conv_lhs => rw [← e.sum_repr' ξ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hA : ‖firstHarmonic u ξ‖ ^ 2 = firstHarmonicMass u * ∑ i, x i * ⟪ξ, e i⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hrepr, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i i, ite_eq_left rfl,
        real_inner_comm (e i) ξ]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i j,
        ite_eq_right (fun h => hji h.symm), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnorm1 : ∑ i, ⟪ξ, e i⟫ ^ 2 = 1 := by rw [e.sum_sq_inner_left, hξ]; norm_num
  have hdist : ∑ i, (1 - x i) * ⟪ξ, e i⟫ ^ 2
      = (∑ i, ⟪ξ, e i⟫ ^ 2) - ∑ i, x i * ⟪ξ, e i⟫ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [lengthDefect, normalizedHarmonic, smul_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hs.le, hA]
  rw [show (firstHarmonicMass u)⁻¹ * (firstHarmonicMass u * ∑ i, x i * ⟪ξ, e i⟫ ^ 2)
      = ∑ i, x i * ⟪ξ, e i⟫ ^ 2 from by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]]
  rw [hdist, hnorm1]

/-- The eigenvalues are nonnegative, dominated by `x 0`, and sum to `7`. -/
theorem frame_weights (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ x 0) ∧ ∑ i, x i = 7 := by
  have hdiag : ∀ i, ‖firstHarmonic u (e i)‖ ^ 2 = firstHarmonicMass u * x i := fun i => by
    have := hF.inner_firstHarmonic i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at this; exact this
  refine ⟨fun i => ?_, fun i => hF.antitone (Fin.zero_le i), ?_⟩
  · nlinarith [sq_nonneg ‖firstHarmonic u (e i)‖, hdiag i, hs]
  · have hsum : ∑ i, ‖firstHarmonic u (e i)‖ ^ 2 = firstHarmonicMass u * ∑ i, x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hdiag i
    have hsum7 : ∑ i, ‖firstHarmonic u (e i)‖ ^ 2 = 7 * firstHarmonicMass u := by
      have h := integral_normSq_clm (d := 6) (firstHarmonic u) e
      rw [firstHarmonicMass, h]; push_cast; ring
    rw [hsum] at hsum7
    obtain ⟨s, hsdef⟩ : ∃ s, s = firstHarmonicMass u := ⟨_, rfl⟩
    rw [← hsdef] at hsum7 hs
    have h4 : s * ∑ i, x i = s * 7 := by rw [hsum7]; ring
    exact mul_left_cancel₀ (ne_of_gt hs) h4

/-- `n_j = ‖Π_j u‖²` coordinate by coordinate. -/
theorem degreeMass_eq (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))) (j : ℕ) :
    degreeMass u j = ∑ α, ‖harmonicProj 6 j fun η => u η α‖ ^ 2 := by
  unfold degreeMass
  exact Finset.sum_congr rfl fun α _ => harmonicComponentSq_eq_normSq 6 j _

/-- Reduction of `∫ ζ ⟨u_i, u_j⟩` to the quadratic operator on each coordinate. -/
theorem integral_lengthDefect_inner (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (i j : ℕ) :
    (∫ ξ, lengthDefect u ξ * ⟪harmonicPart u i ξ, harmonicPart u j ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 i fun η => u η α), harmonicProj 6 j fun η => u η α⟫ := by
  have hae : ∀ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 i fun η => u η α), harmonicProj 6 j fun η => u η α⟫
      = ∫ ξ, (∑ m, (1 - x m) * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), e m⟫ ^ 2)
          * (harmonicProj 6 i (fun η => u η α) ξ * harmonicProj 6 j (fun η => u η α) ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) := fun α => by
    rw [inner_eq_integral_of_aeeq _ _
      (coeFn_quadraticOp e (fun i => 1 - x i) (harmonicProj 6 i fun η => u η α))
      Filter.EventuallyEq.rfl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
        (∑ m, (1 - x m) * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), e m⟫ ^ 2)
          * (harmonicProj 6 i (fun η => u η α) ξ * harmonicProj 6 j (fun η => u η α) ξ))
      (sphereMeasure (EuclideanSpace ℝ (Fin 7))) := fun α => by
    refine (L2.integrable_inner (𝕜 := ℝ)
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 i fun η => u η α)) (harmonicProj 6 j fun η => u η α)).congr ?_
    filter_upwards [coeFn_quadraticOp e (fun i => 1 - x i)
      (harmonicProj 6 i fun η => u η α)] with ξ hξ
    rw [RCLike.inner_apply, conj_trivial, hξ]; ring
  rw [Finset.sum_congr rfl fun α _ => hae α, ← integral_finsetSum _ fun α _ => hint α]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2), harmonicPart, harmonicPart,
    PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by
    simp only [RCLike.inner_apply, conj_trivial]; ring

set_option linter.unusedVariables false in
/-- **(E.PL), (E.Q), (E.27) and the lower bound for `θ`.** For a link `u : S⁶ → S^k`, `s > 0` and
`t > 0`, the pairings satisfy `|N_j| ≤ (X / 4) √(q_j q_{j+2})` and `M_j ≤ 2 j q_j / (2 j + 7)` for
`j ≥ 2`; at degree two `N_2² ≤ q_2 q_4 (.098 d + .036 + (.146 + .056 (X - 2)) θ)`; `θ ≥ 0`; and
`θ ≥ 1 - 5 √(d / 6)` when `q_2 ≠ 0`. The second bound is (E.Q) with `θ_j ≥ 0`. -/
theorem degree_coupling {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (∀ j, 2 ≤ j → |(sixHarmonics u x).N j|
      ≤ x 0 / 4 * √((sixHarmonics u x).q j * (sixHarmonics u x).q (j + 2))) ∧
    (∀ j, 2 ≤ j → (sixHarmonics u x).M j
      ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * (sixHarmonics u x).q j) ∧
    (sixHarmonics u x).N 2 ^ 2 ≤ (sixHarmonics u x).q 2 * (sixHarmonics u x).q 4
      * (0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ) ∧
    0 ≤ (sixHarmonics u x).θ ∧
    ((sixHarmonics u x).q 2 ≠ 0 → 1 - 5 * √(spread x / 6) ≤ (sixHarmonics u x).θ) := by
  obtain ⟨hx0, hxX, hx7⟩ := frame_weights hF hs
  obtain ⟨o, ho, hoh1⟩ := exists_one_normSq_proj_one (d := 6) e
  have htpos : 0 < linkEnergy u - 6 := by linarith
  have hoh1' : ∀ χ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (6 + 1)))),
      ‖(sphericalHarmonic 6 1).starProjection χ‖ ^ 2
        = 7 * ∑ k, ⟪χ, sphereMul 6 (e k) o⟫ ^ 2 := fun χ => by rw [hoh1 χ]; norm_num
  obtain ⟨hP1, hP2, hP3, hP4⟩ := ladder_coupling
    (fun i => sphere_harmonicLadder (e.norm_eq_one i)) (sum_sphereMul_basis e)
    (fun i k φ => sphereMul_comm (e i) (e k) φ) ho hoh1' hx0 hxX hx7
    (fun j φ hφ => hasSum_quadraticOp e (fun i => 1 - x i) hφ)
    (φ := fun j α => harmonicProj 6 j fun η => u η α) (fun j α => harmonicProj_mem 6 j _)
    (a := degreeMass u) (M := weightedMass u) (N := weightedPair u)
    (fun j => degreeMass_eq u j)
    (fun j => by
      rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
      exact integral_lengthDefect_inner hF hs j j)
    (fun j => by rw [weightedPair]; exact integral_lengthDefect_inner hF hs j (j + 2))
  -- translation of the `sixHarmonics` entries
  have hqe : ∀ j, j ≠ 1 → (sixHarmonics u x).q j = degreeMass u j / (linkEnergy u - 6) :=
    fun j h => ite_eq_right h
  have hMe : ∀ j, j ≠ 1 → (sixHarmonics u x).M j = weightedMass u j / (linkEnergy u - 6) :=
    fun j h => ite_eq_right h
  have hNe : ∀ j, j ≠ 1 → (sixHarmonics u x).N j = weightedPair u j / (linkEnergy u - 6) :=
    fun j h => ite_eq_right h
  have hdeg : ∀ j, 0 ≤ degreeMass u j := fun j => by
    rw [degreeMass_eq]; exact Finset.sum_nonneg fun α _ => sq_nonneg _
  have hx00 : 0 ≤ x 0 := hx0 0
  have hDeq : spread x = (∑ i, (x i - 1) ^ 2) / 7 := rfl
  -- the second claim (E.Q), needed for `θ ≥ 0`
  have hclaim2 : ∀ j, 2 ≤ j → (sixHarmonics u x).M j
      ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * (sixHarmonics u x).q j := by
    intro j hj
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
    rw [hMe (l + 2) (by omega), hqe (l + 2) (by omega), div_mul_div_comm,
      div_le_div_iff₀ htpos (by positivity)]
    have h := hP2 (l + 1)
    push_cast at h ⊢
    nlinarith [h, htpos, hdeg (l + 2)]
  -- `θ ≥ 0` and the relation `θ a₂ = a₂ - (11/4) M₂`
  have hclaim4 : 0 ≤ (sixHarmonics u x).θ := by
    by_cases hq2 : (sixHarmonics u x).q 2 = 0
    · exact le_of_eq (ite_eq_left hq2).symm
    · rw [show (sixHarmonics u x).θ
          = 1 - 11 * (sixHarmonics u x).M 2 / (4 * (sixHarmonics u x).q 2) from by
        simp only [SixHarmonics.θ, ite_eq_right hq2]]
      have hqpos : 0 < (sixHarmonics u x).q 2 :=
        lt_of_le_of_ne (by rw [hqe 2 (by norm_num)]; exact div_nonneg (hdeg 2) htpos.le)
          (Ne.symm hq2)
      have h2 := hclaim2 2 (by norm_num)
      norm_num at h2
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith [h2, hqpos]
  have hθrel : (sixHarmonics u x).q 2 ≠ 0 →
      (sixHarmonics u x).θ * degreeMass u 2 = degreeMass u 2 - 11 / 4 * weightedMass u 2 := by
    intro hq2
    have hθ : (sixHarmonics u x).θ
        = 1 - 11 * (sixHarmonics u x).M 2 / (4 * (sixHarmonics u x).q 2) := by
      simp only [SixHarmonics.θ, ite_eq_right hq2]
    have hd2 : degreeMass u 2 ≠ 0 := by
      rw [hqe 2 (by norm_num)] at hq2; exact fun h => hq2 (by rw [h, zero_div])
    rw [hθ, hMe 2 (by norm_num), hqe 2 (by norm_num)]
    field_simp
  refine ⟨fun j hj => ?_, hclaim2, ?_, hclaim4, fun hq2 => ?_⟩
  · -- claim 1: `|N_j| ≤ (X/4) √(q_j q_{j+2})`
    rw [hNe j (by omega), hqe j (by omega), hqe (j + 2) (by omega)]
    have hsq : (weightedPair u j / (linkEnergy u - 6)) ^ 2
        ≤ (x 0 / 4) ^ 2 * (degreeMass u j / (linkEnergy u - 6)
          * (degreeMass u (j + 2) / (linkEnergy u - 6))) := by
      rw [div_pow, div_mul_div_comm, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hP1 j, sq_nonneg (linkEnergy u - 6), hdeg j, hdeg (j + 2), sq_nonneg (x 0)]
    calc |weightedPair u j / (linkEnergy u - 6)|
        ≤ √((x 0 / 4) ^ 2 * (degreeMass u j / (linkEnergy u - 6)
            * (degreeMass u (j + 2) / (linkEnergy u - 6)))) := Real.abs_le_sqrt hsq
      _ = x 0 / 4 * √(degreeMass u j / (linkEnergy u - 6)
            * (degreeMass u (j + 2) / (linkEnergy u - 6))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  · -- claim 3: `N_2² ≤ q_2 q_4 (…θ)`
    by_cases hq2 : (sixHarmonics u x).q 2 = 0
    · -- then `q_2 = 0`, so `N_2 = 0` and both sides vanish
      have hd2 : degreeMass u 2 = 0 := by
        rw [hqe 2 (by norm_num)] at hq2
        exact (div_eq_zero_iff.mp hq2).resolve_right htpos.ne'
      have hN20 : (sixHarmonics u x).N 2 = 0 := by
        rw [hNe 2 (by norm_num)]
        have := hP1 2
        rw [hd2, zero_mul, mul_zero] at this
        have : weightedPair u 2 = 0 := by nlinarith [this, sq_nonneg (weightedPair u 2)]
        rw [this, zero_div]
      rw [hN20, hq2]; simp
    · have h3 := hP3 (sixHarmonics u x).θ hclaim4 (hθrel hq2)
      rw [hNe 2 (by norm_num), hqe 2 (by norm_num), hqe 4 (by norm_num), hDeq, div_pow,
        div_mul_div_comm, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h3, sq_nonneg (linkEnergy u - 6), htpos]
  · -- claim 5: `θ ≥ 1 - 5 √(d/6)`
    have hqpos : 0 < degreeMass u 2 := by
      rw [hqe 2 (by norm_num)] at hq2
      exact lt_of_le_of_ne (hdeg 2) (fun h => hq2 (by rw [← h, zero_div]))
    have hrel := hθrel hq2
    rw [hDeq]
    nlinarith [hP4, hrel, hqpos]

end HarmonicMap
