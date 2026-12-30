module

public import HarmonicMap.SixSphere.SelfEnergy
public import HarmonicMap.SixSphere.SelfNormalization

/-!
# III.1.3: the first range for the energy and the singular values

The tests from II.1.3 also apply in target dimension six. Here we use them with
the projection bounds (14)–(15) and the self-map mean bound (11) to prove (20)–(21).
All sums run over the seven singular directions, including those of singular value zero.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Last step of (21). The vector `(2.963, 2.573, 1.464, 0, …)` majorizes `x`. -/
theorem self_spread_lt {x : Fin 7 → ℝ} (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 7) (h1 : x 0 ≤ 2.963) (h2 : x 0 + x 1 ≤ 5.536) :
    spread x < 1.51 := by
  have h01 := hx (show (0 : Fin 7) ≤ 1 by decide)
  have h12 := hx (show (1 : Fin 7) ≤ 2 by decide)
  have tail : ∀ i : Fin 7, 2 ≤ i → x i ^ 2 ≤ x 2 * x i := fun i hi => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hx hi) (h0 i)
  have h3 := mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h1)
  have h4 := mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr h2)
  simp only [spread, Fin.sum_univ_seven] at hs ⊢
  have h5 := congrArg (fun t => x 2 * t) hs
  have h6 : x 0 + x 1 + x 2 ≤ 7 := by linarith only [hs, h0 3, h0 4, h0 5, h0 6]
  linarith only [hs, h1, h2, h3, h4, h5, h6, tail 3 (by decide), tail 4 (by decide),
    tail 5 (by decide), tail 6 (by decide)]

-- Pass the two matched tests to the scalar argument in the range where it is needed.
private theorem self_energy_and_mass {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hE : 6 < linkEnergy u) (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2)
    (hBt : ‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6) < 0.2)
    (e b : OrthonormalBasis (Fin 7) ℝ 𝔼) {l : Fin 7 → ℝ}
    (hanti : Antitone l) (hl : ∀ i, 0 ≤ l i)
    (hA : ∀ i, firstHarmonic u (e i) = √(l i) • b i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (b i) = √(l i) • e i)
    (hin : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0)
    (hls : ∑ i, l i = 7 * firstHarmonicMass u)
    (h1 : l 0 < 0.2943 * linkEnergy u) (h2 : l 0 + l 1 < 0.55 * linkEnergy u) :
    linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6 < 1.8 ∧ 0.704 < firstHarmonicMass u := by
  have hs := hu.toIsSmoothLink
  have hgap := (energy_splitting hs).2.1
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  rw [div_lt_iff₀ (sub_pos.mpr hE)] at hBt
  have hμ : ‖sphereAverage u‖ ^ 2 / (1 - ‖sphereAverage u‖ ^ 2)
      ≤ (linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6) / 11 := by
    field_simp
    linarith only [hBt]
  rcases lt_or_ge (linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6) 1.55 with hr | hr
  · refine ⟨by linarith only [hr], ?_⟩
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hc] at hr
    linarith only [hr, hgap, hBt]
  let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure 𝔼)
  let m := fun i => ⟪sphereAverage u, b i⟫ ^ 2
  let R := fun i => residualMass u (b i)
  let X := fun i => residualExcess u (b i)
  have hG : ∀ i, 0 ≤ G i := fun i => integral_nonneg fun _ => sq_nonneg _
  have hm : ∑ i, m i ≤ ‖sphereAverage u‖ ^ 2 := by
    have h := b.orthonormal.sum_inner_products_le (sphereAverage u) (s := Finset.univ)
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have ha : ∀ i, ‖(firstHarmonic u).adjoint (b i)‖ ^ 2 = l i := fun i => by
    rw [hA', norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hl i)]
  have hmean := (projection_bounds le_rfl hu hE.le).2.2.2
  have hE0 : 0 < linkEnergy u := by linarith only [hE]
  obtain ⟨hzero, h16⟩ := first_test_scalar (by decide) hu e hin hl (G := G) (fun _ => rfl)
    (by positivity) hmean
  let g := 37.5 - 4 * linkEnergy u - 4725 / 146 * ‖sphereAverage u‖ ^ 2
  let M := fun i => 5.5 + l i + G i + 5 * m i + 9 * R i + 0.2 * X i
  obtain ⟨hg, h17⟩ := second_test_scalar (by decide) hu e b.orthonormal hl hA hA'
    (g := g) (M := M) (by unfold g; push_cast; ring)
    (fun i => by dsimp only [M, G, m, R, X]; push_cast; ring) rfl
  have hn : linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6 < 1.8 ∧
      ‖sphereAverage u‖ ^ 2 / (1 - ‖sphereAverage u‖ ^ 2) < 0.10 := by
    refine self_bounds_of_tests (G := G) (m := m) (R := R) (X := X) (M := M) (g := g)
      hB hc hr hμ hanti hl hls hgap h1 h2 hG (fun _ => sq_nonneg _)
      (fun _ => residualMass_nonneg _) (fun _ => residualExcess_nonneg hs.contDiffOn _)
      ?_ hm ?_ ?_ rfl hg (fun _ => rfl) rfl ?_ hzero ?_
    · intro w w0 w1 w3
      have h := sum_weight_conformalMass_le_of_six_le le_rfl hu e w0 w1 w3
      norm_num at h ⊢
      exact h
    · intro i
      have h := height_nonneg hu (b.norm_eq_one i)
      rw [ha] at h
      exact h
    · have h := sum_height_eq hs b
      simp only [ha] at h
      norm_num at h ⊢
      exact h.le
    · norm_num at h17 ⊢
      exact h17
    · norm_num at h16 ⊢
      exact h16
  refine ⟨hn.1, ?_⟩
  obtain ⟨hr', hμ'⟩ := hn
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hc] at hr'
  rw [div_lt_iff₀ hc] at hμ'
  linarith only [hr', hμ', hgap]

/-- **III.1.1 and III.1.3, (20)–(21).** Retain both ordered singular frames for the
diagonal tests in (DI), including the forward and adjoint equations at zero axes. -/
theorem isometry_or_matched_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.2 ∧
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.963 ∧ spread x < 1.51 := by
  rcases isometry_or_energy_bounds_self hu hnc with h | ⟨hE, hmean, ha, -⟩
  · exact Or.inl h
  right
  have hBt := hmean.trans_lt ha
  have hs := hu.toIsSmoothLink
  have hc := defect_pos 6 6 u hs hnc
  obtain ⟨e, b, l, hanti, hl, hA, hA'⟩ := exists_matched_frames (le_refl 7)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 7))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 7)) (firstHarmonic u)
  have hin : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ =
      if i = j then l i else 0 := by
    intro i j
    rw [hA, hA, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Real.mul_self_sqrt (hl i)]
    · rw [ite_eq_right hij, ite_eq_right fun h => hij (Fin.castLE_injective _ h),
        mul_zero, mul_zero]
  have hln : ∀ i, ‖firstHarmonic u (e i)‖ ^ 2 = l i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hin, ite_eq_left rfl]
  have hls : ∑ i, l i = 7 * firstHarmonicMass u := by
    rw [firstHarmonicMass, integral_normSq_clm (d := 6) (firstHarmonic u) e]
    simp only [hln]
    push_cast
    ring
  obtain ⟨-, p1, p2, -⟩ := projection_bounds le_rfl hu hE.le
  have h1 := p1 (e 0) (e.norm_eq_one 0)
  have h2 := p2 (e 0) (e 1) (e.norm_eq_one 0) (e.norm_eq_one 1) (e.inner_eq_zero (by decide))
  rw [hln] at h1
  rw [hln, hln] at h2
  obtain ⟨hr, hs1⟩ := self_energy_and_mass hu hE hc hBt e b hanti hl hA hA' hin hls h1 h2
  have hgap := (energy_splitting hs).2.1
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  set E := linkEnergy u
  set s := firstHarmonicMass u
  set B := ‖sphereAverage u‖ ^ 2
  have hs0 : 0 < s := by linarith only [hs1]
  have ht : 0 < E - 6 := sub_pos.mpr hE
  have hn := hr
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hc] at hn
  have hEs : E < 10.065 * s := by linarith only [hn, hgap, hs0]
  let x := fun i => l i / s
  have hx : Antitone x := fun _ _ hij => div_le_div_of_nonneg_right (hanti hij) hs0.le
  have hx0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (hl i) hs0.le
  have hx7 : ∑ i, x i = 7 := by
    dsimp [x]
    rw [← Finset.sum_div, hls, mul_div_cancel_right₀ _ hs0.ne']
  have hx1 : x 0 < 2.963 := (div_lt_iff₀ hs0).mpr (by linarith only [hEs, h1, hs0])
  have hx2 : x 0 + x 1 ≤ 5.536 := by
    dsimp [x]
    rw [← add_div, div_le_iff₀ hs0]
    linarith only [hEs, h2, hs0]
  refine ⟨e, b, fun i => √(l i), x, ⟨?_, hx⟩, fun _ _ hij => Real.sqrt_le_sqrt (hanti hij),
    fun _ => Real.sqrt_nonneg _, hA, hA', hx0, hx7, hr, ht, ?_, div_nonneg hB ht.le, hBt,
    ?_, hs1, ?_, hx1, self_spread_lt hx hx0 hx7 hx1.le hx2⟩
  · intro i j
    rw [hin]
    dsimp [x]
    rw [mul_div_cancel₀ _ hs0.ne']
  · change E - 6 < 1.8
    linarith only [hn, hB]
  · change (E - 6 + 6 * B) / s < 2.323
    rw [div_lt_iff₀ hs0]
    linarith only [hn, hgap, hs0]
  · change (1 - s) / s ≤ (E - 6) / s * (1 / 8 + 1.75 * (B / (E - 6)))
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0, mul_add, mul_left_comm (E - 6),
      mul_div_cancel₀ _ ht.ne']
    linarith only [hgap]

/-- **III.1.3, (20)–(21).** In the nonorthogonal case the normalized first harmonic
has positive mass and bounded spread. The first singular direction has index zero. -/
theorem isometry_or_initial_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (x : Fin 7 → ℝ), IsSingularFrame u e x ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.2 ∧
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.963 ∧ spread x < 1.51 := by
  rcases isometry_or_matched_bounds_self hu hnc with h | ⟨e, _, _, x, hF, -, -, -, -, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, x, hF, hb⟩

end HarmonicMap
