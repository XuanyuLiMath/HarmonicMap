module

public import HarmonicMap.Link.Defect
public import HarmonicMap.Link.Rigidity
public import HarmonicMap.LinearAlgebra.RectangularFrames
public import HarmonicMap.SixSphere.ConformalMass
public import HarmonicMap.SixSphere.InitialFinal
public import HarmonicMap.SixSphere.InitialScalar
public import HarmonicMap.SixSphere.MatchedScalars

/-!
# II.1: the first harmonic in higher target dimensions

`main.tex` lines 885–1208. The mean bound (E.4) gives the dichotomy at `E = 6` and `μ ≤ .073 r`;
the two matched tests, in a singular frame of the first harmonic, exclude `r ≥ 4/3`
(`normalized_energy_lt`); the projection bounds of II.A.3 and `r < 4/3` give the rest of (E.1).
-/

open MeasureTheory Metric Matrix
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The energy, the mean and the first harmonic: `6 c ≤ E`, `8 (c - s) ≤ E - 6 c` and `s ≤ c` for
`c = 1 - |ū|²`. -/
theorem energy_splitting (hu : IsSmoothLink 6 k u) :
    0 ≤ linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) ∧
      8 * (1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u)
        ≤ linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) ∧
      firstHarmonicMass u ≤ 1 - ‖sphereAverage u‖ ^ 2 := by
  have h1 := energy_defect_ge 6 u hu.contDiffOn
  have h3 := sphere_pythagoras 6 u hu.contDiffOn
  have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
    have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
      rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
    simp only [h5]; simp
  have h6 : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
  have h7 : ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u := rfl
  have h8 : 0 ≤ ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  rw [h4, h6] at h1
  rw [h4, h7] at h3
  push_cast at h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`r < 4/3`** (`main.tex` lines 1026–1200): the two matched tests exclude `E ≥ (22/3) c`. -/
theorem normalized_energy_lt (hk : 7 ≤ k) (hu : IsStableLink 6 k u) (hE : 6 < linkEnergy u)
    (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2)
    (hμ : ‖sphereAverage u‖ ^ 2 / (1 - ‖sphereAverage u‖ ^ 2)
      ≤ 0.073 * (linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)}
    {l : Fin 7 → ℝ} (hanti : Antitone l) (hl : ∀ i, 0 ≤ l i)
    (hA : ∀ i, firstHarmonic u (e i) = √(l i) • b (Fin.castLE (by omega) i))
    (hA' : ∀ i, (firstHarmonic u).adjoint (b (Fin.castLE (by omega) i)) = √(l i) • e i)
    (hls : ∑ i, l i = 7 * firstHarmonicMass u) :
    linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) - 6 < 4 / 3 := by
  have hs := hu.toIsSmoothLink
  have hE6 : 6 ≤ linkEnergy u := hE.le
  have hk6 : 6 ≤ k := by omega
  obtain ⟨-, p1, p2, p3⟩ := projection_bounds hk6 hu hE6
  obtain ⟨-, q2, -⟩ := energy_splitting hs
  set ι : Fin 7 → Fin (k + 1) := Fin.castLE (by omega) with hι
  have hιi : Function.Injective ι := Fin.castLE_injective _
  have hb : Orthonormal ℝ fun i => b (ι i) := b.orthonormal.comp ι hιi
  have hAA : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0 := by
    intro i j
    rw [hA, hA, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Real.mul_self_sqrt (hl i)]
    · rw [ite_eq_right hij, ite_eq_right fun h => hij (hιi h), mul_zero, mul_zero]
  have hAn : ∀ i, ‖firstHarmonic u (e i)‖ ^ 2 = l i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hAA, ite_eq_left rfl]
  have hAn' : ∀ i, ‖(firstHarmonic u).adjoint (b (ι i))‖ ^ 2 = l i := fun i => by
    rw [hA', norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hl i)]
  have hB0 : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have hheight := fun i => height_nonneg hu (b.norm_eq_one i)
  have hhsum := sum_height_eq hs b
  have hmass := fun (w : Fin 7 → ℝ) h0 h1 hw =>
    sum_weight_conformalMass_le hk hu e (w := w) h0 h1 hw
  have hbessel : ∑ i, ⟪sphereAverage u, b (ι i)⟫ ^ 2 ≤ ‖sphereAverage u‖ ^ 2 := by
    have h := hb.sum_inner_products_le (sphereAverage u) (s := Finset.univ)
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  obtain ⟨g0, g1⟩ := second_test_scalar (by omega : 4 ≤ k) hu e hb hl hA hA' rfl (fun i => rfl) rfl
  have hfirst := fun z hz0 hz => first_test_scalar (by omega : 4 ≤ k) hu e hAA hl
    (G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) (fun i => rfl)
    (z := z) hz0 hz
  have hGn : ∀ i, 0 ≤ ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := fun i =>
    integral_nonneg fun ξ => sq_nonneg _
  have hRn : ∀ i, 0 ≤ residualMass u (b (ι i)) := fun i => residualMass_nonneg _
  have hXn : ∀ i, 0 ≤ residualExcess u (b (ι i)) := fun i => residualExcess_nonneg hs.contDiffOn _
  by_contra hr
  rw [not_lt] at hr
  refine exclusion_of_unnormalized hk hB0 hc hr hμ hanti hl hls q2
    (by rw [← hAn 0]; exact p1 (e 0) (e.norm_eq_one 0))
    (by
      rw [← hAn 0, ← hAn 1]
      exact p2 (e 0) (e 1) (e.norm_eq_one 0) (e.norm_eq_one 1) (e.inner_eq_zero (by decide)))
    hGn (fun i => sq_nonneg _) hRn hXn hmass hbessel (fun i => ?_) ?_ rfl g0 (fun i => rfl) rfl g1
    (hfirst (‖sphereAverage u‖ ^ 2 + 0.055 * linkEnergy u) (by positivity) p3).1
    (fun _ => (hfirst (‖sphereAverage u‖ ^ 2 + 0.055 * linkEnergy u) (by positivity) p3).2)
  · have h := hheight (ι i)
    rw [hAn'] at h
    exact h
  · rw [← hhsum]
    have h : ∑ i, (6.25 * (1 - ‖sphereAverage u‖ ^ 2) - linkEnergy u + 47 / 28 * l i
        + 35.75 * residualMass u (b (ι i)) + 3 * residualExcess u (b (ι i)))
        = ∑ α ∈ Finset.univ.map ⟨ι, hιi⟩, (6.25 * (1 - ‖sphereAverage u‖ ^ 2) - linkEnergy u
          + 47 / 28 * ‖(firstHarmonic u).adjoint (b α)‖ ^ 2 + 35.75 * residualMass u (b α)
          + 3 * residualExcess u (b α)) := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Function.Embedding.coeFn_mk, hAn']
    rw [h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hheight i

/-- **Chapter II.1.** Let `k ≥ 7` and let `u : S⁶ → S^k` be a nonconstant stable link. Either
`u = A ξ` is an isometric embedding, or there is a singular frame for which the bounds (E.1) hold;
in particular `t = E - 6 > 0`. -/
theorem isometry_or_initialBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin O ξ) ∨
    ∃ (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ),
      IsSingularFrame u e x ∧ (sixScalars u x).InitialBounds := by
  have hs := hu.toIsSmoothLink
  have hj : (1 : ℝ) ≤ (k : ℝ) - 6 := by
    have : (7 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc : 0 < 1 - ‖sphereAverage u‖ ^ 2 := defect_pos 6 k u hs hnc
  have hB0 : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have hE0 : 0 ≤ linkEnergy u := integral_nonneg fun ξ => gradNormSq_nonneg _ _
  obtain ⟨hT0, hs8, hsc⟩ := energy_splitting hs
  have hmean := energy_mean_le hk hu
  rcases le_or_gt (linkEnergy u) 6 with hE | hE
  · left
    have h1 := energy_eq_of_le_six hj hB0 hc hE0 hE hT0 hmean
    refine orthogonal_of_affine 6 k (by norm_num) u hs hu.harmonic hc ?_
    refine eq_affine_of_energy_le 6 u hs.contDiffOn ?_
    have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
        rw [mem_sphere_zero_iff_norm.mp (hs.mapsTo_sphere ξ ξ.2), one_pow]
      simp only [h5]; simp
    rw [h4]
    push_cast
    exact h1
  · right
    obtain ⟨hμ, hBt⟩ := mean_scalar hj hB0 rfl hc rfl hT0 hE hmean
    obtain ⟨e, b, l, hanti, hl, hA, hA'⟩ := exists_matched_frames (by omega : 7 ≤ k + 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 7))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k + 1)) (firstHarmonic u)
    have hin : ∀ i j,
        ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0 := by
      intro i j
      rw [hA, hA, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Real.mul_self_sqrt (hl i)]
      · rw [ite_eq_right hij, ite_eq_right fun h => hij (Fin.castLE_injective _ h), mul_zero,
          mul_zero]
    have hls : ∑ i, l i = 7 * firstHarmonicMass u := by
      have h := integral_normSq_clm (d := 6) (firstHarmonic u) e
      have h2 : ∑ i, ‖firstHarmonic u (e i)‖ ^ 2 = ∑ i, l i :=
        Finset.sum_congr rfl fun i _ => by rw [← real_inner_self_eq_norm_sq, hin, ite_eq_left rfl]
      rw [h2] at h
      rw [firstHarmonicMass, h]
      push_cast; ring
    have hr := normalized_energy_lt hk hu hE hc hμ hanti hl hA hA' hls
    obtain ⟨-, p1, p2, -⟩ := projection_bounds (by omega : 6 ≤ k) hu hE.le
    have hs0 : 0 < firstHarmonicMass u := by
      have h : linkEnergy u / (1 - ‖sphereAverage u‖ ^ 2) < 22 / 3 := by linarith
      rw [div_lt_iff₀ hc] at h
      linarith
    have hsx : ∀ i, firstHarmonicMass u * (l i / firstHarmonicMass u) = l i := fun i =>
      mul_div_cancel₀ _ hs0.ne'
    have hx : Antitone fun i => l i / firstHarmonicMass u := fun i j hij =>
      div_le_div_of_nonneg_right (hanti hij) hs0.le
    have hx0 : ∀ i, 0 ≤ l i / firstHarmonicMass u := fun i => div_nonneg (hl i) hs0.le
    have hx7 : ∑ i, l i / firstHarmonicMass u = 7 := by
      rw [← Finset.sum_div, hls]; field_simp
    have hln : ∀ i, ‖firstHarmonic u (e i)‖ ^ 2 = l i := fun i => by
      rw [← real_inner_self_eq_norm_sq, hin, ite_eq_left rfl]
    have h1 := p1 (e 0) (e.norm_eq_one 0)
    have h2 := p2 (e 0) (e 1) (e.norm_eq_one 0) (e.norm_eq_one 1) (e.inner_eq_zero (by decide))
    rw [hln] at h1
    rw [hln, hln] at h2
    rw [← hsx 0] at h1
    rw [← hsx 0, ← hsx 1] at h2
    obtain ⟨f1, f2, f3, f4, f5⟩ := initial_final (x := fun i => l i / firstHarmonicMass u) hc hx hx0
      hx7 hE hr hμ hs8 h1 h2
    have ht : linkEnergy u - 6 + 6 = linkEnergy u := by ring
    refine ⟨e, fun i => l i / firstHarmonicMass u, ⟨fun i j => ?_, hx⟩, ?_⟩
    · rw [hin, hsx]
    · exact
        { B_nonneg := hB0
          s_add_B_le := by change firstHarmonicMass u + ‖sphereAverage u‖ ^ 2 ≤ 1; linarith
          x_nonneg := hx0
          sum_x := hx7
          t_pos := sub_pos.mpr hE
          eStar_lt := hBt
          r_lt := by
            change (linkEnergy u - 6 + 6) / (1 - ‖sphereAverage u‖ ^ 2) - 6 < 4 / 3
            rw [ht]; exact hr
          l_zero_lt := by
            change _ < 0.2943 * (linkEnergy u - 6 + 6)
            rw [ht]; exact h1
          l_prefix_lt := by
            change _ < 0.55 * (linkEnergy u - 6 + 6)
            rw [ht]; exact h2
          s_gt := f1
          w_lt := f2
          Z₀_lt := f3
          X_lt := f4
          spread_lt := f5 }

end HarmonicMap
