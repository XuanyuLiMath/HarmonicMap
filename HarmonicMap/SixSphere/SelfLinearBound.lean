module

public import HarmonicMap.SixSphere.CoreUses
public import HarmonicMap.SixSphere.Projection
public import HarmonicMap.SixSphere.DegreeSums

/-!
# The linear bound in the initial self-map range

III.1.8, `main.tex` lines 6123–6140. Use the combined mass of degrees zero
and two in the multiplication estimate, then eliminate the first harmonic
of the chosen axis by the target projection estimate.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- The equal weights on degrees zero and two give `7/3` after normalizing the axis. -/
private theorem self_ladder_one {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]
    {m : 𝓗 →L[ℝ] 𝓗} (hm : HarmonicLadder 6 H m) (U : 𝓗) :
    ‖(H 1).starProjection (m U)‖ ^ 2 ≤
      1 / 3 * (‖(H 0).starProjection U‖ ^ 2 + ‖(H 2).starProjection U‖ ^ 2) := by
  let q := (H 1).starProjection (m U)
  have hq : q ∈ H 1 := (H 1).starProjection_apply_mem (m U)
  obtain ⟨p, hp, r, hr, hpr, hid⟩ := hm.succ 0 q hq
  push_cast at hid
  have hr7 : ‖r‖ ^ 2 ≤ 1 / 7 * ‖q‖ ^ 2 := by
    refine HarmonicLadder.sq_le_of_adjoint (φ := q) (q := r) (n := ‖m r‖) (by norm_num) ?_ ?_
    · have he : ⟪q, m r⟫ = ‖r‖ ^ 2 := by
        rw [← hm.symm q r, hpr, inner_add_left, hm.inner_eq_zero hp hr (by norm_num), zero_add,
          real_inner_self_eq_norm_sq]
      rw [← he]
      exact real_inner_le_norm _ _
    · have h := (hm.zero r hr).2
      push_cast at h
      linarith only [h]
  have hqU : ‖q‖ ^ 2 = ⟪p, U⟫ + ⟪r, U⟫ := by
    rw [← inner_add_left, ← hpr, hm.symm q U, HarmonicLadder.inner_eq_inner_proj hq]
    exact (real_inner_self_eq_norm_sq q).symm
  have hbound {j : ℕ} {v : 𝓗} (hv : v ∈ H j) :
      6 * ⟪v, U⟫ ≤ 9 * ‖v‖ ^ 2 + ‖(H j).starProjection U‖ ^ 2 := by
    have h : ⟪v, U⟫ ≤ ‖v‖ * ‖(H j).starProjection U‖ :=
      (le_abs_self _).trans (HarmonicLadder.abs_inner_le_proj hv U)
    linarith only [h, sq_nonneg (3 * ‖v‖ - ‖(H j).starProjection U‖)]
  change ‖q‖ ^ 2 ≤ _
  linarith only [hqU, hbound hp, hbound hr, hr7, hid]

private theorem self_degree_one_mul {g : 𝔼 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) {b : 𝔼} (hb : ‖b‖ = 1) :
    harmonicComponentSq 6 1 (fun ξ => ⟪ξ, b⟫ * g ξ)
      ≤ 1 / 3 * (harmonicComponentSq 6 0 g + harmonicComponentSq 6 2 g) := by
  have hm : MemLp (fun ξ : sphere (0 : 𝔼) 1 => g ξ) 2 (sphereMeasure 𝔼) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  let Φ := hm.toLp (fun ξ : sphere (0 : 𝔼) 1 => g ξ)
  have hae : (fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), b⟫ * g ξ : ℝ))
      =ᵐ[sphereMeasure 𝔼] ⇑(sphereMul 6 b Φ) := (sphereMul_toLp (d := 6) b hm).symm
  rw [harmonicComponentSq_eq_normSq 6 1 (fun ξ => ⟪ξ, b⟫ * g ξ),
    harmonicComponentSq_eq_normSq 6 0 g, harmonicComponentSq_eq_normSq 6 2 g,
    harmonicProj_of_ae_eq hae, harmonicProj_of_ae_eq (j := 0) hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (j := 2) hm.coeFn_toLp.symm]
  exact self_ladder_one (sphere_harmonicLadder (d := 6) hb) Φ

/-- Sum the degree gap of `⟨ξ,b⟩ u` over the target coordinates. -/
private theorem self_axis_gap (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼} (hb : ‖b‖ = 1) :
    8 - 2 * ‖firstHarmonic u b‖ ^ 2 - 8 * (7 / 3 * (degreeMass u 0 + degreeMass u 2))
      ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼) := by
  let f := fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), b⟫ : ℝ)
  let E := fun ξ : sphere (0 : 𝔼) 1 => gradNormSq (homExt u) ξ
  let W := fun ξ => 15 * f ξ ^ 2 - 1 - E ξ * f ξ ^ 2
  have cf : Continuous f := continuous_subtype_val.inner continuous_const
  have ce : Continuous E :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq hu.contDiffOn)
  have cw : Continuous W :=
    ((continuous_const.mul (cf.pow 2)).sub continuous_const).sub (ce.mul (cf.pow 2))
  have cy (i : Fin 7) : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ i :=
    continuous_sphere_restrict (contDiffOn_homExt_coord hu i).continuousOn
  have hi (i : Fin 7) :
      ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼)
        ≤ 2 / 7 * (firstHarmonic u b i) ^ 2 + 8 / 3 *
          (harmonicComponentSq 6 0 (fun ξ => u ξ i) +
            harmonicComponentSq 6 2 (fun ξ => u ξ i)) := by
    let c : 𝔼 := EuclideanSpace.single i 1
    have hc (v : 𝔼) : ⟪v, c⟫ = v i := by simp [c, EuclideanSpace.inner_single_right]
    obtain ⟨hsm, hgrad⟩ := integral_gradNormSq_linear_mul_height hu hharm b 0 c
    simp only [hc, zero_add, hb, one_pow] at hsm hgrad
    have hgap := energy_ge_two_degrees hsm
    have hmean := sphere_integral_inner_mul_inner hu.contDiffOn b c
    simp only [hc] at hmean
    push_cast at hmean
    rw [hgrad, harmonicComponentSq_zero hsm, hmean] at hgap
    have hmul := self_degree_one_mul (contDiffOn_homExt_coord hu i) hb
    have he : ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼) =
        14 * (∫ ξ, (f ξ * u ξ i) ^ 2 ∂(sphereMeasure 𝔼))
        - ∫ ξ, (u ξ i) ^ 2 * (f ξ ^ 2 * E ξ + (1 - f ξ ^ 2)) ∂(sphereMeasure 𝔼) := by
      have i₁ : Integrable (fun ξ => 14 * (f ξ * u ξ i) ^ 2) (sphereMeasure 𝔼) :=
        integrable_sphere_of_continuous 6 _ (continuous_const.mul ((cf.mul (cy i)).pow 2))
      have i₂ : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
          (u ξ i) ^ 2 * (f ξ ^ 2 * E ξ + (1 - f ξ ^ 2)))
          (sphereMeasure 𝔼) := integrable_sphere_of_continuous 6 _
        (((cy i).pow 2).mul (((cf.pow 2).mul ce).add (continuous_const.sub (cf.pow 2))))
      rw [← integral_const_mul, ← integral_sub i₁ i₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [W]
      ring
    rw [he]
    dsimp only [f, E]
    linarith only [hgap, hmul]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have hs : (∑ i, ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼)) =
      ∫ ξ, W ξ ∂(sphereMeasure 𝔼) := by
    have iw (i : Fin 7) : Integrable (fun ξ => W ξ * (u ξ i) ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (cw.mul ((cy i).pow 2))
    rw [← integral_finsetSum _ (fun i _ => iw i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, mul_one]
  have hm : ∫ ξ, f ξ ^ 2 ∂(sphereMeasure 𝔼) = 1 / 7 := by
    have h' := sphere_inner_moment 6 b b
    simp only [← pow_two, real_inner_self_eq_norm_sq, hb] at h'
    exact h'.trans (by norm_num)
  have hw : ∫ ξ, W ξ ∂(sphereMeasure 𝔼) =
      8 / 7 - ∫ ξ, E ξ * f ξ ^ 2 ∂(sphereMeasure 𝔼) := by
    have i₁ : Integrable (fun ξ => 15 * f ξ ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cf.pow 2))
    have i₂ : Integrable (fun ξ => E ξ * f ξ ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (ce.mul (cf.pow 2))
    have i₃ : Integrable (fun ξ => 15 * f ξ ^ 2 - 1) (sphereMeasure 𝔼) :=
      i₁.sub (integrable_const _)
    unfold W
    rw [integral_sub i₃ i₂, integral_sub i₁ (integrable_const _),
      integral_const_mul, hm, integral_const, probReal_univ, one_smul]
    ring
  rw [hs, hw, Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    ← Finset.mul_sum, Finset.sum_add_distrib] at h
  dsimp only [E, f] at h
  unfold degreeMass
  linarith only [h]

/-- Weighted Cauchy–Schwarz along `A b`, including the case of a zero axis. -/
private theorem self_axis_cauchy (hu : IsStableLink 6 6 u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (b : 𝔼) :
    36 / 49 * ‖firstHarmonic u b‖ ^ 2 ≤
      0.394 * 7.8 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼) := by
  have hM : 0 ≤ ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼) :=
    integral_nonneg fun ξ => mul_nonneg (gradNormSq_nonneg _ _) (sq_nonneg _)
  rcases eq_or_ne (firstHarmonic u b) 0 with h0 | h0
  · rw [h0, norm_zero]
    linarith only [hM]
  have hn := norm_pos_iff.mpr h0
  let c := ‖firstHarmonic u b‖⁻¹ • firstHarmonic u b
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have he : ⟪firstHarmonic u b, c⟫ = ‖firstHarmonic u b‖ := by
    unfold c
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have cE := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have cy := continuous_inner_const hu.contDiffOn c
  have cf : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), b⟫ : ℝ) := by fun_prop
  have h := sq_integral_le_of_sq_le (μ := sphereMeasure 𝔼)
    (h := fun ξ => gradNormSq (homExt u) ξ * (⟪u ξ, c⟫ * ⟪(ξ : 𝔼), b⟫))
    (f := fun ξ => gradNormSq (homExt u) ξ * ⟪u ξ, c⟫ ^ 2)
    (g := fun ξ => gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2)
    (integrable_sphere_of_continuous 6 _ (cE.mul (cy.mul cf)))
    (integrable_sphere_of_continuous 6 _ (cE.mul (cy.pow 2)))
    (integrable_sphere_of_continuous 6 _ (cE.mul (cf.pow 2)))
    (fun ξ => mul_nonneg (gradNormSq_nonneg _ _) (sq_nonneg _))
    (fun ξ => mul_nonneg (gradNormSq_nonneg _ _) (sq_nonneg _)) fun ξ => le_of_eq (by ring)
  rw [integral_gradNormSq_mul_inner_mul_inner hu.toIsSmoothLink hu.harmonic b c, he] at h
  push_cast at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((projection_energy_lt le_rfl hu ht.le hc).le.trans (show 0.394 * linkEnergy u ≤
      0.394 * 7.8 by linarith only [ht'])) hM)
  linarith only [h]

/-- **III.1.8**, the denominator `69.5` in (FM) for both initial comparisons. -/
theorem isLinearBound_self (hu : IsStableLink 6 6 u) (hs : 0.704 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8) : IsLinearBound u 6 69.5 := by
  refine isLinearBound_of_unit (c₀ := 1) (by norm_num) (fun b hb => ?_) (by norm_num)
  obtain ⟨hsum, -, -, h₁, hnn⟩ := degreeMass_sums hu.toIsSmoothLink
  have h := sum_le_hasSum (Finset.range 3) (fun j _ => hnn j) hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₁] at h
  linarith only [hs, h, self_axis_gap hu.toIsSmoothLink hu.harmonic hb,
    self_axis_cauchy hu ht ht' b]

end HarmonicMap
