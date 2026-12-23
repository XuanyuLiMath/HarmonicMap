module

public import HarmonicMap.LinearAlgebra.PlaneRotation
public import HarmonicMap.SixSphere.ProjectionTrace
public import HarmonicMap.Sphere.Defect

/-!
# II.A.3: the matched projection estimates

`main.tex` lines 2831–2875 and II.1.2. **Shared with Part III:** `k ≥ 6` is allowed, and for `k = 6`
these are equations (14) and (15) of chapter 1 (lines 4585–4613).

(E.A6) is `projection_inequality`. A source axis `e` is paired with the target axis `A e / |A e|`
(`axis_bounds`). The paper takes singular axes of `A`; here `e` is any unit vector, and an
orthonormal pair is rotated in its plane so that the two images are orthogonal.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- (E.A6) for one target direction. -/
theorem projection_inequality_one (hk : 6 ≤ k) (hu : IsStableLink 6 k u) (hE : 6 ≤ linkEnergy u)
    {b : 𝔼 k} (hb : ‖b‖ = 1) {C T : ℝ}
    (hC : C = ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hT : T = (∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      / linkEnergy u) (hT1 : 1 < 7 * T) :
    C < 1 ∧ ((7 * T - 1) / 6) ^ 2
      * (0.794 * linkEnergy u / (5 / 6 - 5 / 6 * C) + 3.08 / (5 / 6 - 5 / 6 * T)) ≤ 1 := by
  have ho : Orthonormal ℝ fun _ : Fin 1 => b :=
    ⟨fun _ => hb, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h := projection_inequality hk hu hE (Or.inl rfl) ho (C := C) (T := T) (by simpa using hC)
    (by simpa using hT) (by simpa using hT1)
  have e : ∀ x : ℝ, ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) ^ 2 / 6 - (7 - 2 * ((1 : ℕ) : ℝ)) / 6 * x
      = 5 / 6 - 5 / 6 * x := fun x => by push_cast; ring
  rw [e, e] at h
  refine ⟨by linarith [h.1], ?_⟩
  simpa only [Nat.cast_one] using h.2

/-- **`T < .394`**: the energy fraction of a target direction (`main.tex` lines 2842–2843). -/
theorem projection_energy_lt (hk : 6 ≤ k) (hu : IsStableLink 6 k u) (hE : 6 ≤ linkEnergy u)
    {b : 𝔼 k} (hb : ‖b‖ = 1) :
    ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      < 0.394 * linkEnergy u := by
  have hE0 : 0 < linkEnergy u := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    / linkEnergy u := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact integral_nonneg fun ξ => sq_nonneg _
  have hT2 : T ≤ 1 / 2 := by
    rw [hT, div_le_iff₀ hE0]
    linarith [two_mul_projection_energy_le hu.toIsSmoothLink hu.harmonic hb]
  have h : T < 0.394 :=
    fraction_scalar hE hC0 hT2 fun h1 => projection_inequality_one hk hu hE hb hC hT h1
  rw [hT, div_lt_iff₀ hE0] at h
  exact h

/-- The pairings of a source axis `e` with the target axis `b = A e / |A e|`
(`main.tex` lines 2845–2862). -/
theorem axis_bounds (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hE : 6 ≤ linkEnergy u) {e : 𝔼 6} (he : ‖e‖ = 1) (hA : firstHarmonic u e ≠ 0) {b : 𝔼 k}
    (hb : b = ‖firstHarmonic u e‖⁻¹ • firstHarmonic u e) {l w c : ℝ}
    (hl : l = ‖firstHarmonic u e‖ ^ 2)
    (hw : w = ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hc : c = ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    l / 7 ≤ c ∧ (∃ s, 0 ≤ s ∧ s < 1 ∧ s ^ 2 = 72 / 49 * (l / linkEnergy u) ∧
        35 / 144 * s ^ 4 ≤ w / linkEnergy u * (1 - s) ^ 2) ∧
      0 < 1 - 114 / 49 * (l / linkEnergy u) ∧
      180 / 49 * (l / linkEnergy u) * (1 - 6 / 7 * (l / linkEnergy u))
        ≤ w * (1 - 114 / 49 * (l / linkEnergy u)) := by
  have hn : 0 < ‖firstHarmonic u e‖ := norm_pos_iff.mpr hA
  have hb1 : ‖b‖ = 1 := by rw [hb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hAb : ⟪firstHarmonic u e, b⟫ = ‖firstHarmonic u e‖ := by
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hec := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hyc := continuous_inner_const hu.contDiffOn b
  have hyc2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2 := hyc.pow 2
  have hxc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e⟫ : ℝ) := by fun_prop
  have he0 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ gradNormSq (homExt u) ξ := fun ξ => gradNormSq_nonneg _ _
  have hZc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => conformalField u e ξ :=
    continuous_sphere_restrict
      (contDiffOn_homExt_conformalField (d := 6) hu.contDiffOn e).continuousOn
  have hy1 : ∀ ξ : sphere (0 : 𝔼 6) 1, (0 : ℝ) ≤ 1 - ⟪u ξ, b⟫ ^ 2 := fun ξ => by
    have h := abs_real_inner_le_norm (u ξ) b
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), hb1, one_mul] at h
    have := (sq_le_one_iff_abs_le_one _).2 h
    linarith
  set G := ∫ ξ, ‖conformalField u e ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) with hG
  set M := ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hM
  -- the stress identity
  have hs : 2 * G + 5 * M = linkEnergy u := by
    have h := conformalField_stress (d := 6) hu hharm e
    rw [he] at h
    push_cast at h
    rw [linkEnergy]
    linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  -- the pairing with `|∇u|²`
  have h1 : 36 / 49 * l ≤ w * M := by
    have h := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
      (h := fun ξ => gradNormSq (homExt u) ξ * (⟪u ξ, b⟫ * ⟪(ξ : 𝔼 6), e⟫))
      (f := fun ξ => gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2)
      (g := fun ξ => gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e⟫ ^ 2)
      (integrable_sphere_of_continuous 6 _ (hec.mul (hyc.mul hxc)))
      (integrable_sphere_of_continuous 6 _ (hec.mul (hyc.pow 2)))
      (integrable_sphere_of_continuous 6 _ (hec.mul (hxc.pow 2)))
      (fun ξ => mul_nonneg (he0 ξ) (sq_nonneg _)) (fun ξ => mul_nonneg (he0 ξ) (sq_nonneg _))
      fun ξ => le_of_eq (by ring)
    rw [integral_gradNormSq_mul_inner_mul_inner (d := 6) hu hharm e b, hAb, ← hw, ← hM] at h
    push_cast at h
    rw [hl]; linarith
  -- the pairing with `Z_e`
  have h2 : 36 / 49 * l ≤ G * (1 - c) := by
    have h := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
      (h := fun ξ => (⟪conformalField u e ξ, b⟫ : ℝ)) (f := fun ξ => ‖conformalField u e ξ‖ ^ 2)
      (g := fun ξ => 1 - ⟪u ξ, b⟫ ^ 2)
      (integrable_sphere_of_continuous 6 _ (hZc.inner continuous_const))
      (integrable_sphere_of_continuous 6 _ (hZc.norm.pow 2))
      (integrable_sphere_of_continuous 6 _ (continuous_const.sub (hyc.pow 2)))
      (fun ξ => sq_nonneg _) hy1 fun ξ => sq_inner_conformalField_le hu hb1 e ξ.2
    have h3 : ∫ ξ, (1 - ⟪u ξ, b⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) = 1 - c := by
      rw [integral_sub (integrable_const _)
        (integrable_sphere_of_continuous 6 _ hyc2), hc]
      simp
    rw [integral_inner_conformalField (d := 6) hu e b, hAb, ← hG, h3] at h
    push_cast at h
    rw [hl]; linarith
  -- the first harmonic of `u · b`
  have h3 : l / 7 ≤ c := by
    have h := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
      (h := fun ξ => (⟪(ξ : 𝔼 6), e⟫ * ⟪u ξ, b⟫ : ℝ)) (f := fun ξ => ⟪(ξ : 𝔼 6), e⟫ ^ 2)
      (g := fun ξ => ⟪u ξ, b⟫ ^ 2)
      (integrable_sphere_of_continuous 6 _ (hxc.mul hyc))
      (integrable_sphere_of_continuous 6 _ (hxc.pow 2))
      (integrable_sphere_of_continuous 6 _ (hyc.pow 2))
      (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _) fun ξ => le_of_eq (by ring)
    have h4 : ∫ ξ, ⟪(ξ : 𝔼 6), e⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := by
      have h5 := sphere_inner_moment 6 e e
      rw [real_inner_self_eq_norm_sq, he] at h5
      simp only [pow_two]
      rw [h5]; norm_num
    rw [sphere_integral_inner_mul_inner (d := 6) hu.contDiffOn e b, hAb, h4, ← hc] at h
    push_cast at h
    rw [hl]
    linarith
  have hw0 : 0 ≤ w := by
    rw [hw]; exact integral_nonneg fun ξ => mul_nonneg (he0 ξ) (sq_nonneg _)
  have hG0 : 0 ≤ G := integral_nonneg fun ξ => sq_nonneg _
  exact ⟨h3, axis_scalar hE hl0 hw0 hG0 hs h1 h2 h3⟩

/-- **`l < .2943 E`** for every source axis (`main.tex` lines 2864–2866). -/
theorem normSq_firstHarmonic_lt (hk : 6 ≤ k) (hu : IsStableLink 6 k u) (hE : 6 ≤ linkEnergy u)
    {e : 𝔼 6} (he : ‖e‖ = 1) : ‖firstHarmonic u e‖ ^ 2 < 0.2943 * linkEnergy u := by
  have hE0 : 0 < linkEnergy u := by linarith
  rcases eq_or_ne (firstHarmonic u e) 0 with hA | hA
  · rw [hA, norm_zero]; norm_num; linarith
  have hn : 0 < ‖firstHarmonic u e‖ := norm_pos_iff.mpr hA
  set b := ‖firstHarmonic u e‖⁻¹ • firstHarmonic u e with hb
  have hb1 : ‖b‖ = 1 := by rw [hb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨h1, ⟨s, hs0, hs1, hs2, hs3⟩, -, -⟩ :=
    axis_bounds hu.toIsSmoothLink hu.harmonic hE he hA hb rfl rfl rfl
  set w := ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hw
  have hT2 : w / linkEnergy u ≤ 1 / 2 := by
    rw [div_le_iff₀ hE0]
    linarith [two_mul_projection_energy_le hu.toIsSmoothLink hu.harmonic hb1]
  exact prefix_one_scalar hE h1 hT2 hs0 hs1 hs2 hs3 fun hT =>
    projection_inequality_one hk hu hE hb1 rfl rfl hT

/-- **`l + l' < .55 E`** for two source axes with orthogonal images under `A`
(`main.tex` lines 2867–2872). -/
theorem normSq_firstHarmonic_add_lt_of_orthogonal (hk : 6 ≤ k) (hu : IsStableLink 6 k u)
    (hE : 6 ≤ linkEnergy u) {e e' : 𝔼 6} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hA : ⟪firstHarmonic u e, firstHarmonic u e'⟫ = 0) :
    ‖firstHarmonic u e‖ ^ 2 + ‖firstHarmonic u e'‖ ^ 2 < 0.55 * linkEnergy u := by
  have hs := hu.toIsSmoothLink
  have hE0 : 0 < linkEnergy u := by linarith
  have h1 := normSq_firstHarmonic_lt hk hu hE he
  have h2 := normSq_firstHarmonic_lt hk hu hE he'
  rcases eq_or_ne (firstHarmonic u e) 0 with h0 | h0
  · rw [h0, norm_zero] at h1 ⊢; norm_num at h2 ⊢; linarith
  rcases eq_or_ne (firstHarmonic u e') 0 with h0' | h0'
  · rw [h0', norm_zero] at h2 ⊢; norm_num at h1 ⊢; linarith
  have hn : 0 < ‖firstHarmonic u e‖ := norm_pos_iff.mpr h0
  have hn' : 0 < ‖firstHarmonic u e'‖ := norm_pos_iff.mpr h0'
  set b := ‖firstHarmonic u e‖⁻¹ • firstHarmonic u e with hb
  set b' := ‖firstHarmonic u e'‖⁻¹ • firstHarmonic u e' with hb'
  have hb1 : ‖b‖ = 1 := by rw [hb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hb1' : ‖b'‖ = 1 := by rw [hb', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'.ne']
  have hbb : ⟪b, b'⟫ = 0 := by
    rw [hb, hb', real_inner_smul_left, real_inner_smul_right, hA]; ring
  have ho : Orthonormal ℝ ![b, b'] := orthonormal_pair hb1 hb1' hbb
  set w := ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hw
  set w' := ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b'⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hw'
  set c := ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hc
  set c' := ∫ ξ, ⟪u ξ, b'⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hc'
  obtain ⟨a1, ⟨s, hs0, hs1, hs2, hs3⟩, a2, a3⟩ :=
    axis_bounds hs hu.harmonic hE he h0 hb rfl hw hc
  obtain ⟨a1', ⟨s', hs0', hs1', hs2', hs3'⟩, a2', a3'⟩ :=
    axis_bounds hs hu.harmonic hE he' h0' hb' rfl hw' hc'
  -- the four tangent lines
  have t1 := tangent_minimized hs0 hs1 hs3
  have t2 := tangent_minimized hs0' hs1' hs3'
  have t3 := tangent_six a2 a3
  have t4 := tangent_six a2' a3'
  rw [hs2] at t1
  rw [hs2'] at t2
  by_contra hcon
  push Not at hcon
  set l := ‖firstHarmonic u e‖ ^ 2
  set l' := ‖firstHarmonic u e'‖ ^ 2
  obtain ⟨y, hy⟩ : ∃ y, y = l / linkEnergy u + l' / linkEnergy u := ⟨_, rfl⟩
  have hyE : linkEnergy u * y = l + l' := by rw [hy]; field_simp
  have hy55 : (0.55 : ℝ) ≤ y := by
    rw [hy, ← add_div, le_div_iff₀ hE0]; exact hcon
  -- `C` and `T` for the plane
  have hec := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hs.contDiffOn)
  have hyc := continuous_inner_const hs.contDiffOn b
  have hyc' := continuous_inner_const hs.contDiffOn b'
  have hC : c + c' = ∫ ξ, ∑ a, ⟪u ξ, ![b, b'] a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (integral_add (integrable_sphere_of_continuous 6 _ (hyc.pow 2))
      (integrable_sphere_of_continuous 6 _ (hyc'.pow 2))).symm
  have hW : w + w' = ∫ ξ, gradNormSq (homExt u) ξ * ∑ a, ⟪u ξ, ![b, b'] a⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add]
    exact (integral_add (integrable_sphere_of_continuous 6 _ (hec.mul (hyc.pow 2)))
      (integrable_sphere_of_continuous 6 _ (hec.mul (hyc'.pow 2)))).symm
  obtain ⟨T, hT⟩ : ∃ T, T = (w + w') / linkEnergy u := ⟨_, rfl⟩
  have hTw : T * linkEnergy u = w + w' := by rw [hT]; field_simp
  have hT1 : T ≤ 1 := by
    rw [hT, div_le_one hE0]
    linarith [two_mul_projection_energy_le hs hu.harmonic hb1,
      two_mul_projection_energy_le hs hu.harmonic hb1']
  have hT2 : 2 * (-0.8205) + 4.07 * y ≤ T := by
    rw [hT, add_div, hy]; linarith
  have hT3 : 2 * (-3.137) + 19.2 * y ≤ T * linkEnergy u := by
    rw [hTw, hy]; linarith
  obtain ⟨h3, h4⟩ := projection_inequality hk hu hE (Or.inr rfl) ho hC (T := T)
    (by rw [hT, hW]) (by push_cast; norm_num at hT2 hy55 ⊢; linarith)
  have ex : ∀ x : ℝ, ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) ^ 2 / 6 - (7 - 2 * ((2 : ℕ) : ℝ)) / 6 * x
      = 4 / 3 - 1 / 2 * x := fun x => by push_cast; ring
  rw [ex] at h3
  rw [ex, ex] at h4
  exact prefix_two_scalar hE hy55 (by rw [hyE]; linarith) h3 hT1 hT2 hT3
    (by simpa only [Nat.cast_ofNat] using h4)

/-- **`l_1 + l_2 < .55 E`** for every orthonormal pair of the source. -/
theorem normSq_firstHarmonic_add_lt (hk : 6 ≤ k) (hu : IsStableLink 6 k u)
    (hE : 6 ≤ linkEnergy u) {e e' : 𝔼 6} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (h : ⟪e, e'⟫ = 0) :
    ‖firstHarmonic u e‖ ^ 2 + ‖firstHarmonic u e'‖ ^ 2 < 0.55 * linkEnergy u := by
  obtain ⟨f, f', hf, hf', -, hA, hsum⟩ := exists_rotation_orthogonal (firstHarmonic u) he he' h
  rw [← hsum]
  exact normSq_firstHarmonic_add_lt_of_orthogonal hk hu hE hf hf' hA

/-- `|Aᵗ b|² ≤ .2943 E |b|²`. -/
theorem normSq_adjoint_firstHarmonic_le (hk : 6 ≤ k) (hu : IsStableLink 6 k u)
    (hE : 6 ≤ linkEnergy u) (b : 𝔼 k) :
    ‖(firstHarmonic u).adjoint b‖ ^ 2 ≤ 0.2943 * linkEnergy u * ‖b‖ ^ 2 := by
  set a := (firstHarmonic u).adjoint b with ha
  rcases eq_or_ne a 0 with h0 | h0
  · rw [h0, norm_zero]; norm_num; positivity
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr h0
  have h1 : ‖firstHarmonic u a‖ ^ 2 ≤ 0.2943 * linkEnergy u * ‖a‖ ^ 2 := by
    have h := normSq_firstHarmonic_lt hk hu hE (e := ‖a‖⁻¹ • a)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, inv_mul_eq_div,
      div_lt_iff₀ (by positivity)] at h
    exact h.le
  have h2 : ‖a‖ ^ 2 = ⟪b, firstHarmonic u a⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ha, real_inner_self_eq_norm_sq]
  have h3 : (‖a‖ ^ 2) ^ 2 ≤ ‖b‖ ^ 2 * ‖firstHarmonic u a‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h2 ▸ real_inner_le_norm _ _) 2
  have h4 : ‖a‖ ^ 2 * ‖a‖ ^ 2 ≤ (0.2943 * linkEnergy u * ‖b‖ ^ 2) * ‖a‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖b‖)]
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- `∫ (u · b)² ≤ (ū · b)² + (∫ |∇u|² (u · b)² + 8 |Aᵗ b|² / 7) / 14`, by the spectral gap
(`main.tex` lines 2873–2875). -/
theorem integral_sq_inner_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) :
    ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ⟪sphereAverage u, b⟫ ^ 2
        + ((∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 8 * (‖(firstHarmonic u).adjoint b‖ ^ 2 / 7)) / 14 := by
  have hy : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hyc := continuous_inner_const hu.contDiffOn b
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have h1 := energy_defect_ge 6 (fun ζ => (⟪u ζ, b⟫ : ℝ)) hy
  have h2 := sphere_pythagoras 6 (fun ζ => (⟪u ζ, b⟫ : ℝ)) hy
  have h3 := rellich_inner_link (d := 6) u hu hharm b
  simp only [real_inner_comm _ b] at h3
  -- the mean and the first harmonic of `u · b`
  have h4 : sphereAverage (fun ζ => (⟪u ζ, b⟫ : ℝ)) = ⟪sphereAverage u, b⟫ := by
    have h := (innerSL ℝ b).integral_comp_comm (integrable_sphere_of_continuous 6 _ huc)
    simp only [innerSL_apply_apply] at h
    rw [sphereAverage, sphereAverage, real_inner_comm, ← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  have h5 : ∫ ξ, ‖firstHarmonic (fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖(firstHarmonic u).adjoint b‖ ^ 2 / 7 := by
    have h6 : ∀ y : 𝔼 6, firstHarmonic (fun ζ => (⟪u ζ, b⟫ : ℝ)) y
        = ⟪y, (firstHarmonic u).adjoint b⟫ := fun y => by
      rw [ContinuousLinearMap.adjoint_inner_right, firstHarmonic_apply _ hyc,
        firstHarmonic_apply u huc, real_inner_smul_left, real_inner_comm, smul_eq_mul]
      have h := (innerSL ℝ b).integral_comp_comm (integrable_sphere_of_continuous 6
        (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) • u ξ)
        ((by fun_prop : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ)).smul huc))
      simp only [innerSL_apply_apply] at h
      rw [← h]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [real_inner_smul_right, smul_eq_mul, real_inner_comm (u ξ) b]
    simp only [h6, Real.norm_eq_abs, sq_abs]
    have h7 := sphere_inner_moment 6 ((firstHarmonic u).adjoint b) ((firstHarmonic u).adjoint b)
    rw [real_inner_self_eq_norm_sq] at h7
    simp only [pow_two] at h7 ⊢
    rw [h7]; norm_num
  rw [h4] at h1 h2
  rw [h5] at h2
  rw [h3] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  push_cast at h1
  linarith

/-- **II.A.3.** For a stable link `u : S⁶ → S^k` with `k ≥ 6` and `E ≥ 6`:
the energy fraction of every target direction is less than `.394`; `l_1 < .2943 E` and
`l_1 + l_2 < .55 E`, stated for all unit vectors and orthonormal pairs of the source; and
`∫ (u · ū)² ≤ B (B + .055 E)`. Consumes `strain_inequality` through (E.A6). -/
theorem projection_bounds {k : ℕ} (hk : 6 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    (hE : 6 ≤ linkEnergy u) :
    (∀ b : EuclideanSpace ℝ (Fin (k + 1)), ‖b‖ = 1 →
      ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        < 0.394 * linkEnergy u) ∧
    (∀ e : EuclideanSpace ℝ (Fin 7), ‖e‖ = 1 →
      ‖firstHarmonic u e‖ ^ 2 < 0.2943 * linkEnergy u) ∧
    (∀ e e' : EuclideanSpace ℝ (Fin 7), ‖e‖ = 1 → ‖e'‖ = 1 → ⟪e, e'⟫ = 0 →
      ‖firstHarmonic u e‖ ^ 2 + ‖firstHarmonic u e'‖ ^ 2 < 0.55 * linkEnergy u) ∧
    ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      ≤ ‖sphereAverage u‖ ^ 2 * (‖sphereAverage u‖ ^ 2 + 0.055 * linkEnergy u) := by
  refine ⟨fun b hb => projection_energy_lt hk hu hE hb,
    fun e he => normSq_firstHarmonic_lt hk hu hE he,
    fun e e' he he' h => normSq_firstHarmonic_add_lt hk hu hE he he' h, ?_⟩
  have hE0 : 0 < linkEnergy u := by linarith
  set V := sphereAverage u with hV
  rcases eq_or_ne V 0 with h0 | h0
  · simp [h0]
  have hn : 0 < ‖V‖ := norm_pos_iff.mpr h0
  have h1 := integral_sq_inner_le hu.toIsSmoothLink hu.harmonic V
  rw [← hV, real_inner_self_eq_norm_sq] at h1
  have h2 := normSq_adjoint_firstHarmonic_le hk hu hE V
  -- `T < .394` for the direction of the mean
  have h3 := projection_energy_lt hk hu hE (b := ‖V‖⁻¹ • V)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have h4 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, V⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖V‖ ^ 2 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, ‖V‖⁻¹ • V⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right]
    field_simp
  rw [h4] at h1
  have h5 := mul_le_mul_of_nonneg_left h3.le (sq_nonneg ‖V‖)
  have h6 : 0 ≤ ‖V‖ ^ 2 * linkEnergy u := by positivity
  refine h1.trans ?_
  norm_num at h2 h5 ⊢
  nlinarith

end HarmonicMap
