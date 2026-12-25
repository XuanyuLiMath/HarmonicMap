module

public import HarmonicMap.Sphere.ProjectionParity
public import HarmonicMap.Sphere.TensorStep
public import HarmonicMap.SixSphere.DegreeParity
public import HarmonicMap.SixSphere.EvenOddPart

/-!
# The projections of degree one of `(p - ū) · V` and `(p - ū) ∧ V`

`main.tex` lines 3245–3270. Multiplication by a coordinate maps only the degrees zero and two into
degree one, so these projections are those of `u_2 · V` and `u_2 ∧ V`. This splits the mass of
`V · (p - ū)`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- An operator whose adjoint maps `K₁` into `K₂ ⊕ K₀` sees only the parts in `K₀` and `K₂`. -/
private theorem step_eq_of_split {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {K₀ K₁ K₂ : Submodule ℝ 𝓗} [K₀.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h02 : ∀ x ∈ K₀, ∀ y ∈ K₂, ⟪x, y⟫ = 0) {D M up lo : 𝓗 → 𝓗} (hD : ∀ Φ, D Φ ∈ K₁)
    (hDM : ∀ Φ, ∀ ψ ∈ K₁, ⟪D Φ, ψ⟫ = ⟪Φ, M ψ⟫)
    (hM : ∀ ψ ∈ K₁, M ψ = up ψ + lo ψ ∧ up ψ ∈ K₂ ∧ lo ψ ∈ K₀) (Φ : 𝓗) :
    D Φ = D (K₀.starProjection Φ) + D (K₂.starProjection Φ) := by
  have key : ∀ ψ ∈ K₁, ⟪D Φ - (D (K₀.starProjection Φ) + D (K₂.starProjection Φ)), ψ⟫ = 0 := by
    intro ψ hψ
    obtain ⟨h1, h2, h3⟩ := hM ψ hψ
    have e0 : ⟪K₀.starProjection Φ, up ψ⟫ = 0 := h02 _ (K₀.starProjection_apply_mem Φ) _ h2
    have e2 : ⟪K₂.starProjection Φ, lo ψ⟫ = 0 := by
      rw [real_inner_comm]; exact h02 _ h3 _ (K₂.starProjection_apply_mem Φ)
    have p0 : ⟪K₀.starProjection Φ, lo ψ⟫ = ⟪Φ, lo ψ⟫ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr h3]
    have p2 : ⟪K₂.starProjection Φ, up ψ⟫ = ⟪Φ, up ψ⟫ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr h2]
    rw [inner_sub_left, inner_add_left, hDM _ ψ hψ, hDM _ ψ hψ, hDM _ ψ hψ, h1, inner_add_right,
      inner_add_right, inner_add_right, e0, e2, p0, p2]
    ring
  have h := key _ (K₁.sub_mem (hD Φ) (K₁.add_mem (hD (K₀.starProjection Φ))
    (hD (K₂.starProjection Φ))))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- `Π_{l+1}(⟨ξ, a⟩ Φ)` sees only the parts of `Φ` of degree `l` and `l + 2`. -/
theorem dirStep_eq_neighbours {d : ℕ} (l : ℕ) (a : 𝔼 d) (Φ : 𝓛 d) :
    dirStep d (l + 1) a Φ = dirStep d (l + 1) a ((sphericalHarmonic d l).starProjection Φ)
      + dirStep d (l + 1) a ((sphericalHarmonic d (l + 2)).starProjection Φ) :=
  step_eq_of_split (K₁ := sphericalHarmonic d (l + 1)) (M := sphereMul d a)
    (up := dirStep d (l + 2) a) (lo := dirStep d l a)
    (fun x hx y hy => sphericalHarmonic_orthogonalFamily d (by omega : l ≠ l + 2) ⟨x, hx⟩ ⟨y, hy⟩)
    (fun Φ => dirStep_mem (l + 1) a Φ) (fun Φ ψ hψ => inner_dirStep_left (l + 1) a Φ hψ)
    (fun ψ hψ => ⟨(sphereMul_eq_dirStep_add a hψ).1, dirStep_mem _ _ _, dirStep_mem _ _ _⟩) Φ

/-- The part of degree zero and two of `p - ū`. -/
private theorem harmonicProj_even_sub_mean (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 0 (fun ξ => (evenPart u ξ - sphereAverage u) α) = 0 ∧
      harmonicProj 6 2 (fun ξ => (evenPart u ξ - sphereAverage u) α)
        = harmonicProj 6 2 fun ξ => u ξ α := by
  have hc := contDiffOn_homExt_coord hu α
  have hsm : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) {0}ᶜ :=
    contDiffOn_const.mul (hc.add (contDiffOn_homExt_comp_neg hc))
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (u ξ α + u (-ξ) α)) 2
      (sphereMeasure (𝔼 6)) := memLp_sphere_of_continuousOn_homExt 6 _ hsm.continuousOn
  have hm' : MemLp (fun _ : sphere (0 : 𝔼 6) 1 => sphereAverage u α) 2 (sphereMeasure (𝔼 6)) :=
    memLp_const _
  have key : ∀ j, harmonicProj 6 j (fun ξ => (evenPart u ξ - sphereAverage u) α)
      = harmonicProj 6 j (fun ξ => 1 / 2 * (u ξ α + u (-ξ) α))
        - harmonicProj 6 j fun _ => sphereAverage u α := fun j => by
    have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u ξ - sphereAverage u) α)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          1 * (1 / 2 * (u ξ α + u (-ξ) α)) + (-1) * sphereAverage u α := by
      funext ξ
      change 1 / 2 * (u ξ α + u (-ξ) α) - sphereAverage u α = _
      ring
    rw [h1, harmonicProj_linear_combo 1 (-1) hm.coeFn_toLp.symm hm'.coeFn_toLp.symm, one_smul,
      neg_one_smul, sub_eq_add_neg]
  constructor
  · rw [key, harmonicProj_evenPart hc, ite_eq_left (by decide), harmonicProj_zero_coord hu,
      sub_self]
  · rw [key, harmonicProj_evenPart hc, ite_eq_left (by decide), harmonicProj_const _ (by norm_num),
      sub_zero]

/-- The coordinates of `u_j` are the projections of the coordinates of `u`. -/
theorem harmonicPart_ae (j : ℕ) (α : Fin (k + 1)) :
    (fun ξ : sphere (0 : 𝔼 6) 1 => harmonicPart u j ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] harmonicProj 6 j fun ξ => u ξ α :=
  Filter.Eventually.of_forall fun _ => rfl

/-- The coordinates of `p - ū` are square integrable. -/
private theorem memLp_even_sub_mean (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u ξ - sphereAverage u) α) 2
      (sphereMeasure (𝔼 6)) := by
  have hc := contDiffOn_homExt_coord hu α
  have hsm : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) {0}ᶜ :=
    contDiffOn_const.mul (hc.add (contDiffOn_homExt_comp_neg hc))
  exact (memLp_sphere_of_continuousOn_homExt 6 _ hsm.continuousOn).sub (memLp_const _)

/-- A linear map on a sum whose first term vanishes. -/
private theorem map_eq_of_split {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (D : 𝓗 →L[ℝ] 𝓗) {Φ a b ψ : 𝓗} (h : D Φ = D a + D b) (ha : a = 0) (hb : b = ψ) :
    D Φ = D ψ := by
  rw [h, ha, hb, map_zero, zero_add]

/-- `Π₁(⟨ξ, a⟩ Φ)` for a class `Φ` without part of degree zero. -/
private theorem dirStep_one_eq (a : 𝔼 6) {Φ ψ : 𝓛 6}
    (h0 : (sphericalHarmonic 6 0).starProjection Φ = 0)
    (h2 : (sphericalHarmonic 6 2).starProjection Φ = ψ) :
    dirStep 6 1 a Φ = dirStep 6 1 a ψ :=
  map_eq_of_split (dirStep 6 1 a) (dirStep_eq_neighbours 0 a Φ) h0 h2

/-- The class of a coordinate of `p - ū` and that of `u_2` have the same part of degree one after a
multiplication by a coordinate. -/
private theorem dirStep_even_sub_mean (hu : IsSmoothLink 6 k u) (a : 𝔼 6) {α : Fin (k + 1)}
    {Φ : 𝓛 6} (hΦ : (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u ξ - sphereAverage u) α)
      =ᵐ[sphereMeasure (𝔼 6)] Φ) :
    dirStep 6 1 a Φ = dirStep 6 1 a (harmonicProj 6 2 fun ξ => u ξ α) :=
  dirStep_one_eq a ((harmonicProj_of_ae_eq hΦ).symm.trans (harmonicProj_even_sub_mean hu α).1)
    ((harmonicProj_of_ae_eq hΦ).symm.trans (harmonicProj_even_sub_mean hu α).2)

/-- The array of `p - ū` in degree one is that of `u_2`. -/
private theorem tensorStep_even_sub_mean (hu : IsSmoothLink 6 k u) (V : (𝔼 6) →L[ℝ] 𝔼 k)
    {G : Fin (k + 1) → 𝓛 6}
    (hG : ∀ α, (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u ξ - sphereAverage u) α)
      =ᵐ[sphereMeasure (𝔼 6)] G α) (β α : Fin (k + 1)) :
    tensorStep 1 V G β α = tensorStep 1 V (fun α => harmonicProj 6 2 fun ξ => u ξ α) β α :=
  dirStep_even_sub_mean hu _ (hG α)

/-- The projections of degree one of `(p - ū) · V` and `(p - ū) ∧ V` see only `u_2`. -/
theorem harmonicProj_one_even_sub_mean (hu : IsSmoothLink 6 k u) (V : (𝔼 6) →L[ℝ] 𝔼 k) :
    harmonicProj 6 1 (fun ξ => ⟪V ξ, evenPart u ξ - sphereAverage u⟫)
        = harmonicProj 6 1 (fun ξ => ⟪V ξ, harmonicPart u 2 ξ⟫) ∧
      ∀ p, harmonicProj 6 1 (fun ξ => bivector (evenPart u ξ - sphereAverage u) (V ξ) p)
        = harmonicProj 6 1 (fun ξ => bivector (harmonicPart u 2 ξ) (V ξ) p) := by
  obtain ⟨G, hG⟩ : ∃ G : Fin (k + 1) → 𝓛 6, ∀ α,
      (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u ξ - sphereAverage u) α)
        =ᵐ[sphereMeasure (𝔼 6)] G α :=
    ⟨fun α => (memLp_even_sub_mean hu α).toLp _, fun α =>
      (memLp_even_sub_mean hu α).coeFn_toLp.symm⟩
  have ht := tensorStep_even_sub_mean hu V hG
  constructor
  · rw [harmonicProj_contract 1 V hG, harmonicProj_contract 1 V (harmonicPart_ae 2), contractStep,
      contractStep]
    exact Finset.sum_congr rfl fun α _ => ht α α
  · intro p
    rw [harmonicProj_bivector 1 V hG p, harmonicProj_bivector 1 V (harmonicPart_ae 2) p, wedgeStep,
      wedgeStep, ht, ht]

/-- Continuous functions on the sphere are square integrable. -/
private theorem memLp_of_continuous {f : sphere (0 : 𝔼 6) 1 → ℝ} (hf : Continuous f) :
    MemLp f 2 (sphereMeasure (𝔼 6)) := by
  have : CompactSpace (sphere (0 : 𝔼 6) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The norm of the class of a square integrable function. -/
private theorem normSq_toLp {f : sphere (0 : 𝔼 6) 1 → ℝ} (hf : MemLp f 2 (sphereMeasure (𝔼 6))) :
    ‖hf.toLp f‖ ^ 2 = ∫ ξ, f ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hf.coeFn_toLp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (sq _).symm)

/-- `‖Π₁ h‖²` for a scalar function in terms of its first harmonic. -/
theorem firstHarmonicMass_eq_normSq_proj {h : (𝔼 6) → ℝ}
    (hh : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h ξ) :
    firstHarmonicMass h = ‖harmonicProj 6 1 fun ξ => h ξ‖ ^ 2 := by
  have hm := memLp_of_continuous hh
  have h1 : ∀ y, firstHarmonic h y
      = ⟪y, (7 : ℝ) • ∫ ξ, h ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))⟫ := fun y => by
    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h ξ • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (hh.smul continuous_subtype_val)
    rw [firstHarmonic_apply h hh y, real_inner_smul_right, ← integral_inner hi]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    push_cast
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [real_inner_smul_right, real_inner_comm, mul_comm]
  obtain ⟨v, -, hv1, hv2⟩ := exists_linear_mem (d := 6)
    ((7 : ℝ) • ∫ ξ, h ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
  have h2 : firstHarmonicMass h = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq v v hv1 hv1, firstHarmonicMass]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [h1, Real.norm_eq_abs, sq_abs, sq]
  have h3 : ‖harmonicProj 6 1 fun ξ => h ξ‖ ^ 2 = harmonicComponentSq 6 1 h :=
    (harmonicComponentSq_eq_normSq 6 1 _).symm
  have h4 : ∫ ξ, hm.toLp (fun ξ : sphere (0 : 𝔼 6) 1 => h ξ) ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, h ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with ξ h5
    rw [h5]
  rw [h2, hv2, h3, ← norm_sq_proj_toLp hm 1, norm_sq_proj_one, h4, norm_smul, mul_pow]
  norm_num
  ring

/-- Subtracting an element of a subspace does not change the mass outside the subspace. -/
private theorem normSq_sub_proj {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection] {x y : 𝓗} (h : x - y ∈ K) :
    ‖x‖ ^ 2 - ‖K.starProjection x‖ ^ 2 = ‖y‖ ^ 2 - ‖K.starProjection y‖ ^ 2 := by
  have key : ∀ z : 𝓗, ‖z‖ ^ 2 - ‖K.starProjection z‖ ^ 2 = ‖z - K.starProjection z‖ ^ 2 := by
    intro z
    have h1 := K.starProjection_inner_eq_zero z (K.starProjection z) (K.starProjection_apply_mem z)
    have h2 : ‖z‖ ^ 2 = ‖(z - K.starProjection z) + K.starProjection z‖ ^ 2 := by
      rw [sub_add_cancel]
    rw [h2, @norm_add_sq_real, h1]
    ring
  have h3 : x - K.starProjection x = y - K.starProjection y := by
    have h4 := Submodule.starProjection_eq_self_iff.mpr h
    rw [map_sub] at h4
    exact sub_eq_sub_iff_sub_eq_sub.mpr h4.symm
  rw [key, key, h3]

/-- The mass of `V · (p - ū)` splits into the part of degree one of `V · u_2` and the part of
`V · p` above degree one. -/
theorem integral_sq_contraction_mean (hu : IsSmoothLink 6 k u) :
    ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ - sphereAverage u⟫ ^ 2
        ∂(sphereMeasure (𝔼 6))
      = loweredMass u 2 + evenContractionMass u - firstHarmonicMass (evenContraction u) := by
  have cp := continuous_evenPart_sphere hu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have c1 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u ξ, evenPart u ξ - sphereAverage u⟫ : ℝ) :=
    cV.inner (cp.sub continuous_const)
  have c2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u ξ := cV.inner cp
  have m1 := memLp_of_continuous c1
  have m2 := memLp_of_continuous c2
  obtain ⟨v, hv, hv1, -⟩ := exists_linear_mem (d := 6)
    ((normalizedHarmonic u).adjoint (sphereAverage u))
  have h1 : m1.toLp _ - m2.toLp _ = -v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (m1.toLp _) (m2.toLp _), m1.coeFn_toLp, m2.coeFn_toLp,
      Lp.coeFn_neg v, hv1] with ξ a1 a2 a3 a4 a5
    rw [a1, Pi.sub_apply, a2, a3, a4, Pi.neg_apply, a5, evenContraction, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have h2 := normSq_sub_proj (K := sphericalHarmonic 6 1)
    (h1 ▸ (sphericalHarmonic 6 1).neg_mem hv : m1.toLp _ - m2.toLp _ ∈ sphericalHarmonic 6 1)
  rw [← harmonicProj_of_ae_eq m1.coeFn_toLp.symm, ← harmonicProj_of_ae_eq m2.coeFn_toLp.symm,
    (harmonicProj_one_even_sub_mean hu (normalizedHarmonic u)).1,
    ← firstHarmonicMass_eq_normSq_proj c2, normSq_toLp, normSq_toLp] at h2
  have h3 : loweredMass u 2 = ‖harmonicProj 6 1 fun ξ =>
      ⟪normalizedHarmonic u ξ, harmonicPart u 2 ξ⟫‖ ^ 2 := by
    rw [loweredMass, ite_eq_right (by norm_num)]
  have h4 : evenContractionMass u = ∫ ξ, evenContraction u ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
  rw [h3, h4]
  linarith

end HarmonicMap
