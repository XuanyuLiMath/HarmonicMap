module

public import P2.DefsDirStep
public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.LadderPolar
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# The directional step operators `dirStep` (Group B)

`main.tex` II.B.3. The operator `Π_m(⟨ξ, a⟩ φ)` for a direction `a`, its membership and
continuity in `a`, the ladder split, the degree-zero and cross-degree pairings, the sums over an
orthonormal frame, the Bessel lower bound of (I5), parity, and linearity of `harmonicProj`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d : ℕ}

/-- Linearity of the orthogonal projection, stated abstractly to avoid `Lp` unification. -/
private theorem starProjection_add_smul {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection] (s t : ℝ) (x y : 𝓗) :
    K.starProjection (s • x + t • y) = s • K.starProjection x + t • K.starProjection y := by
  rw [map_add, map_smul, map_smul]

/-- The combination step of the cross-term identity, stated abstractly to avoid `Lp` unification. -/
private theorem inner_cross_combine {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {x y A B w : 𝓗} (h1 : ⟪x, A⟫ = 0) (h2 : ⟪x, B⟫ = ⟪y, B⟫) (hw : w = A + B) :
    ⟪y, B⟫ = ⟪x, w⟫ := by
  rw [hw, inner_add_right, h1, zero_add, h2]

/-! ### B1 -/

/-- `dirStep` in a basis direction is `degreeStep`. -/
theorem dirStep_single (m : ℕ) (b : Fin (d + 1)) :
    dirStep d m (EuclideanSpace.single b 1) = degreeStep d m b := rfl

/-- `dirStep d m a φ` has degree `m`. -/
theorem dirStep_mem (m : ℕ) (a : 𝔼 d) (φ : 𝓛 d) : dirStep d m a φ ∈ sphericalHarmonic d m := by
  rw [dirStep, ContinuousLinearMap.comp_apply]
  exact Submodule.starProjection_apply_mem _ _

/-- `dirStep d m · φ` is a continuous linear map of the direction. -/
theorem exists_clm_dirStep (m : ℕ) (φ : 𝓛 d) :
    ∃ T : (𝔼 d) →L[ℝ] 𝓛 d, ∀ a, T a = dirStep d m a φ := by
  refine ⟨((sphericalHarmonic d m).starProjection).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun a => sphereMul d a φ, map_add' := fun a b => sphereMul_add a b φ,
        map_smul' := fun t a => by simpa using sphereMul_smul t a φ }), fun a => rfl⟩

/-- `dirStep` expands over an orthonormal basis of directions. -/
theorem dirStep_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (𝔼 d)) (m : ℕ)
    (a : 𝔼 d) (φ : 𝓛 d) :
    dirStep d m a φ = ∑ i, ⟪b i, a⟫ • dirStep d m (b i) φ := by
  obtain ⟨T, hT⟩ := exists_clm_dirStep m φ
  conv_lhs => rw [← hT a, ← b.sum_repr' a]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hT]

/-! ### B2 -/

/-- `⟨Π_m ξ_a φ, ψ⟩ = ⟨φ, ξ_a ψ⟩` for `ψ` of degree `m`. -/
theorem inner_dirStep_left (m : ℕ) (a : 𝔼 d) (φ : 𝓛 d) {ψ : 𝓛 d}
    (hψ : ψ ∈ sphericalHarmonic d m) : ⟪dirStep d m a φ, ψ⟫ = ⟪φ, sphereMul d a ψ⟫ := by
  rw [← sphereMul_symm]
  have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic d m)
    (sphereMul d a φ) ψ
  rw [Submodule.starProjection_eq_self_iff.mpr hψ] at h
  exact h

/-! ### B3 -/

/-- `ξ_a φ = Π_{l+2}(ξ_a φ) + Π_l(ξ_a φ)` for `φ` of degree `l + 1`, with the ladder identity. -/
theorem sphereMul_eq_dirStep_add {l : ℕ} (a : 𝔼 d) {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    sphereMul d a φ = dirStep d (l + 2) a φ + dirStep d l a φ ∧
      (2 * (l : ℝ) + d + 3) * ‖dirStep d (l + 2) a φ‖ ^ 2
        = ‖a‖ ^ 2 * ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖dirStep d l a φ‖ ^ 2 := by
  have h := ladder_split (d := d) (H := sphericalHarmonic d) (m := sphereMul d)
    sphereMul_smul (fun a ha => sphere_harmonicLadder ha) l a hφ
  simpa only [dirStep, ContinuousLinearMap.comp_apply] using h

/-! ### B4 -/

/-- `⟨ξ_a φ, ξ_b ψ⟩` splits into degrees `l` and `l + 2` (for `φ, ψ` of degree `l + 1`). -/
theorem inner_sphereMul_dirStep {l : ℕ} (a b : 𝔼 d) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    ⟪sphereMul d a φ, sphereMul d b ψ⟫
      = ⟪dirStep d (l + 2) a φ, dirStep d (l + 2) b ψ⟫ + ⟪dirStep d l a φ, dirStep d l b ψ⟫ := by
  have ho := (sphere_harmonicLadder (d := d) (e := EuclideanSpace.single (0 : Fin (d + 1)) 1)
    (by simp)).orthogonal
  have h := ladder_split_inner (d := d) (H := sphericalHarmonic d) (m := sphereMul d)
    sphereMul_smul (fun a ha => sphere_harmonicLadder ha) ho l a b hφ hψ
  simpa only [dirStep, ContinuousLinearMap.comp_apply] using h

/-- The multiplications by coordinates can be swapped inside the pairing. -/
theorem inner_sphereMul_comm (a b : 𝔼 d) (φ ψ : 𝓛 d) :
    ⟪sphereMul d a φ, sphereMul d b ψ⟫ = ⟪sphereMul d b φ, sphereMul d a ψ⟫ := by
  rw [sphereMul_symm, sphereMul_comm, ← sphereMul_symm]

/-! ### B5 -/

/-- Degree zero: `ξ_a φ` has only degree `1`, and the pairing is `⟨a, b⟩ ⟨φ, ψ⟩ / (d + 1)`. -/
theorem sphereMul_zero_dirStep (a b : 𝔼 d) {φ ψ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d 0)
    (hψ : ψ ∈ sphericalHarmonic d 0) :
    sphereMul d a φ = dirStep d 1 a φ ∧
      ((d : ℝ) + 1) * ⟪sphereMul d a φ, sphereMul d b ψ⟫ = ⟪a, b⟫ * ⟪φ, ψ⟫ := by
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  -- φ, ψ are constants a.e.
  obtain ⟨P, hP, -, hPF⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const d P hP
  obtain ⟨Q, hQ, -, hQG⟩ := exists_harmonicPoly_of_mem hψ
  obtain ⟨c', hc'⟩ := evalPoly_homogeneous_zero_const d Q hQ
  have hφc : ⇑φ =ᵐ[sphereMeasure (𝔼 d)] fun _ => c :=
    hPF.trans (Filter.Eventually.of_forall fun ξ => hc ξ)
  have hψc : ⇑ψ =ᵐ[sphereMeasure (𝔼 d)] fun _ => c' :=
    hQG.trans (Filter.Eventually.of_forall fun ξ => hc' ξ)
  have haφ : ⇑(sphereMul d a φ) =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ⟪(ξ : 𝔼 d), a⟫ * c := by
    filter_upwards [coeFn_sphereMul d a φ, hφc] with ξ h1 h2; rw [h1, h2]
  have hbψ : ⇑(sphereMul d b ψ) =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ⟪(ξ : 𝔼 d), b⟫ * c' := by
    filter_upwards [coeFn_sphereMul d b ψ, hψc] with ξ h1 h2; rw [h1, h2]
  refine ⟨?_, ?_⟩
  · -- the degree-1 membership makes the projection the identity
    have hmem : sphereMul d a φ ∈ sphericalHarmonic d 1 := by
      rw [sphericalHarmonic_one_eq d]
      refine Submodule.subset_span ⟨c • a, ?_⟩
      filter_upwards [haφ] with ξ h; rw [h, real_inner_smul_right]; ring
    rw [dirStep, ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hmem]
  · rw [inner_eq_integral_of_aeeq _ _ haφ hbψ, inner_eq_integral_of_aeeq _ _ hφc hψc]
    simp only [integral_const, probReal_univ, one_smul]
    have : (∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * c * (⟪(ξ : 𝔼 d), b⟫ * c') ∂(sphereMeasure (𝔼 d)))
        = c * c' * ∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), b⟫ ∂(sphereMeasure (𝔼 d)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
    rw [this, sphere_inner_moment]
    field_simp

/-! ### B6 -/

/-- A degree-`l` field is orthogonal to the top part `Π_{l+3}(ξ_b ψ)` of a degree-`l+2` field. -/
private theorem inner_sphereMul_dirStep_top_zero {l : ℕ} (a b : 𝔼 d) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d l) : ⟪sphereMul d a φ, dirStep d (l + 3) b ψ⟫ = 0 := by
  have ho := (sphere_harmonicLadder (d := d) (e := EuclideanSpace.single (0 : Fin (d + 1)) 1)
    (by simp)).orthogonal
  have o1 : ⟪φ, dirStep d (l + 4) a (dirStep d (l + 3) b ψ)⟫ = 0 :=
    ho l (l + 4) (by omega) φ hφ _ (dirStep_mem (l + 4) a (dirStep d (l + 3) b ψ))
  have o2 : ⟪φ, dirStep d (l + 2) a (dirStep d (l + 3) b ψ)⟫ = 0 :=
    ho l (l + 2) (by omega) φ hφ _ (dirStep_mem (l + 2) a (dirStep d (l + 3) b ψ))
  have hexp := (sphereMul_eq_dirStep_add (l := l + 2) a (dirStep_mem (l + 3) b ψ)).1
  calc ⟪sphereMul d a φ, dirStep d (l + 3) b ψ⟫
      = ⟪φ, sphereMul d a (dirStep d (l + 3) b ψ)⟫ := sphereMul_symm d a φ (dirStep d (l + 3) b ψ)
    _ = ⟪φ, dirStep d (l + 4) a (dirStep d (l + 3) b ψ)⟫
        + ⟪φ, dirStep d (l + 2) a (dirStep d (l + 3) b ψ)⟫ := by rw [hexp, inner_add_right]
    _ = 0 := by rw [o1, o2, add_zero]

/-- Cross terms: for `φ` of degree `l` and `ψ` of degree `l + 2`, the shared degree `l + 1`. -/
theorem inner_dirStep_cross {l : ℕ} (a b : 𝔼 d) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d l) (hψ : ψ ∈ sphericalHarmonic d (l + 2)) :
    ⟪dirStep d (l + 1) a φ, dirStep d (l + 1) b ψ⟫ = ⟪sphereMul d a φ, sphereMul d b ψ⟫ := by
  have hsplit := (sphereMul_eq_dirStep_add (l := l + 1) b hψ).1
  have h1 := inner_sphereMul_dirStep_top_zero (ψ := ψ) a b hφ
  have h2 : ⟪sphereMul d a φ, dirStep d (l + 1) b ψ⟫
      = ⟪dirStep d (l + 1) a φ, dirStep d (l + 1) b ψ⟫ :=
    (sphereMul_symm d a φ (dirStep d (l + 1) b ψ)).trans
      (inner_dirStep_left (l + 1) a φ (dirStep_mem (l + 1) b ψ)).symm
  exact inner_cross_combine h1 h2 hsplit

/-! ### B8 -/

/-- Sums of `‖dirStep‖²` over an orthonormal basis of directions. -/
theorem sum_normSq_dirStep {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (𝔼 d)) (l : ℕ)
    {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) * ∑ i, ‖dirStep d l (b i) φ‖ ^ 2 = (l + 1) * ‖φ‖ ^ 2 ∧
      (2 * (l : ℝ) + d + 1) * ∑ i, ‖dirStep d (l + 2) (b i) φ‖ ^ 2 = (l + d) * ‖φ‖ ^ 2 := by
  obtain ⟨T, hT⟩ := exists_clm_dirStep l φ
  obtain ⟨S, hS⟩ := exists_clm_dirStep (l + 2) φ
  have e1 : ∑ i, ‖dirStep d l (b i) φ‖ ^ 2 = ∑ i, ‖degreeStep d l i φ‖ ^ 2 := by
    simp only [← hT]
    rw [sum_normSq_apply_orthonormalBasis b (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) T]
    exact Finset.sum_congr rfl fun i _ => by rw [hT, EuclideanSpace.basisFun_apply, dirStep_single]
  have e2 : ∑ i, ‖dirStep d (l + 2) (b i) φ‖ ^ 2 = ∑ i, ‖degreeStep d (l + 2) i φ‖ ^ 2 := by
    simp only [← hS]
    rw [sum_normSq_apply_orthonormalBasis b (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) S]
    exact Finset.sum_congr rfl fun i _ => by rw [hS, EuclideanSpace.basisFun_apply, dirStep_single]
  rw [e1, e2]
  exact sum_normSq_degreeStep l hφ

/-! ### B11, B12, B13 (parity and linearity of `harmonicProj`) -/

/-- `harmonicProj` is additive in the represented function. -/
theorem harmonicProj_linear_combo {j : ℕ} {f g : sphere (0 : 𝔼 d) 1 → ℝ} {Φ Ψ : 𝓛 d} (s t : ℝ)
    (hf : f =ᵐ[sphereMeasure (𝔼 d)] Φ) (hg : g =ᵐ[sphereMeasure (𝔼 d)] Ψ) :
    harmonicProj d j (fun ξ => s * f ξ + t * g ξ) = s • harmonicProj d j (fun ξ => f ξ)
      + t • harmonicProj d j (fun ξ => g ξ) := by
  have hsum : (fun ξ => s * f ξ + t * g ξ) =ᵐ[sphereMeasure (𝔼 d)] (s • Φ + t • Ψ : 𝓛 d) := by
    filter_upwards [Lp.coeFn_add (s • Φ) (t • Ψ), Lp.coeFn_smul s Φ, Lp.coeFn_smul t Ψ, hf, hg]
      with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4, h5]
  calc harmonicProj d j (fun ξ => s * f ξ + t * g ξ)
      = (sphericalHarmonic d j).starProjection (s • Φ + t • Ψ) := harmonicProj_of_ae_eq hsum
    _ = s • (sphericalHarmonic d j).starProjection Φ
          + t • (sphericalHarmonic d j).starProjection Ψ :=
        starProjection_add_smul (sphericalHarmonic d j) s t Φ Ψ
    _ = s • harmonicProj d j (fun ξ => f ξ) + t • harmonicProj d j (fun ξ => g ξ) := by
        rw [harmonicProj_of_ae_eq hf, harmonicProj_of_ae_eq hg]

/-- The linear form `⟨ξ, a⟩` has no degree-`j` part unless `j = 1`. -/
theorem harmonicProj_inner_linear (a : 𝔼 d) {j : ℕ} (hj : j ≠ 1) :
    harmonicProj d j (fun ξ => ⟪(ξ : 𝔼 d), a⟫) = 0 := by
  obtain ⟨v, hvm, hv, -⟩ := exists_linear_mem a
  rw [harmonicProj_of_ae_eq hv.symm]
  refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) ?_
  rw [sub_zero]
  exact (Submodule.mem_orthogonal _ _).mpr fun u hu =>
    sphericalHarmonic_orthogonalFamily d hj ⟨u, hu⟩ ⟨v, hvm⟩

/-- `homExt (g ∘ neg) = homExt g ∘ neg`. -/
private theorem homExt_comp_neg (g : (𝔼 d) → ℝ) (x : 𝔼 d) :
    homExt (fun ζ => g (-ζ)) x = homExt g (-x) := by
  simp only [homExt, norm_neg, smul_neg]

/-- `fun x => homExt g (-x)` is continuous off the origin. -/
private theorem continuousOn_homExt_neg {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ContinuousOn (fun x : 𝔼 d => homExt g (-x)) {0}ᶜ := by
  have hmaps : Set.MapsTo (fun x : 𝔼 d => -x) {0}ᶜ {0}ᶜ := fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] at hx ⊢; exact hx
  exact hg.continuousOn.comp continuous_neg.continuousOn hmaps

/-- Two degree-`j` fields with the same pairing against every degree-`j` field are equal. -/
private theorem eq_of_inner_eq {j : ℕ} {φ ψ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d j)
    (hψ : ψ ∈ sphericalHarmonic d j) (h : ∀ χ ∈ sphericalHarmonic d j, ⟪χ, φ⟫ = ⟪χ, ψ⟫) :
    φ = ψ := by
  have hd := h (φ - ψ) (Submodule.sub_mem _ hφ hψ)
  have : ⟪φ - ψ, φ - ψ⟫ = 0 := by rw [inner_sub_right]; linarith [hd]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp this)

/-- **B11.** The degree-`j` harmonic projection of `g(-ξ)` is `(-1)^j` times that of `g`. -/
theorem harmonicProj_neg {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicProj d j (fun ξ => g (-ξ)) = (-1 : ℝ) ^ j • harmonicProj d j (fun ξ => g ξ) := by
  have hgm : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g (-ξ)) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d (fun ζ => g (-ζ))
      ((continuousOn_homExt_neg hg).congr fun x _ => homExt_comp_neg g x)
  have hgm' : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have hvne : ∀ ξ : sphere (0 : 𝔼 d) 1, (ξ : 𝔼 d) ∈ {(0 : 𝔼 d)}ᶜ := fun ξ => by
    have h := mem_sphere_zero_iff_norm.mp ξ.2
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0; rw [h0] at h; simp at h
  have hgcont : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => g (-(ξ : 𝔼 d)) := by
    have hc : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => homExt (fun ζ => g (-ζ)) (ξ : 𝔼 d) :=
      ((continuousOn_homExt_neg hg).congr fun x _ => homExt_comp_neg g x).comp_continuous
        continuous_subtype_val hvne
    refine hc.congr fun ξ => ?_
    simp only [homExt, mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  have hgcont' : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d) := by
    have hc : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => homExt g (ξ : 𝔼 d) :=
      hg.continuousOn.comp_continuous continuous_subtype_val hvne
    refine hc.congr fun ξ => ?_
    simp only [homExt, mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  refine eq_of_inner_eq (harmonicProj_mem d j _)
    (Submodule.smul_mem _ _ (harmonicProj_mem d j _)) fun χ hχ => ?_
  obtain ⟨P, hP, -, hPχ⟩ := exists_harmonicPoly_of_mem hχ
  rw [inner_harmonicProj_eq_integral hχ hPχ hgm, inner_smul_right,
    inner_harmonicProj_eq_integral hχ hPχ hgm']
  have hevalneg : ∀ x : 𝔼 d, MvPolynomial.eval (fun i => (-x) i) P
      = (-1 : ℝ) ^ j * MvPolynomial.eval (fun i => x i) P := fun x => by
    have h := hP.eval_smul (-1 : ℝ) (fun i => x i)
    have he : ((-1 : ℝ) • fun i => x i) = (fun i => (-x) i) := by funext i; simp
    rwa [he] at h
  -- `∫ P(ξ) g(-ξ) = ∫ P(-ξ) g(ξ)` by the odd integrand
  have hodd : ∀ x : 𝔼 d,
      (MvPolynomial.eval (fun i => (-x) i) P * g (- -x) - MvPolynomial.eval (fun i => (- -x) i) P
        * g (-x))
      = -(MvPolynomial.eval (fun i => x i) P * g (-x)
        - MvPolynomial.eval (fun i => (-x) i) P * g x) := fun x => by
    simp only [neg_neg]; ring
  have hcP : Continuous fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P := (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have hcPn : Continuous fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P :=
    (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have h0 : (∫ ξ, (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))
        - MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d))) = 0 :=
    sphere_integral_eq_zero_of_odd (f := fun y : 𝔼 d =>
      MvPolynomial.eval (fun i => y i) P * g (-y)
        - MvPolynomial.eval (fun i => (-y) i) P * g y) hodd
  rw [integral_sub (integrable_sphere_of_continuous d
      (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) (hcP.mul hgcont))
    (integrable_sphere_of_continuous d
      (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)) (hcPn.mul hgcont'))] at h0
  have key : (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))
        ∂(sphereMeasure (𝔼 d)))
      = ∫ ξ, MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)
        ∂(sphereMeasure (𝔼 d)) := by linarith [h0]
  rw [key, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [hevalneg]
  ring

end HarmonicMap
