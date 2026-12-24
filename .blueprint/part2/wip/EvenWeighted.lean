module

public import P2.DegreeCoupling
public import P2.BandOperator
public import P2.DirStep
public import P2.ParityParts
public import P2.MeanCoupling
public import HarmonicMap.Link.DegreeMass

/-!
# The series of `ζ` over the even degrees

`main.tex` lines 1376–1404 and 1548–1566: multiplication by `ζ = 1 - |V|²` connects only the degrees
`j` and `j ± 2`. This gives `∫ ζ |p|²` as a series over the even degrees, and the terms of degree
zero.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- Orthogonality of two projections of different degrees. -/
private theorem starProjection_of_mem_ne {i j : ℕ} (h : i ≠ j)
    {φ : Lp ℝ 2 (sphereMeasure (𝔼 6))} (hφ : φ ∈ sphericalHarmonic 6 i) :
    (sphericalHarmonic 6 j).starProjection φ = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact fun χ hχ => sphericalHarmonic_orthogonalFamily 6 h.symm ⟨χ, hχ⟩ ⟨φ, hφ⟩

/-- Pairings of the operator `ζ` with an element without component in the reached degrees. -/
private theorem band_zero (hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)))
    (c : Fin 7 → ℝ) (i j : ℕ) (h0 : i ≠ j) (h1 : i ≠ j + 2) (h2 : j ≠ i + 2)
    (φ : Lp ℝ 2 (sphereMeasure (𝔼 6))) (hφ : φ ∈ sphericalHarmonic 6 i)
    (ψ : Lp ℝ 2 (sphereMeasure (𝔼 6))) (hψ : ψ ∈ sphericalHarmonic 6 j) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) c φ, ψ⟫ = 0 := by
  have h := starProjection_quadraticOp_eq_zero hm c hφ h0.symm h2 h1
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal] at h
  rw [real_inner_comm]
  exact h ψ hψ

/-- `∫ ζ f g` as a sum over the degrees, for smooth scalar functions. -/
theorem hasSum_lengthDefect_mul (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {f g : (𝔼 6) → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j =>
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 j fun ξ => f ξ), harmonicProj 6 j fun ξ => g ξ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 j fun ξ => f ξ), harmonicProj 6 (j + 2) fun ξ => g ξ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 (j + 2) fun ξ => f ξ), harmonicProj 6 j fun ξ => g ξ⟫)
      (∫ ξ, lengthDefect u ξ * (f ξ * g ξ) ∂(sphereMeasure (𝔼 6))) := by
  have hF' : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => f ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 f hf.continuousOn
  have hG' : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have h := hasSum_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
    (T := quadraticOp (fun i => sphereMul 6 (e i)) fun i => 1 - x i)
    (fun φ ψ => quadraticOp_symm hm _ φ ψ)
    (fun i j h0 h1 h2 φ hφ ψ hψ => band_zero hm _ i j h0 h1 h2 φ hφ ψ hψ)
    (hF'.toLp _) (hG'.toLp _)
  have h1 : ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) (hF'.toLp _), hG'.toLp _⟫
      = ∫ ξ, lengthDefect u ξ * (f ξ * g ξ) ∂(sphereMeasure (𝔼 6)) := by
    have hq : ⇑(quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) (hF'.toLp _))
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => lengthDefect u ξ * f ξ := by
      filter_upwards [coeFn_quadraticOp e (fun i => 1 - x i) (hF'.toLp _), hF'.coeFn_toLp]
        with ξ h1 h2
      rw [h1, h2, lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2)]
    rw [inner_eq_integral_of_aeeq _ _ hq hG'.coeFn_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    ring
  rw [h1] at h
  simp only [← harmonicProj_of_ae_eq hF'.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hG'.coeFn_toLp.symm] at h
  exact h

/-- The projections of the even part: those of the function in even degrees, zero in odd ones. -/
theorem harmonicProj_evenPart {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicProj 6 j (fun ξ => 1 / 2 * (g ξ + g (-ξ)))
      = if Even j then harmonicProj 6 j (fun ξ => g ξ) else 0 := by
  have h1 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have h2 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) 2 (sphereMeasure (𝔼 6)) := by
    have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ :=
      continuous_sphere_restrict hg.continuousOn
    have h3 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ) := cg.comp continuous_neg
    have : CompactSpace (sphere (0 : 𝔼 6) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact h3.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (g ξ + g (-ξ)))
      = fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * g ξ + 1 / 2 * g (-ξ) := by
    funext ξ; ring
  rw [h3, harmonicProj_linear_combo (f := fun ξ : sphere (0 : 𝔼 6) 1 => g ξ)
    (g := fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) (1 / 2) (1 / 2) h1.coeFn_toLp.symm
    h2.coeFn_toLp.symm, harmonicProj_neg hg j, smul_smul, ← add_smul]
  split_ifs with hj
  · rw [hj.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; norm_num

/-- The projections of a constant function. -/
theorem harmonicProj_const (c : ℝ) {j : ℕ} (hj : j ≠ 0) :
    harmonicProj 6 j (fun _ => c) = 0 := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly
    (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have h1 : (fun _ : sphere (0 : 𝔼 6) 1 => c) =ᵐ[sphereMeasure (𝔼 6)] ⇑(c • φ) := by
    filter_upwards [Lp.coeFn_smul c φ, hφ1] with ξ h2 h3
    rw [h2, Pi.smul_apply, h3, map_one, smul_eq_mul, mul_one]
  rw [harmonicProj_of_ae_eq h1]
  exact starProjection_of_mem_ne hj.symm (Submodule.smul_mem _ c hφ)

/-- The coordinates of a link are smooth. -/
private theorem contDiffOn_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun ξ => u ξ α) {0}ᶜ :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hu.contDiffOn

/-- The projection to degree zero of a coordinate is that of its mean. -/
theorem harmonicProj_zero_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 0 (fun ξ => u ξ α) = harmonicProj 6 0 (fun _ => sphereAverage u α) := by
  obtain ⟨φ, -, h2⟩ := exists_harmonicProj_zero 6
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ cu
  have h3 : ∫ ξ, u ξ α ∂(sphereMeasure (𝔼 6)) = sphereAverage u α :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hi
  rw [h2 _ (contDiffOn_coord hu α), h2 (fun _ => sphereAverage u α) contDiffOn_const, h3]
  simp

/-- `u_0 = ū` almost everywhere. -/
theorem harmonicPart_zero (hu : IsSmoothLink 6 k u) :
    ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), harmonicPart u 0 ξ = sphereAverage u := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly
    (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have h1 : ∀ α, ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)),
      harmonicProj 6 0 (fun ξ => u ξ α) ξ = sphereAverage u α := fun α => by
    have h2 : (fun _ : sphere (0 : 𝔼 6) 1 => sphereAverage u α)
        =ᵐ[sphereMeasure (𝔼 6)] ⇑(sphereAverage u α • φ) := by
      filter_upwards [Lp.coeFn_smul (sphereAverage u α) φ, hφ1] with ξ h2 h3
      rw [h2, Pi.smul_apply, h3, map_one, smul_eq_mul, mul_one]
    rw [harmonicProj_zero_coord hu, harmonicProj_of_ae_eq h2,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hφ)]
    exact h2.symm
  filter_upwards [ae_all_iff.mpr h1] with ξ h3
  ext α
  exact h3 α

/-- The three-band sums of a sequence that vanishes in the odd degrees. -/
private theorem hasSum_even_terms {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [Fintype ι] {T : 𝓗 →L[ℝ] 𝓗} (hT : ∀ φ ψ, ⟪T φ, ψ⟫ = ⟪φ, T ψ⟫) (y : ℕ → ι → 𝓗)
    (P : ℕ → ι → 𝓗) (hP : ∀ j α, P j α = if Even j then y j α else 0) {A : ℝ}
    (h : HasSum (fun j => ∑ α, (⟪T (P j α), P j α⟫ + ⟪T (P j α), P (j + 2) α⟫
      + ⟪T (P (j + 2) α), P j α⟫)) A) :
    HasSum (fun i : ℕ => ∑ α, ⟪T (y (2 * i) α), y (2 * i) α⟫
      + 2 * ∑ α, ⟪T (y (2 * i) α), y (2 * i + 2) α⟫) A := by
  have hinj : Function.Injective fun i : ℕ => 2 * i := fun i j h => by simpa using h
  have h2 := (hinj.hasSum_iff fun j hj => ?_).mpr h
  · refine h2.congr_fun fun i => ?_
    have e1 : Even (2 * i) := even_two_mul i
    have e2 : Even (2 * i + 2) := by simp [parity_simps]
    have e3 : ∀ α, ⟪T (y (2 * i + 2) α), y (2 * i) α⟫ = ⟪T (y (2 * i) α), y (2 * i + 2) α⟫ :=
      fun α => by rw [hT, real_inner_comm]
    simp only [Function.comp_apply, hP, e1, e2, ite_true, Finset.sum_add_distrib, e3]
    ring
  · have e1 : ¬ Even j := fun h => hj ⟨j / 2, by
      obtain ⟨m, rfl⟩ := h
      show 2 * ((m + m) / 2) = m + m
      omega⟩
    simp [hP, e1]

/-- `∑ ∫ ζ p_α² = ∫ ζ |p|²`. -/
private theorem sum_integral_coord_mul (hu : IsSmoothLink 6 k u) :
    ∑ α, ∫ ξ, lengthDefect u ξ * (1 / 2 * (u ξ α + u (-ξ) α) * (1 / 2 * (u ξ α + u (-ξ) α)))
      ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have cα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cp
  have h4 : ∀ (α : Fin (k + 1)) (ξ : sphere (0 : 𝔼 6) 1),
      1 / 2 * (u ξ α + u (-ξ) α) = evenPart u ξ α := fun α ξ => rfl
  simp only [h4]
  rw [← integral_finsetSum _ fun α _ => integrable_sphere_of_continuous 6
    (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * (evenPart u ξ α * evenPart u ξ α))
    (cζ.mul ((cα α).mul (cα α)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- `∫ ζ |p|² = ∑ (M'_j + 2 N'_j)` over the even degrees. -/
theorem hasSum_even_weighted (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun i : ℕ => weightedMass u (2 * i) + 2 * weightedPair u (2 * i))
      (∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hsm : ∀ α, ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) {0}ᶜ := fun α =>
    contDiffOn_const.mul ((contDiffOn_coord hu α).add
      (contDiffOn_homExt_comp_neg (contDiffOn_coord hu α)))
  have h1 := hasSum_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
    hasSum_lengthDefect_mul hF hs (hsm α) (hsm α)
  have hP : ∀ j α, harmonicProj 6 j (fun ξ => 1 / 2 * (u ξ α + u (-ξ) α))
      = if Even j then harmonicProj 6 j (fun ξ => u ξ α) else 0 := fun j α =>
    harmonicProj_evenPart (contDiffOn_coord hu α) j
  have h2 := hasSum_even_terms (T := quadraticOp (fun i => sphereMul 6 (e i)) fun i => 1 - x i)
    (fun φ ψ => quadraticOp_symm hm _ φ ψ) (fun j α => harmonicProj 6 j fun ξ => u ξ α) _ hP h1
  have h5 : ∑ α, ∫ ξ, lengthDefect u ξ * (1 / 2 * (u ξ α + u (-ξ) α) * (1 / 2 * (u ξ α + u (-ξ) α)))
      ∂(sphereMeasure (𝔼 6)) = ∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    sum_integral_coord_mul hu
  rw [h5] at h2
  refine h2.congr_fun fun i => ?_
  rw [weightedPair, integral_lengthDefect_inner hF hs, weightedMass]
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [integral_lengthDefect_inner hF hs]

/-- The three-band sum of a sequence of degree zero. -/
private theorem band_sum_degree_zero {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {T : 𝓗 →L[ℝ] 𝓗} {P Q : ℕ → 𝓗} (hP : ∀ j, j ≠ 0 → P j = 0) {A : ℝ}
    (h : HasSum (fun j => ⟪T (P j), Q j⟫ + ⟪T (P j), Q (j + 2)⟫ + ⟪T (P (j + 2)), Q j⟫) A) :
    A = ⟪T (P 0), Q 0⟫ + ⟪T (P 0), Q 2⟫ := by
  have h1 := h.unique (hasSum_single 0 fun j hj => by simp [hP j hj, hP (j + 2) (by omega)])
  rw [h1, hP (0 + 2) (by norm_num)]
  simp

/-- `∫ ζ c g` for a constant `c` sees only the degrees zero and two of `g`. -/
theorem integral_lengthDefect_const_mul (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (c : ℝ) {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, lengthDefect u ξ * (c * g ξ) ∂(sphereMeasure (𝔼 6))
      = ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun _ => c), harmonicProj 6 0 fun ξ => g ξ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun _ => c), harmonicProj 6 2 fun ξ => g ξ⟫ :=
  band_sum_degree_zero (P := fun j => harmonicProj 6 j fun _ => c)
    (Q := fun j => harmonicProj 6 j fun ξ => g ξ) (fun _ hj => harmonicProj_const c hj)
    (hasSum_lengthDefect_mul hF hs (f := fun _ => c) contDiffOn_const hg)

/-- `∑ ∫ ζ ū_α p_α = ∫ ζ p · ū`. -/
private theorem sum_integral_mean_mul (hu : IsSmoothLink 6 k u) :
    ∑ α, ∫ ξ, lengthDefect u ξ * (sphereAverage u α * (1 / 2 * (u ξ α + u (-ξ) α)))
      ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have cα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cp
  have h6 : ∀ (α : Fin (k + 1)) (ξ : sphere (0 : 𝔼 6) 1),
      1 / 2 * (u ξ α + u (-ξ) α) = evenPart u ξ α := fun α ξ => rfl
  simp only [h6]
  rw [← integral_finsetSum _ fun α _ => integrable_sphere_of_continuous 6
    (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * (sphereAverage u α * evenPart u ξ α))
    (cζ.mul (continuous_const.mul (cα α)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp only [RCLike.inner_apply, conj_trivial]

/-- The projections of degree zero and two of the even part of a coordinate. -/
private theorem harmonicProj_even_coord (hu : IsSmoothLink 6 k u) {j : ℕ} (hj : Even j)
    (α : Fin (k + 1)) :
    harmonicProj 6 j (fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) = harmonicProj 6 j fun ξ => u ξ α := by
  rw [harmonicProj_evenPart (contDiffOn_coord hu α), ite_eq_left hj]

/-- The pairing with the mean, coordinate by coordinate. -/
private theorem integral_mean_coord (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (α : Fin (k + 1)) :
    ∫ ξ, lengthDefect u ξ * (sphereAverage u α * (1 / 2 * (u ξ α + u (-ξ) α)))
        ∂(sphereMeasure (𝔼 6))
      = ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun ξ => u ξ α), harmonicProj 6 0 fun ξ => u ξ α⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun ξ => u ξ α), harmonicProj 6 2 fun ξ => u ξ α⟫ := by
  have hsm : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) {0}ᶜ :=
    contDiffOn_const.mul ((contDiffOn_coord hu α).add
      (contDiffOn_homExt_comp_neg (contDiffOn_coord hu α)))
  have h := integral_lengthDefect_const_mul hF hs (sphereAverage u α) hsm
  rw [harmonicProj_even_coord hu Even.zero, harmonicProj_even_coord hu even_two,
    ← harmonicProj_zero_coord hu] at h
  exact h

/-- `∫ ζ p · ū = M'_0 + N'_0`. -/
private theorem hasSum_lengthDefect_mean (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6))
      = weightedMass u 0 + weightedPair u 0 := by
  have h5 : weightedMass u 0
      = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun ξ => u ξ α), harmonicProj 6 0 fun ξ => u ξ α⟫ := by
    rw [weightedMass]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact integral_lengthDefect_inner hF hs 0 0
  have h6 : weightedPair u 0
      = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun ξ => u ξ α), harmonicProj 6 2 fun ξ => u ξ α⟫ :=
    integral_lengthDefect_inner hF hs 0 2
  rw [← sum_integral_mean_mul hu, h5, h6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => integral_mean_coord hu hF hs α

/-- `U'_0 = |Vᵗ ū|²`. -/
private theorem transposeMass_zero (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    transposeMass u 0 = ‖(normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2 := by
  have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h1 : firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u := by
    rw [normalizedHarmonic, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have h2 : (firstHarmonic u).adjoint (sphereAverage u)
      = √(firstHarmonicMass u) • (normalizedHarmonic u).adjoint (sphereAverage u) := by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, h1, smul_apply, real_inner_smul_left]
  generalize (normalizedHarmonic u).adjoint (sphereAverage u) = a at h2 ⊢
  have h3 : ∫ ξ, ‖(firstHarmonic u).adjoint (harmonicPart u 0 ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∫ _, firstHarmonicMass u * ‖a‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae ?_
    filter_upwards [harmonicPart_zero hu] with ξ h
    rw [h, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
  have h4 : ∫ _, firstHarmonicMass u * ‖a‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u * ‖a‖ ^ 2 := by simp
  rw [transposeMass, h3, h4, mul_div_cancel_left₀ _ hs.ne']

/-- `‖Π_1 (V · u_0)‖² = |Vᵗ ū|² / 7`, which is also `∫ (V · ū)²`. -/
private theorem raisedMass_zero (hu : IsSmoothLink 6 k u) :
    raisedMass u 0 = ‖(normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2 / 7 ∧
      ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
        = ‖(normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2 / 7 := by
  have hVa : ∀ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫
      = ⟪ξ, (normalizedHarmonic u).adjoint (sphereAverage u)⟫ := fun ξ => by
    rw [ContinuousLinearMap.adjoint_inner_right]
  generalize (normalizedHarmonic u).adjoint (sphereAverage u) = a at hVa ⊢
  obtain ⟨v, hv, hv1, hv2⟩ := exists_linear_mem (d := 6) a
  constructor
  · have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), harmonicPart u 0 ξ⟫ : ℝ))
        =ᵐ[sphereMeasure (𝔼 6)] v := by
      filter_upwards [harmonicPart_zero hu, hv1] with ξ h h2
      rw [h, h2, hVa]
    have h2 : harmonicProj 6 (0 + 1) (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), harmonicPart u 0 ξ⟫ : ℝ)) = v :=
      (harmonicProj_of_ae_eq h1).trans (Submodule.starProjection_eq_self_iff.mpr hv)
    rw [raisedMass, h2, hv2]
    norm_num
  · have h1 := inner_eq_integral_of_aeeq v v hv1 hv1
    rw [real_inner_self_eq_norm_sq, hv2] at h1
    norm_num at h1
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [hVa]; ring

/-- `D'_0 = 7 ∫ (V · ū)²`. -/
private theorem contractionCost_zero (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    contractionCost u 0 = 7 * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)) := by
  rw [contractionCost, transposeMass_zero hu hs, (raisedMass_zero hu).1, (raisedMass_zero hu).2,
    loweredMass, ite_eq_left rfl]
  push_cast
  ring

/-- The terms of degree zero of the series of `ζ` and of the contraction cost. -/
theorem weighted_degree_zero (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    weightedMass u 0 = 0 ∧
      ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫
        ∂(sphereMeasure (𝔼 6)) = weightedPair u 0 ∧
      contractionCost u 0
        = 7 * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have h0 := harmonicPart_zero hu
  have hζ : ∫ ξ, lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    have i1 : Integrable (fun _ : sphere (0 : 𝔼 6) 1 => (1 : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ continuous_const
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cV.pow 2)
    simp only [lengthDefect]
    rw [integral_sub i1 i2, (lengthMean_mem hF hs).1]
    simp
  have hM : weightedMass u 0 = 0 := by
    rw [weightedMass, integral_congr_ae (g := fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖sphereAverage u‖ ^ 2 * lengthDefect u ξ) ?_, integral_const_mul, hζ, mul_zero]
    filter_upwards [h0] with ξ h
    rw [h]; ring
  refine ⟨hM, ?_, ?_⟩
  · -- the pairing with a constant
    have h1 := hasSum_lengthDefect_mean hu hF hs
    have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪evenPart u ξ, sphereAverage u⟫ : ℝ) := cp.inner continuous_const
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        lengthDefect u ξ * (⟪evenPart u ξ, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cζ.mul cg)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖sphereAverage u‖ ^ 2 * lengthDefect u ξ) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cζ)
    have h2 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        lengthDefect u ξ * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * ⟪evenPart u ξ, sphereAverage u⟫
          - ‖sphereAverage u‖ ^ 2 * lengthDefect u ξ := by
      funext ξ
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [h2, integral_sub i1 i2, integral_const_mul, hζ, h1, hM]
    ring
  · exact contractionCost_zero hu hs

end HarmonicMap
