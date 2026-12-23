module

public import HarmonicMap.Defs.ColumnField
public import HarmonicMap.Link.ColumnForms

/-!
# The column formula

`main.tex` lines 1237–1282, (E.8) and (E.9). For the function `V = N ξ + w₀ - χ u`,
`χ = χ₀ + ⟨ξ, a⟩`, and a unit vector `b` perpendicular to the range of `N`, the energy of the column
`q b - y V`, `q = u · V`, `y = u · b`, is compared with that of its scalar part `q`. The bound
`column_excess_ge` is used in II.2, II.5.1 and II.6.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `F - χ u` is smooth. -/
theorem contDiffOn_columnField (hu : IsSmoothLink 6 k u) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k)
    (a : 𝔼 6) (χ₀ : ℝ) : ContDiffOn ℝ ∞ (homExt (columnField u N w₀ a χ₀)) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) {0}ᶜ := by
    have h := contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)
    refine h.congr fun x _ => ?_
    simp only [homExt, innerSL_apply_apply, real_inner_comm a]
  exact ((contDiffOn_homExt_clm (d := 6) N).add contDiffOn_const).sub
    ((contDiffOn_const.add h1).smul hu.contDiffOn)

/-- `|∇f|²` for a linear function `f = ⟨ξ, a⟩`, and the value `u · N(∇f)`, in an orthonormal
basis. -/
theorem sum_linear_derivatives (N : (𝔼 6) →L[ℝ] 𝔼 k) (a : 𝔼 6) (y : 𝔼 k) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 6)) :
    ∑ i, (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫) ^ 2 = ‖a‖ ^ 2 - ⟪ξ, a⟫ ^ 2 ∧
      ∑ i, ⟪N (e i) - ⟪ξ, e i⟫ • N ξ, y⟫ * (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫)
        = ⟪y, N (a - ⟪ξ, a⟫ • ξ)⟫ ∧
      ∑ i, ‖N (e i) - ⟪ξ, e i⟫ • N ξ‖ ^ 2 = (∑ i, ‖N (e i)‖ ^ 2) - ‖N ξ‖ ^ 2 := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have s1 : ∀ x z : 𝔼 6, ∑ i, ⟪x, e i⟫ * ⟪e i, z⟫ = ⟪x, z⟫ := fun x z => e.sum_inner_mul_inner x z
  have s2 : ∑ i, ⟪ξ, e i⟫ ^ 2 = 1 := by
    have h := s1 ξ ξ
    rw [real_inner_self_eq_norm_sq, hξn, one_pow] at h
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e i) ξ, pow_two]
  have s3 : ∑ i, ⟪e i, a⟫ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← s1 a a]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e i) a, pow_two]
  have s4 := s1 ξ a
  have s5 : ∀ x : 𝔼 6, ∑ i, ⟪x, e i⟫ • N (e i) = N x := fun x => by
    conv_rhs => rw [← e.sum_repr' x]
    simp only [map_sum, map_smul, real_inner_comm x]
  have s6 : ∀ x : 𝔼 6, ∑ i, ⟪x, e i⟫ * ⟪N (e i), y⟫ = ⟪N x, y⟫ := fun x => by
    rw [← s5 x, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  have s7 : ∑ i, ⟪ξ, e i⟫ * ⟪N (e i), N ξ⟫ = ‖N ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [← s5 ξ]
    rw [sum_inner, s5 ξ]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ i, (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫) ^ 2 = ⟪e i, a⟫ ^ 2
        - 2 * ⟪ξ, a⟫ * (⟪ξ, e i⟫ * ⟪e i, a⟫) + ⟪ξ, a⟫ ^ 2 * ⟪ξ, e i⟫ ^ 2 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s2, s3, s4]
    ring
  · have h : ∀ i, ⟪N (e i) - ⟪ξ, e i⟫ • N ξ, y⟫ * (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫)
        = ⟪a, e i⟫ * ⟪N (e i), y⟫ - ⟪ξ, a⟫ * (⟪ξ, e i⟫ * ⟪N (e i), y⟫)
          - ⟪N ξ, y⟫ * (⟪ξ, e i⟫ * ⟪e i, a⟫) + ⟪N ξ, y⟫ * ⟪ξ, a⟫ * ⟪ξ, e i⟫ ^ 2 := fun i => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm (e i) a]; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s2, s4, s6]
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, real_inner_comm (N a),
      real_inner_comm (N ξ)]
    ring
  · have h : ∀ i, ‖N (e i) - ⟪ξ, e i⟫ • N ξ‖ ^ 2 = ‖N (e i)‖ ^ 2
        - 2 * (⟪ξ, e i⟫ * ⟪N (e i), N ξ⟫) + ‖N ξ‖ ^ 2 * ⟪ξ, e i⟫ ^ 2 := fun i => by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s2, s7]
    ring

/-- Expansion of `|A - (c B + t v)|²` for a unit vector `v ⟂ B`. -/
theorem normSq_sub_smul_add_smul (A B v : 𝔼 k) (c t : ℝ) (hv : ‖v‖ = 1) (hvB : ⟪v, B⟫ = 0) :
    ‖A - (c • B + t • v)‖ ^ 2 = ‖A‖ ^ 2 + t ^ 2 + c ^ 2 * ‖B‖ ^ 2 - 2 * (⟪A, v⟫ * t)
      - 2 * c * ⟪B, A⟫ := by
  have hBv : ⟪B, v⟫ = 0 := by rw [real_inner_comm]; exact hvB
  rw [norm_sub_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hBv,
    mul_pow, mul_pow, hv, real_inner_comm A B, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- `|∂(F - χ u)|²` on the sphere (`main.tex` lines 1259–1260). -/
theorem gradNormSq_columnField (hu : IsSmoothLink 6 k u) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k)
    (a : 𝔼 6) (χ₀ : ℝ) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    gradNormSq (homExt (columnField u N w₀ a χ₀)) ξ
      = ((∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) - ‖N ξ‖ ^ 2) + (‖a‖ ^ 2 - ⟪ξ, a⟫ ^ 2)
        + (χ₀ + ⟪ξ, a⟫) ^ 2 * gradNormSq (homExt u) ξ - 2 * ⟪u ξ, N (a - ⟪ξ, a⟫ • ξ)⟫
        - 2 * (χ₀ + ⟪ξ, a⟫) * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            N (EuclideanSpace.single i 1)⟫ := by
  set e := stdOrthonormalBasis ℝ (𝔼 6)
  have hun : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have h1 := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
  have h2 := hasFDerivAt_homExt_sphere (contDiffOn_homExt_clm (d := 6) N) hξ
  have h3 := hasFDerivAt_homExt_sphere (contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)) hξ
  have hvu := homExt_apply_sphere u hξ
  have hva := homExt_apply_sphere (fun ζ => innerSL ℝ a ζ) hξ
  have hf : homExt (columnField u N w₀ a χ₀) = fun x => homExt (fun ζ => N ζ) x + w₀
      - (χ₀ + homExt (fun ζ => innerSL ℝ a ζ) x) • homExt u x := by
    funext x
    simp only [homExt, columnField, innerSL_apply_apply, real_inner_comm a]
  have hd : ∀ v, fderiv ℝ (homExt (columnField u N w₀ a χ₀)) ξ v
      = (N v - ⟪ξ, v⟫ • N ξ) - ((χ₀ + ⟪ξ, a⟫) • conformalField u v ξ
        + (⟪v, a⟫ - ⟪ξ, v⟫ * ⟪ξ, a⟫) • u ξ) := fun v => by
    have h4 := (h2.add_const w₀).fun_sub ((h3.const_add χ₀).fun_smul h1)
    have e1 := conformalField_clm (d := 6) N v hξ
    have e2 := conformalField_clm (d := 6) (innerSL ℝ a) v hξ
    simp only [conformalField] at e1 e2
    rw [hf]
    refine (congrArg (fun T => T v) h4.fderiv).trans ?_
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hvu, hva, e1,
      e2, conformalField]
    simp only [innerSL_apply_apply, smul_eq_mul, real_inner_comm a]
  obtain ⟨s1, s2, s3⟩ := sum_linear_derivatives N a (u ξ) hξ e
  have s4 := sum_inner_conformalField_clm (d := 6) hu.contDiffOn N hξ
  have s5 : ∑ i, ‖N (e i)‖ ^ 2 = ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 := by
    have h := sum_inner_apply_orthonormalBasis e (EuclideanSpace.basisFun (Fin 7) ℝ) N N
    simpa only [real_inner_self_eq_norm_sq, EuclideanSpace.basisFun_apply] using h
  have hterm : ∀ i, ‖fderiv ℝ (homExt (columnField u N w₀ a χ₀)) ξ (e i)‖ ^ 2
      = ‖N (e i) - ⟪ξ, e i⟫ • N ξ‖ ^ 2 + (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫) ^ 2
        + (χ₀ + ⟪ξ, a⟫) ^ 2 * ‖fderiv ℝ (homExt u) ξ (e i)‖ ^ 2
        - 2 * (⟪N (e i) - ⟪ξ, e i⟫ • N ξ, u ξ⟫ * (⟪e i, a⟫ - ⟪ξ, e i⟫ * ⟪ξ, a⟫))
        - 2 * (χ₀ + ⟪ξ, a⟫) * ⟪conformalField u (e i) ξ,
          conformalField (fun ζ => N ζ) (e i) ξ⟫ := fun i => by
    rw [hd, conformalField_clm (d := 6) N (e i) hξ]
    exact normSq_sub_smul_add_smul _ _ _ _ _ hun (inner_conformalField_eq_zero (d := 6) hu (e i) hξ)
  change ∑ i, ‖fderiv ℝ (homExt (columnField u N w₀ a χ₀)) ξ (e i)‖ ^ 2 = _
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3, s5]
  rw [s4]
  rfl

/-- Linearity of the integral for five functions. -/
theorem integral_combination_five {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₀ f₁ f₂ f₃ f₄ : α → ℝ} (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x, (f₀ x + c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) ∂μ
      = (∫ x, f₀ x ∂μ) + c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ)
        + c₄ * ∫ x, f₄ x ∂μ := by
  have i1 : Integrable (fun x => f₀ x + c₁ * f₁ x) μ := h₀.add (h₁.const_mul c₁)
  have i2 : Integrable (fun x => f₀ x + c₁ * f₁ x + c₂ * f₂ x) μ := i1.add (h₂.const_mul c₂)
  have i3 : Integrable (fun x => f₀ x + c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    i2.add (h₃.const_mul c₃)
  rw [integral_add i3 (h₄.const_mul c₄), integral_add i2 (h₃.const_mul c₃),
    integral_add i1 (h₂.const_mul c₂), integral_add h₀ (h₁.const_mul c₁), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The scalar form of `q = u · F - χ` with any function `ψ` (`main.tex` lines 1256–1258). -/
theorem scalarJacobiBilin_columnField (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6)
    (χ₀ : ℝ) {ψ : (𝔼 6) → ℝ} (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    scalarJacobiBilin 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) ψ
      = ∫ ξ, ψ ξ * (6 * ⟪u ξ, N ξ⟫ - 2 * (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
              N (EuclideanSpace.single i 1)⟫) - 6 * ⟪(ξ : 𝔼 6), a⟫
            + (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * gradNormSq (homExt u) ξ
            + 6.25 * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) ∂(sphereMeasure (𝔼 6)) := by
  set V := columnField u N w₀ a χ₀ with hVdef
  have hU := hu.contDiffOn
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := contDiffOn_columnField hu N w₀ a χ₀
  have hl := contDiffOn_homExt_clm (d := 6) N
  have hun : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, N ξ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := hU.inner ℝ hl
  have huw : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, w₀⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hU.inner ℝ contDiffOn_const
  have huu : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, u ξ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := hU.inner ℝ hU
  have hfa : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := by
    refine (contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).congr fun x _ => ?_
    simp only [homExt, innerSL_apply_apply, real_inner_comm a]
  have hqs : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, (⟪u ξ, V ξ⟫ : ℝ)
      = ((⟪u ξ, N ξ⟫ + 1 * ⟪u ξ, w₀⟫) + (-χ₀) * ⟪u ξ, u ξ⟫) + (-1) * ⟪ξ, a⟫ := fun ξ hξ => by
    have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
    simp only [hVdef, columnField, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  have hs1 : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, N ξ⟫ + 1 * ⟪u ξ, w₀⟫ : ℝ))
      ({0}ᶜ : Set (𝔼 6)) := hun.add (contDiffOn_const.mul huw)
  have hs2 : ContDiffOn ℝ ∞ (homExt fun ξ => ((⟪u ξ, N ξ⟫ + 1 * ⟪u ξ, w₀⟫)
      + (-χ₀) * ⟪u ξ, u ξ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := hs1.add (contDiffOn_const.mul huu)
  rw [scalarJacobiBilin_congr_left (d := 6) _ hqs,
    scalarJacobiBilin_add_smul_left (d := 6) _ (-1) hU hs2 hfa hψ (fun ξ => rfl),
    scalarJacobiBilin_add_smul_left (d := 6) _ (-χ₀) hU hs1 huu hψ (fun ξ => rfl),
    scalarJacobiBilin_add_smul_left (d := 6) _ 1 hU hun huw hψ (fun ξ => rfl),
    scalarJacobiBilin_inner_clm (d := 6) hu hharm _ N hψ,
    scalarJacobiBilin_const (d := 6) hu hharm _ w₀ hψ, scalarJacobiBilin_one (d := 6) hu,
    scalarJacobiBilin_linear (d := 6) hU _ a hψ]
  -- continuity of all densities
  have cR : ∀ g : (𝔼 6) → ℝ, ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)) →
      Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ := fun g hg =>
    continuous_sphere_restrict hg.continuousOn
  have cψ := cR _ hψ
  have cn := cR _ hun
  have cw := cR _ huw
  have ca := cR _ hfa
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hU).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cD : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, (⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫ : ℝ) :=
    continuous_finsetSum _ fun i _ =>
      (((contDiffOn_conformalField hU _).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero).inner continuous_const)
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ψ ξ
      * ((((6 : ℕ) : ℝ) + 6.25) * ⟪u ξ, N ξ⟫ - 2 * ∑ i,
        ⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    (cψ.mul ((continuous_const.mul cn).sub (continuous_const.mul cD)))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, w₀⟫ : ℝ) * ψ ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cw.mul cψ)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ((6.25 : ℝ) - gradNormSq (homExt u) ξ)
      * ψ ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.sub ce).mul cψ)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ψ ξ
      * ((((6 : ℕ) : ℝ) + 6.25 - gradNormSq (homExt u) ξ) * ⟪(ξ : 𝔼 6), a⟫))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cψ.mul ((continuous_const.sub ce).mul ca))
  have h2 := integral_combination_five i1 i2 i3 i4 i4 6.25 (-χ₀) (-1) 0
  have h3 : ∀ B C D E : ℝ, B + 1 * (6.25 * C) + -χ₀ * D + -1 * E
      = B + 6.25 * C + -χ₀ * D + -1 * E + 0 * E := fun B C D E => by ring
  rw [h3, ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have e2 := hqs ξ ξ.2
  rw [real_inner_self_eq_norm_sq, hn] at e2
  simp only [e2]
  push_cast
  ring

/-- **(E.8).** The excess of the column `q b - y (F - χ u)` over the scalar form on
`q = u · F - χ`, for a unit vector `b` perpendicular to the range of `N`, `y = u · b`, before the
expansion of the squares. The term with the mean uses `(-Δ + h - |∇u|²) y = h y`. -/
theorem column_excess_eq (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k} (hb : ‖b‖ = 1)
    (hNb : ∀ v, ⟪N v, b⟫ = 0) :
    shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
        - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
      - scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
    = ∫ ξ, (⟪u ξ, b⟫ ^ 2 * (gradNormSq (homExt (columnField u N w₀ a χ₀)) ξ
          + 6.25 * ‖columnField u N w₀ a χ₀ ξ‖ ^ 2)
        + 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫ ^ 2
          * (6 * ⟪u ξ, N ξ⟫ - 2 * (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
              N (EuclideanSpace.single i 1)⟫) - 6 * ⟪(ξ : 𝔼 6), a⟫
            + (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * gradNormSq (homExt u) ξ
            + 6.25 * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫))
        - 2 * 6.25 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫))
        ∂(sphereMeasure (𝔼 6)) := by
  set V := columnField u N w₀ a χ₀ with hVdef
  have hU := hu.contDiffOn
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := contDiffOn_columnField hu N w₀ a χ₀
  have hy : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hU.inner ℝ contDiffOn_const
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, V ξ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := hU.inner ℝ hV
  have hyV : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ) • V ξ) ({0}ᶜ : Set (𝔼 6)) := hy.smul hV
  have hqb : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, V ξ⟫ : ℝ) • b) ({0}ᶜ : Set (𝔼 6)) :=
    hq.smul contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪(⟪u ξ, b⟫ : ℝ) • V ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hyV.inner ℝ contDiffOn_const
  -- the column as a sum of two fields
  have h1 := shiftedJacobiForm_add_smul (d := 6) 6.25 (-1) hU hyV hqb
  have e0 : (fun ξ => (⟪u ξ, V ξ⟫ : ℝ) • b - (⟪u ξ, b⟫ : ℝ) • V ξ)
      = fun ξ => (⟪u ξ, V ξ⟫ : ℝ) • b + (-1 : ℝ) • ((⟪u ξ, b⟫ : ℝ) • V ξ) := by
    funext ξ; rw [neg_one_smul, sub_eq_add_neg]
  rw [e0, h1, shiftedJacobiForm_smul_const (d := 6) _ hb hq,
    shiftedJacobiForm_height_smul (d := 6) hu hharm _ b hV,
    shiftedJacobiBilin_smul_const (d := 6) _ b hyV hq, scalarJacobiBilin_comm,
    scalarJacobiBilin_columnField hu hharm N w₀ a χ₀ hψ]
  -- the mean term
  have hz := scalarJacobiBilin_columnField hu hharm N w₀ a χ₀ hy
  rw [scalarJacobiBilin_comm, scalarJacobiBilin_const (d := 6) hu hharm _ b hq] at hz
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hU.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => V ξ :=
    continuous_sphere_restrict hV.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N ξ := N.continuous.comp continuous_subtype_val
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, V ξ⟫ : ℝ) := cu.inner cV
  have cn : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, N ξ⟫ : ℝ) := cu.inner cN
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hU).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cG : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt V) ξ :=
    (continuousOn_gradNormSq hV).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cD : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, (⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫ : ℝ) :=
    continuous_finsetSum _ fun i _ =>
      (((contDiffOn_conformalField hU _).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero).inner continuous_const)
  obtain ⟨Q, hQ⟩ : ∃ Q : sphere (0 : 𝔼 6) 1 → ℝ, ∀ ξ, Q ξ = 6 * ⟪u ξ, N ξ⟫ - 2 * (∑ i,
      ⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫)
      - 6 * ⟪(ξ : 𝔼 6), a⟫ + (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * gradNormSq (homExt u) ξ
      + 6.25 * ⟪u ξ, V ξ⟫ := ⟨_, fun ξ => rfl⟩
  have cQ : Continuous Q := by
    rw [funext hQ]
    exact ((((continuous_const.mul cn).sub (continuous_const.mul cD)).sub
      (continuous_const.mul cf)).add ((continuous_const.add cf).mul ce)).add
      (continuous_const.mul cq)
  simp only [← hVdef] at hz ⊢
  simp only [← hQ] at hz ⊢
  have i0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2
      * (gradNormSq (homExt V) ξ + 6.25 * ‖V ξ‖ ^ 2)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      ((cy.pow 2).mul (cG.add (continuous_const.mul (cV.norm.pow 2))))
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫ ^ 2 * Q ξ)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((continuous_const.add cf).mul (cy.pow 2)).mul cQ)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) * Q ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.mul cQ)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) * ⟪u ξ, V ξ⟫)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.mul cq)
  have iz : Integrable (fun _ : sphere (0 : 𝔼 6) 1 => (0 : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_const _
  have e1 : ∫ ξ, (⟪(⟪u ξ, b⟫ : ℝ) • V ξ, b⟫ : ℝ) * Q ξ ∂(sphereMeasure (𝔼 6))
      = -(∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫ ^ 2 * Q ξ ∂(sphereMeasure (𝔼 6)))
        + ⟪w₀, b⟫ * ∫ ξ, ⟪u ξ, b⟫ * Q ξ ∂(sphereMeasure (𝔼 6)) := by
    have h := integral_combination_five iz i1 i2 iz iz (-1) ⟪w₀, b⟫ 0 0
    simp only [integral_zero, zero_add, mul_zero, add_zero, neg_one_mul] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hVdef, columnField, real_inner_smul_left, inner_sub_left, inner_add_left, hNb]
    ring
  have e2 := integral_combination_five i0 i1 i3 iz iz 2 (-(2 * 6.25 * ⟪w₀, b⟫)) 0 0
  simp only [integral_zero, mul_zero, add_zero] at e2
  have e3 : ∫ ξ, ((⟪u ξ, b⟫ : ℝ) ^ 2 * (gradNormSq (homExt V) ξ + 6.25 * ‖V ξ‖ ^ 2)
        + 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫ ^ 2 * Q ξ)
        - 2 * 6.25 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, V ξ⟫)) ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, (⟪u ξ, b⟫ : ℝ) ^ 2 * (gradNormSq (homExt V) ξ + 6.25 * ‖V ξ‖ ^ 2)
          ∂(sphereMeasure (𝔼 6)))
        + 2 * (∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫ ^ 2 * Q ξ ∂(sphereMeasure (𝔼 6)))
        + -(2 * 6.25 * ⟪w₀, b⟫) * ∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [← e2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [e1, e3, ← hz]
  ring

/-- `|t du - 3 dN|² ≥ 0` on the sphere: the bound for the mixed derivative
(`main.tex` line 1278). -/
theorem mixed_derivative_nonneg (hu : IsSmoothLink 6 k u) (N : (𝔼 6) →L[ℝ] 𝔼 k) (t : ℝ) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    0 ≤ t ^ 2 * gradNormSq (homExt u) ξ - 6 * t * (∑ i,
        ⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫)
      + 9 * ((∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) - ‖N ξ‖ ^ 2) := by
  set e := stdOrthonormalBasis ℝ (𝔼 6)
  obtain ⟨-, -, s3⟩ := sum_linear_derivatives N 0 (u ξ) hξ e
  have s4 := sum_inner_conformalField_clm (d := 6) hu.contDiffOn N hξ
  have s5 : ∑ i, ‖N (e i)‖ ^ 2 = ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 := by
    have h := sum_inner_apply_orthonormalBasis e (EuclideanSpace.basisFun (Fin 7) ℝ) N N
    simpa only [real_inner_self_eq_norm_sq, EuclideanSpace.basisFun_apply] using h
  have h : 0 ≤ ∑ i, ‖t • conformalField u (e i) ξ
      - (3 : ℝ) • conformalField (fun ζ => N ζ) (e i) ξ‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hterm : ∀ i, ‖t • conformalField u (e i) ξ
      - (3 : ℝ) • conformalField (fun ζ => N ζ) (e i) ξ‖ ^ 2
      = t ^ 2 * ‖conformalField u (e i) ξ‖ ^ 2
        - 6 * t * ⟪conformalField u (e i) ξ, conformalField (fun ζ => N ζ) (e i) ξ⟫
        + 9 * ‖N (e i) - ⟪ξ, e i⟫ • N ξ‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, conformalField_clm (d := 6) N (e i) hξ]
    norm_num
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s3, s5] at h
  rw [s4] at h
  exact h

/-- **(E.8)–(E.9).** The lower bound for the excess with the weight `λ` for the mixed derivative:
`r' = 9 / λ - 1`, `b' = 3 - λ`, `S = |N|²`, `f = ⟨ξ, a⟩`, `χ = χ₀ + f`, `y = u · b`, and
the retained square `|N ξ + 6 χ u / (h + r')|²` (`main.tex` lines 1237–1300). -/
theorem column_excess_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k} (hb : ‖b‖ = 1)
    (hNb : ∀ v, ⟪N v, b⟫ = 0) {lam r' b' S : ℝ} (hlam : 0 < lam) (hr' : r' = 9 / lam - 1)
    (hb' : b' = 3 - lam) (hH : 0 < 6.25 + r')
    (hS : S = ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) :
    ∫ ξ, (⟪u ξ, b⟫ ^ 2 * (b' * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ)
          + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • ξ)⟫
          - (6.25 + 36 / (6.25 + r')) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - r' * S
          + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
          + (6.25 + r') * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + r')) • u ξ‖ ^ 2)
        - 2 * 6.25 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫))
        ∂(sphereMeasure (𝔼 6))
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
        - scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) := by
  rw [column_excess_eq hu hharm N w₀ a χ₀ hb hNb]
  have hU := hu.contDiffOn
  have hVs := contDiffOn_columnField hu N w₀ a χ₀
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hU.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => columnField u N w₀ a χ₀ ξ :=
    continuous_sphere_restrict hVs.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N ξ := N.continuous.comp continuous_subtype_val
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hU).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cG : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt (columnField u N w₀ a χ₀)) ξ :=
    (continuousOn_gradNormSq hVs).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cD : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, (⟪conformalField u (EuclideanSpace.single i 1) ξ, N (EuclideanSpace.single i 1)⟫ : ℝ) :=
    continuous_finsetSum _ fun i _ =>
      (((contDiffOn_conformalField hU _).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero).inner continuous_const)
  have cNa : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)) :=
    N.continuous.comp (continuous_const.sub (cf.smul continuous_subtype_val))
  have k1 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have k2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫ : ℝ) := cu.inner cNa
  have k3 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪N ξ, w₀⟫ : ℝ) := cN.inner continuous_const
  have k4 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + r')) • u ξ‖ ^ 2 :=
    (cN.add (((continuous_const.mul (continuous_const.add cf)).div_const _).smul cu)).norm.pow 2
  have k5 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ : ℝ) :=
    cu.inner cV
  have k6 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, N ξ⟫ : ℝ) := cu.inner cN
  have k7 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖columnField u N w₀ a χ₀ ξ‖ ^ 2 :=
    cV.norm.pow 2
  have k8 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ + (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_const.add cf
  refine integral_mono (integrable_sphere_of_continuous 6 _ ?_)
    (integrable_sphere_of_continuous 6 _ ?_) fun ξ => ?_
  · exact ((k1.pow 2).mul ((((((((continuous_const.mul ((k8.pow 2).mul ce)).add
      (continuous_const.sub (cf.pow 2))).sub ((continuous_const.mul k8).mul cf)).sub
      (continuous_const.mul k2)).sub (continuous_const.mul (k8.pow 2))).sub continuous_const).add
      (continuous_const.mul k3)).add continuous_const |>.add (continuous_const.mul k4))).sub
      (continuous_const.mul (k1.mul k5))
  · exact (((k1.pow 2).mul (cG.add (continuous_const.mul k7))).add (continuous_const.mul
      ((k8.mul (k1.pow 2)).mul
        (((((continuous_const.mul k6).sub (continuous_const.mul cD)).sub
          (continuous_const.mul cf)).add (k8.mul ce)).add (continuous_const.mul k5))))).sub
      (continuous_const.mul (k1.mul k5))
  · have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    have h1 := gradNormSq_columnField hu N w₀ a χ₀ ξ.2
    have h2 := mixed_derivative_nonneg hu N (lam * (χ₀ + ⟪(ξ : 𝔼 6), a⟫)) ξ.2
    have h3 : ‖columnField u N w₀ a χ₀ ξ‖ ^ 2 = ‖N ξ‖ ^ 2 + 2 * ⟪N ξ, w₀⟫ + ‖w₀‖ ^ 2
        - 2 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, N ξ⟫ + ⟪u ξ, w₀⟫) + (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 := by
      rw [columnField, norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, hn,
        real_inner_smul_right, inner_add_left, Real.norm_eq_abs, sq_abs, real_inner_comm (u ξ),
        real_inner_comm (u ξ)]
      ring
    have h4 : (⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ : ℝ)
        = ⟪u ξ, N ξ⟫ + ⟪u ξ, w₀⟫ - (χ₀ + ⟪(ξ : 𝔼 6), a⟫) := by
      rw [columnField, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn]
      ring
    have h5 : ∀ c : ℝ, ‖N ξ + c • u ξ‖ ^ 2 = ‖N ξ‖ ^ 2 + 2 * c * ⟪u ξ, N ξ⟫ + c ^ 2 := fun c => by
      rw [norm_add_sq_real, norm_smul, mul_pow, hn, real_inner_smul_right, Real.norm_eq_abs, sq_abs,
        real_inner_comm (u ξ)]
      ring
    simp only [h1, h3, h4, h5, ← hS]
    rw [← hS] at h2
    generalize (∑ i, (⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
      N (EuclideanSpace.single i 1)⟫ : ℝ)) = D at *
    generalize χ₀ + ⟪(ξ : 𝔼 6), a⟫ = χ at *
    have h6 := mul_nonneg (mul_nonneg (sq_nonneg (⟪u ξ, b⟫ : ℝ)) (inv_nonneg.mpr hlam.le)) h2
    have h7 : 36 / (6.25 + r') * χ ^ 2 = (6.25 + r') * (6 * χ / (6.25 + r')) ^ 2 := by
      field_simp; norm_num; ring
    have h8 : (6.25 + r') * (6 * χ / (6.25 + r')) = 6 * χ := by field_simp
    have h9 : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
    have h10 : r' = 9 * lam⁻¹ - 1 := by rw [hr', div_eq_mul_inv]
    rw [← sub_nonneg]
    refine h6.trans (le_of_eq ?_)
    generalize gradNormSq (homExt u) (ξ : 𝔼 6) = E at *
    generalize (⟪u ξ, b⟫ : ℝ) = y at *
    generalize (⟪u ξ, N ξ⟫ : ℝ) = p at *
    generalize 6 * χ / (6.25 + r') = c at *
    generalize 36 / (6.25 + r') = c' at *
    linear_combination (-(y ^ 2 * (S - ‖N ξ‖ ^ 2))) * h10 - y ^ 2 * h7 + 2 * y ^ 2 * p * h8
      + y ^ 2 * (lam * χ ^ 2 * E - 6 * χ * D) * h9 + y ^ 2 * χ ^ 2 * E * hb'

end HarmonicMap
