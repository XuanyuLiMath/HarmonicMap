module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.Parseval

/-!
# The operator `𝒯` by degrees

`main.tex` (E.A4), for every `d`; shared with Part III. On fields of degree `j ≥ 1` the form of `𝒯`
lies between `-j` and `j + d - 1`.

The paper finds the eigenvalues of `𝒯` from its divergence and its contraction with `ξ`. Here the
form is written with the operators `φ ↦ Π_{j±1}(ξ_b φ)` (`degreeStep`): the ladder identity,
polarized in `φ` and in the coordinate, gives the exact contribution of each degree
(`vector_ladder`), and the two bounds are the Cauchy–Schwarz inequality for the arrays
`Π_{j∓1}(ξ_b U_i)`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d : ℕ}

/-! ### Rotations -/

/-- Rotations are skew-symmetric on `L²(S^d)`. -/
theorem integral_mul_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, f ξ * angularDeriv i b g ξ ∂(sphereMeasure (𝔼 d))
      = -∫ ξ, angularDeriv i b f ξ * g ξ ∂(sphereMeasure (𝔼 d)) := by
  sorry

/-- `(ξ_i ∂_b - ξ_b ∂_i) P` is a harmonic homogeneous polynomial of the same degree, and it is
`angularDeriv i b P` on the sphere. -/
theorem angularDeriv_harmonicPoly {j : ℕ} (i b : Fin (d + 1)) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    (MvPolynomial.X i * MvPolynomial.pderiv b P - MvPolynomial.X b * MvPolynomial.pderiv i P :
        MvPolynomial (Fin (d + 1)) ℝ).IsHomogeneous j ∧
      (∑ l, (MvPolynomial.pderiv l) ((MvPolynomial.pderiv l)
        (MvPolynomial.X i * MvPolynomial.pderiv b P
          - MvPolynomial.X b * MvPolynomial.pderiv i P))) = 0 ∧
      ∀ ξ ∈ sphere (0 : 𝔼 d) 1,
        angularDeriv i b (fun x => MvPolynomial.eval (fun i => x i) P) ξ
          = MvPolynomial.eval (fun i => ξ i) (MvPolynomial.X i * MvPolynomial.pderiv b P
            - MvPolynomial.X b * MvPolynomial.pderiv i P) := by
  sorry

/-- The lower part of `ξ_b φ` is `∂_b P / (2 l + d + 1)`, for `φ` of degree `l + 1` with
polynomial `P`. -/
theorem degreeStep_ae_eq_pderiv {l : ℕ} (b : Fin (d + 1)) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) {φ : 𝓛 d}
    (hφ : φ =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P) :
    (fun ξ => (2 * (l : ℝ) + d + 1) * degreeStep d l b φ ξ) =ᵐ[sphereMeasure (𝔼 d)]
      fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) (MvPolynomial.pderiv b P) := by
  sorry

/-- The degree-`(l + 1)` part of the pairing of `f` with a rotation of `g`, in terms of the
degree-`(l + 1)` parts of `f` and `g`. -/
theorem inner_harmonicProj_angularDeriv (l : ℕ) (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ⟪harmonicProj d (l + 1) (fun ξ => f ξ), harmonicProj d (l + 1) (fun ξ => angularDeriv i b g ξ)⟫
      = (2 * (l : ℝ) + d + 1)
        * (⟪degreeStep d l i (harmonicProj d (l + 1) fun ξ => f ξ),
              degreeStep d l b (harmonicProj d (l + 1) fun ξ => g ξ)⟫
          - ⟪degreeStep d l b (harmonicProj d (l + 1) fun ξ => f ξ),
              degreeStep d l i (harmonicProj d (l + 1) fun ξ => g ξ)⟫) := by
  sorry

/-- Degree `0`: rotations of a function have mean `0`. -/
theorem harmonicProj_zero_angularDeriv (i b : Fin (d + 1)) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicProj d 0 (fun ξ => angularDeriv i b g ξ) = 0 := by
  sorry

/-- The densities `f (ξ_i ∂_b - ξ_b ∂_i) g` are integrable. -/
theorem integrable_mul_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ * angularDeriv i b g ξ)
      (sphereMeasure (𝔼 d)) := by
  have hc : ∀ j : Fin (d + 1), ContinuousOn (fun x : 𝔼 d => x j) {0}ᶜ := fun j =>
    (EuclideanSpace.proj j : (𝔼 d) →L[ℝ] ℝ).continuous.continuousOn
  have hD : ∀ v : 𝔼 d, ContinuousOn (fun x => fderiv ℝ (homExt g) x v) {0}ᶜ := fun v =>
    (hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  refine (integrable_sphere_of_continuousOn d (fun x => homExt f x * angularDeriv i b g x)
    (hf.continuousOn.mul (((hc i).mul (hD _)).sub ((hc b).mul (hD _))))).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hξ : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  simp [homExt, hξ]

/-- Parseval for the pairing of a smooth function with a rotation of a smooth function. -/
theorem hasSum_inner_harmonicProj_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => ⟪harmonicProj d j (fun ξ => f ξ),
        harmonicProj d j (fun ξ => angularDeriv i b g ξ)⟫)
      (∫ ξ, f ξ * angularDeriv i b g ξ ∂(sphereMeasure (𝔼 d))) := by
  sorry

/-! ### The vector ladder -/

/-- The ladder identity, polarized in the function and in the coordinate. -/
theorem ladder_polar (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 3) * (⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d (l + 2) b φ, degreeStep d (l + 2) a ψ⟫)
      = 2 * (if a = b then ⟪φ, ψ⟫ else 0)
        + (2 * (l : ℝ) + d - 1) * (⟪degreeStep d l a φ, degreeStep d l b ψ⟫
          + ⟪degreeStep d l b φ, degreeStep d l a ψ⟫) := by
  sorry

/-- Coordinates commute, and `ξ_a φ` has only the degrees `l` and `l + 2`:
`⟨Π_{l+2} ξ_a φ, Π_{l+2} ξ_b ψ⟩ + ⟨Π_l ξ_a φ, Π_l ξ_b ψ⟩` is symmetric in `a, b`. -/
theorem inner_degreeStep_add_comm (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    ⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d l a φ, degreeStep d l b ψ⟫
      = ⟪degreeStep d (l + 2) b φ, degreeStep d (l + 2) a ψ⟫
        + ⟪degreeStep d l b φ, degreeStep d l a ψ⟫ := by
  sorry

/-- `∑_b |ξ_b φ|² = |φ|²`, split into degrees. -/
theorem sum_normSq_degreeStep_add (l : ℕ) {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 + ∑ b, ‖degreeStep d l b φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  sorry

/-- `∑_b ‖Π_l(ξ_b φ)‖² = (l + 1) / (2 l + d + 1) ‖φ‖²` and
`∑_b ‖Π_{l+2}(ξ_b φ)‖² = (l + d) / (2 l + d + 1) ‖φ‖²` for `φ` of degree `l + 1`. -/
theorem sum_normSq_degreeStep (l : ℕ) {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) * ∑ b, ‖degreeStep d l b φ‖ ^ 2 = (l + 1) * ‖φ‖ ^ 2 ∧
      (2 * (l : ℝ) + d + 1) * ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 = (l + d) * ‖φ‖ ^ 2 := by
  have h1 := sum_normSq_degreeStep_add l hφ
  have h : ∀ b, (2 * (l : ℝ) + d + 3) * ‖degreeStep d (l + 2) b φ‖ ^ 2
      = ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖degreeStep d l b φ‖ ^ 2 := fun b => by
    have h := ladder_polar l b b hφ hφ
    simp only [real_inner_self_eq_norm_sq, ite_true] at h
    linarith
  have h2 : (2 * (l : ℝ) + d + 3) * ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2
      = (d + 1) * ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ∑ b, ‖degreeStep d l b φ‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp
  generalize ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 = X at h1 h2 ⊢
  generalize ∑ b, ‖degreeStep d l b φ‖ ^ 2 = Y at h1 h2 ⊢
  generalize ‖φ‖ ^ 2 = N at h1 h2 ⊢
  constructor
  · linear_combination (1 / 2 : ℝ) * (2 * (l : ℝ) + d + 3) * h1 - (1 / 2 : ℝ) * h2
  · linear_combination (1 / 2 : ℝ) * (2 * (l : ℝ) + d - 1) * h1 + (1 / 2 : ℝ) * h2

/-- The antisymmetric pairing of two lower parts, in terms of the symmetric ones. -/
theorem inner_degreeStep_sub (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l a φ, degreeStep d l b ψ⟫
        - ⟪degreeStep d l b φ, degreeStep d l a ψ⟫)
      = (if a = b then ⟪φ, ψ⟫ else 0)
        + (2 * (l : ℝ) + d - 1) * ⟪degreeStep d l a φ, degreeStep d l b ψ⟫
        - (2 * (l : ℝ) + d + 3) * ⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫ := by
  have h1 := ladder_polar l a b hφ hψ
  have h2 := inner_degreeStep_add_comm l a b hφ hψ
  linear_combination (1 / 2 : ℝ) * h1 + (2 * (l : ℝ) + d + 3) / 2 * h2

/-- **The form of `𝒯` on degree `l + 1`.** With `w = ∑_i ξ_i φ_i`,
`(2l + d + 1) ∑_{i,b} (⟨Π_l ξ_i φ_i, Π_l ξ_b φ_b⟩ - ⟨Π_l ξ_b φ_i, Π_l ξ_i φ_b⟩)
= ∑ ‖φ_i‖² + (2l + d - 1) ‖Π_l w‖² - (2l + d + 3) ‖Π_{l+2} w‖²`. -/
theorem vector_ladder (l : ℕ) {φ : Fin (d + 1) → 𝓛 d}
    (hφ : ∀ i, φ i ∈ sphericalHarmonic d (l + 1)) :
    ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
        - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫)
      = ∑ i, ‖φ i‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖∑ i, degreeStep d l i (φ i)‖ ^ 2
        - (2 * (l : ℝ) + d + 3) * ‖∑ i, degreeStep d (l + 2) i (φ i)‖ ^ 2 := by
  have hn : ∀ j, ‖∑ i, degreeStep d j i (φ i)‖ ^ 2
      = ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫ := fun j => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp only [inner_degreeStep_sub l _ _ (hφ _) (hφ _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    real_inner_self_eq_norm_sq, ← Finset.mul_sum, hn]

/-- The bounds `-(l + 1)` and `l + d` for the form of `𝒯` on degree `l + 1`. -/
theorem vector_ladder_bounds (l : ℕ) {φ : Fin (d + 1) → 𝓛 d}
    (hφ : ∀ i, φ i ∈ sphericalHarmonic d (l + 1)) :
    -((l : ℝ) + 1) * ∑ i, ‖φ i‖ ^ 2
        ≤ ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
          - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫) ∧
      ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
          - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫)
        ≤ ((l : ℝ) + d) * ∑ i, ‖φ i‖ ^ 2 := by
  -- Cauchy–Schwarz for the array `(i, b) ↦ Π_j(ξ_b φ_i)` and its transpose
  have hcs : ∀ j, ∑ i, ∑ b, ⟪degreeStep d j b (φ i), degreeStep d j i (φ b)⟫
      ≤ ∑ i, ∑ b, ‖degreeStep d j b (φ i)‖ ^ 2 := fun j => by
    have h : ∀ i b, ⟪degreeStep d j b (φ i), degreeStep d j i (φ b)⟫
        ≤ 1 / 2 * (‖degreeStep d j b (φ i)‖ ^ 2 + ‖degreeStep d j i (φ b)‖ ^ 2) := fun i b => by
      have := real_inner_le_norm (degreeStep d j b (φ i)) (degreeStep d j i (φ b))
      nlinarith [sq_nonneg (‖degreeStep d j b (φ i)‖ - ‖degreeStep d j i (φ b)‖)]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => h i b).trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i b => ‖degreeStep d j i (φ b)‖ ^ 2)]
    ring
  have hn : ∀ j, 0 ≤ ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫ := fun j => by
    have : ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫
        = ‖∑ i, degreeStep d j i (φ i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum]
    rw [this]; positivity
  have hlow : (2 * (l : ℝ) + d + 1) * ∑ i, ∑ b, ‖degreeStep d l b (φ i)‖ ^ 2
      = (l + 1) * ∑ i, ‖φ i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (sum_normSq_degreeStep l (hφ i)).1
  have hup : (2 * (l : ℝ) + d + 1) * ∑ i, ∑ b, ‖degreeStep d (l + 2) b (φ i)‖ ^ 2
      = (l + d) * ∑ i, ‖φ i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (sum_normSq_degreeStep l (hφ i)).2
  have hcomm : ∑ i, ∑ b, ⟪degreeStep d (l + 2) i (φ i), degreeStep d (l + 2) b (φ b)⟫
        + ∑ i, ∑ b, ⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
      = ∑ i, ∑ b, ⟪degreeStep d (l + 2) b (φ i), degreeStep d (l + 2) i (φ b)⟫
        + ∑ i, ∑ b, ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫ := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      inner_degreeStep_add_comm l i b (hφ i) (hφ b)
  have hc : (0 : ℝ) ≤ 2 * (l : ℝ) + d + 1 := by positivity
  have a1 := mul_le_mul_of_nonneg_left (hcs l) hc
  have a2 := mul_le_mul_of_nonneg_left (hcs (l + 2)) hc
  have a3 := mul_nonneg hc (hn l)
  have a4 := mul_nonneg hc (hn (l + 2))
  have a5 := congrArg (fun t => (2 * (l : ℝ) + d + 1) * t) hcomm
  simp only [mul_add] at a5
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  constructor <;> linarith

/-! ### The degree decomposition of `∫ U · 𝒯 U` -/

/-- `harmonicComponentSq` is the squared norm of `harmonicProj`. -/
theorem harmonicComponentSq_eq_normSq (d j : ℕ) (g : (𝔼 d) → ℝ) :
    harmonicComponentSq d j g = ‖harmonicProj d j fun ξ => g ξ‖ ^ 2 := by
  classical
  unfold harmonicComponentSq harmonicProj
  split_ifs with h
  · rfl
  · simp

/-- `Π_j g` has degree `j`. -/
theorem harmonicProj_mem (d j : ℕ) (g : sphere (0 : 𝔼 d) 1 → ℝ) :
    harmonicProj d j g ∈ sphericalHarmonic d j := by
  unfold harmonicProj
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact Submodule.zero_mem _

/-- `Π_m(ξ · U_j) = ∑_i Π_m(ξ_i Π_j U_i)`. -/
theorem harmonicProj_inner_degreePart (j m : ℕ) (U : (𝔼 d) → 𝔼 d) :
    harmonicProj d m (fun ξ => ⟪(ξ : 𝔼 d), degreePart d j U ξ⟫)
      = ∑ i, degreeStep d m i (harmonicProj d j fun ξ => U ξ i) := by
  sorry

/-- The degree-`(l + 1)` contribution as a form in the multiplication operators. -/
theorem degreeCurrent_succ (l : ℕ) (U : (𝔼 d) → 𝔼 d) :
    degreeCurrent d (l + 1) U
      = ∑ i, ∑ b, (2 * (l : ℝ) + d + 1)
        * (⟪degreeStep d l i (harmonicProj d (l + 1) fun ξ => U ξ i),
              degreeStep d l b (harmonicProj d (l + 1) fun ξ => U ξ b)⟫
          - ⟪degreeStep d l b (harmonicProj d (l + 1) fun ξ => U ξ i),
              degreeStep d l i (harmonicProj d (l + 1) fun ξ => U ξ b)⟫) := by
  rw [vector_ladder l (φ := fun i => harmonicProj d (l + 1) fun ξ => U ξ i)
    (fun i => harmonicProj_mem d _ _)]
  simp only [degreeCurrent, harmonicComponentSq_eq_normSq, harmonicProj_inner_degreePart,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  push_cast
  ring_nf

/-- Constants do not contribute. -/
theorem degreeCurrent_zero (U : (𝔼 d) → 𝔼 d) : degreeCurrent d 0 U = 0 := by
  sorry

/-- The first harmonic contributes `((tr B)² - tr B²) / (d + 1)`, `B = firstHarmonic U`. -/
theorem degreeCurrent_one {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
    degreeCurrent d 1 U
      = ((∑ i, firstHarmonic U (EuclideanSpace.single i 1) i) ^ 2
          - ∑ i, ∑ b, firstHarmonic U (EuclideanSpace.single i 1) b
            * firstHarmonic U (EuclideanSpace.single b 1) i) / (d + 1) := by
  sorry

/-- The eigenvalue bounds of (E.A4): `-j ≤ 𝒯 ≤ j + d - 1` on degree `j ≥ 1`. -/
theorem degreeCurrent_bounds {j : ℕ} (hj : 1 ≤ j) (U : (𝔼 d) → 𝔼 d) :
    -(j : ℝ) * (∑ i, harmonicComponentSq d j fun ξ => U ξ i) ≤ degreeCurrent d j U ∧
      degreeCurrent d j U ≤ ((j : ℝ) + d - 1) * ∑ i, harmonicComponentSq d j fun ξ => U ξ i := by
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have h := vector_ladder_bounds l (φ := fun i => harmonicProj d (l + 1) fun ξ => U ξ i)
    (fun i => harmonicProj_mem d _ _)
  simp only [degreeCurrent_succ, harmonicComponentSq_eq_normSq]
  push_cast
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

/-- **(E.A4).** `∫ U · 𝒯 U` is the sum of the contributions of the degrees. -/
theorem hasSum_degreeCurrent {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
    HasSum (fun j => degreeCurrent d j U)
      (∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d))) := by
  have hc : ∀ i, ContDiffOn ℝ ∞ (homExt fun ξ => U ξ i) {0}ᶜ := fun i =>
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : (𝔼 d) →L[ℝ] ℝ) hU
  have h := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasSum_sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
      hasSum_inner_harmonicProj_angularDeriv i b (hc i) (hc b)
  have hv : ∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∑ i, ∑ b, ∫ ξ, U ξ i * angularDeriv i b (fun ζ => U ζ b) ξ ∂(sphereMeasure (𝔼 d)) := by
    have hp : ∀ ξ : 𝔼 d, ⟪U ξ, currentOperator U ξ⟫
        = ∑ i, ∑ b, U ξ i * angularDeriv i b (fun ζ => U ζ b) ξ := fun ξ => by
      simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    simp only [hp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ =>
      integrable_mul_angularDeriv i b (hc i) (hc b)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun b _ =>
      integrable_mul_angularDeriv i b (hc i) (hc b)
  rw [hv]
  have ht : (fun j => degreeCurrent d j U) = fun j => ∑ i, ∑ b,
      ⟪harmonicProj d j (fun ξ => U ξ i),
        harmonicProj d j (fun ξ => angularDeriv i b (fun ζ => U ζ b) ξ)⟫ := by
    funext j
    rcases j with _ | l
    · simp only [degreeCurrent_zero, harmonicProj_zero_angularDeriv _ _ (hc _), inner_zero_right,
        Finset.sum_const_zero]
    · rw [degreeCurrent_succ]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
        (inner_harmonicProj_angularDeriv l i b (hc i) (hc b)).symm
  rw [ht]
  exact h

end HarmonicMap
