module

public import HarmonicMap.Analysis.HarmonicLadder
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.SpectralGap

/-!
# Moments of functions on `S⁵` without harmonics of degree zero and one

`main.tex` lines 602–653 for scalar functions: the bound for `∫ x² g²`, the coupling of `x² v` with
the cubic harmonics of `g`, and the fourth moments of a unit vector. Here `x = ⟨ξ, e⟩`, `|e| = 1`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `‖Π₁ f‖² = (d + 1) |∫ f ξ|²`: the degree-one projection on `L²(S^d)`. -/
theorem norm_sq_proj_one {d : ℕ} (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖(sphericalHarmonic d 1).orthogonalProjectionOnto φ‖ ^ 2
      = ((d : ℝ) + 1) * ‖∫ ξ, φ ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2 := by
  sorry

section Aux

variable {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}

/-- `harmonicComponentSq` is the squared norm of the projection of the `L²` class. -/
theorem norm_sq_proj_toLp
    (hg : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) (j : ℕ) :
    ‖(sphericalHarmonic d j).orthogonalProjectionOnto (hg.toLp _)‖ ^ 2
      = harmonicComponentSq d j g := by
  unfold harmonicComponentSq
  rw [dite_eq_left hg]

/-- A function with mean zero is orthogonal to degree zero. -/
theorem inner_toLp_eq_zero_of_zero
    (hg : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    ∀ φ ∈ sphericalHarmonic d 0, ⟪φ, hg.toLp _⟫ = 0 := by
  intro φ hφ
  obtain ⟨P, hP, -, hφP⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const d P hP
  rw [inner_eq_integral_of_aeeq _ _ hφP hg.coeFn_toLp]
  simp only [hc]
  rw [integral_const_mul, h0, mul_zero]

/-- A function with vanishing first moments is orthogonal to degree one. -/
theorem inner_toLp_eq_zero_of_one
    (hg : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    ∀ φ ∈ sphericalHarmonic d 1, ⟪φ, hg.toLp _⟫ = 0 := by
  intro φ hφ
  obtain ⟨P, hP, -, hφP⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear d P hP
  rw [inner_eq_integral_of_aeeq _ _ hφP hg.coeFn_toLp]
  simp only [ha]
  exact h1 a

/-- `sphereMul` of the class of `g` is represented by `x g`. -/
theorem sphereMul_toLp (e : EuclideanSpace ℝ (Fin (d + 1)))
    (hg : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⇑(sphereMul d e (hg.toLp _)) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * g ξ := by
  filter_upwards [coeFn_sphereMul d e (hg.toLp _), hg.coeFn_toLp] with ξ h1 h2
  rw [h1, h2]

/-- **From functions to `L²` classes**: the class `γ` of `g` with all quantities that enter
`HarmonicLadder.quadratic_le`. -/
theorem exists_class_with_moments (e : EuclideanSpace ℝ (Fin (d + 1)))
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    ∃ γ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))),
      (∀ φ ∈ sphericalHarmonic d 0, ⟪φ, γ⟫ = 0) ∧ (∀ φ ∈ sphericalHarmonic d 1, ⟪φ, γ⟫ = 0) ∧
      (∀ j, ‖(sphericalHarmonic d j).orthogonalProjectionOnto γ‖ ^ 2
        = harmonicComponentSq d j g) ∧
      ‖γ‖ ^ 2 = ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      ‖sphereMul d e γ‖ ^ 2 = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * g ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      ‖(sphericalHarmonic d 1).orthogonalProjectionOnto (sphereMul d e γ)‖ ^ 2
        = ((d : ℝ) + 1) * ‖∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * g ξ)
            • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2 := by
  have hk := memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have hx := sphereMul_toLp e hk
  refine ⟨hk.toLp _, inner_toLp_eq_zero_of_zero hk h0, inner_toLp_eq_zero_of_one hk h1,
    norm_sq_proj_toLp hk, ?_, ?_, ?_⟩
  · rw [norm_sq_toLp_eq_integral]
    simp only [Real.norm_eq_abs, sq_abs]
  · rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hx hx]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    ring
  · rw [norm_sq_proj_one]
    congr 3
    refine integral_congr_ae ?_
    filter_upwards [hx] with ξ h
    rw [h]

/-- The coordinate function of `a` as an element of degree one, with its norm. -/
theorem exists_linear_mem (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∃ v ∈ sphericalHarmonic d 1, v =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        (fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) ∧
      ‖v‖ ^ 2 = ‖a‖ ^ 2 / ((d : ℝ) + 1) := by
  have hm : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (memLp_top_inner_sphere d a).mono_exponent le_top
  refine ⟨hm.toLp _, ?_, hm.coeFn_toLp, ?_⟩
  · rw [sphericalHarmonic_one_eq]
    exact Submodule.subset_span ⟨a, hm.coeFn_toLp⟩
  · rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hm.coeFn_toLp hm.coeFn_toLp,
      sphere_inner_moment, real_inner_self_eq_norm_sq]

end Aux

section Scalar

variable {g : EuclideanSpace ℝ (Fin 6) → ℝ}

/-- The weighted tail of the Parseval series of `∫ |∇g|² - 12 ∫ g²`: the eigenvalues of `S⁵` are
`12, 21, 32, 45, 60, …` in degrees `2, 3, 4, 5, 6, …` (`main.tex` lines 616 and 629–630). -/
theorem weighted_tail_le (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    9 * harmonicComponentSq 5 3 g + 20 * harmonicComponentSq 5 4 g
        + 33 * harmonicComponentSq 5 5 g
        + 48 * ((∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - harmonicComponentSq 5 2 g - harmonicComponentSq 5 3 g - harmonicComponentSq 5 4 g
          - harmonicComponentSq 5 5 g)
      ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
  sorry

/-- The cubic harmonics cost `λ₃ - λ₂ = 9` and have mass at most `∫ g²` (`main.tex` lines 629 and
647–648). -/
theorem cubicComponent_le (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    9 * harmonicComponentSq 5 3 g
        ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) ∧
      harmonicComponentSq 5 3 g ≤ ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
  sorry

/-- **The quadratic moment** (`main.tex` lines 614–634): for `g` without harmonics of degree zero
and one,
`∫ x² g² ≤ (23/200) ∫ g² + (89/50) · 6 |∫ x g ξ|² + (1/10) (∫ |∇g|² - 12 ∫ g²)`. -/
theorem sphere_quadratic_moment_le {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * g ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 23 / 200 * (∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        + 89 / 50 * (6 * ‖∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ * g ξ)
            • (ξ : EuclideanSpace ℝ (Fin 6)) ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))‖ ^ 2)
        + 1 / 10 * ((∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
          - 12 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) := by
  obtain ⟨γ, g0, g1, gj, gn, gx, gp⟩ := exists_class_with_moments (d := 5) e hg h0 h1
  have htail := weighted_tail_le hg h0 h1
  have key := (sphere_harmonicLadder (d := 5) he).quadratic_le_of_eq g0 g1 gj gn gx gp htail
  push_cast at key
  norm_num at key ⊢
  exact key

/-- The pairing `⟨x² v, g⟩` for the coordinate function `v = ⟨ξ, a⟩`. -/
theorem cubic_aux_moment {e : EuclideanSpace ℝ (Fin 6)}
    (hk : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin 6)))) (a : EuclideanSpace ℝ (Fin 6))
    {v : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))}
    (hv : v =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin 6))]
      (fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫)) :
    ⟪sphereMul 5 e (sphereMul 5 e v), hk.toLp _⟫
      = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ * g ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
  have h1 : ⇑(sphereMul 5 e (sphereMul 5 e v)) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin 6))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ := by
    filter_upwards [coeFn_sphereMul 5 e (sphereMul 5 e v), coeFn_sphereMul 5 e v, hv]
      with ξ h1 h2 h3
    rw [h1, h2, h3]
    ring
  rw [inner_eq_integral_of_aeeq _ _ h1 hk.coeFn_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- **The cubic coupling** (`main.tex` lines 636–647): `(∫ x² ⟨ξ, a⟩ g)² ≤ |a|² ‖Π₃ g‖² / 128`,
where `1 / 128 = (3 / 64) / 6`. -/
theorem sphere_cubic_moment_sq_le {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) (a : EuclideanSpace ℝ (Fin 6)) :
    (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ * g ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) ^ 2
      ≤ 1 / 128 * ‖a‖ ^ 2 * harmonicComponentSq 5 3 g := by
  have hk := memLp_sphere_of_continuousOn_homExt 5 g hg.continuousOn
  obtain ⟨v, hv, hva, hvn⟩ := exists_linear_mem (d := 5) a
  have key := (sphere_harmonicLadder (d := 5) he).cubic_le hv
    (inner_toLp_eq_zero_of_one (d := 5) hk h1)
  rw [cubic_aux_moment hk a hva, norm_sq_proj_toLp (d := 5) hk, hvn] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

/-- The cubic coupling for a direction `a ⊥ e`: the constant is `7 / 1920 = (7 / 320) / 6`
(`main.tex` lines 637–640). -/
theorem sphere_cubic_moment_sq_le_of_orthogonal {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin 6), ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ • g ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = 0) {a : EuclideanSpace ℝ (Fin 6)}
    (hae : ⟪a, e⟫ = 0) :
    (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ * g ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) ^ 2
      ≤ 7 / 1920 * ‖a‖ ^ 2 * harmonicComponentSq 5 3 g := by
  have hk := memLp_sphere_of_continuousOn_homExt 5 g hg.continuousOn
  obtain ⟨v, hv, hva, hvn⟩ := exists_linear_mem (d := 5) a
  have hv0 : ∀ φ ∈ sphericalHarmonic 5 0, ⟪φ, sphereMul 5 e v⟫ = 0 := by
    intro φ hφ
    obtain ⟨P, hP, -, hφP⟩ := exists_harmonicPoly_of_mem hφ
    obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const 5 P hP
    have h2 : ⇑(sphereMul 5 e v) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin 6))]
        fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin 6)), a⟫ := by
      filter_upwards [coeFn_sphereMul 5 e v, hva] with ξ h1 h2
      rw [h1, h2]
    rw [inner_eq_integral_of_aeeq _ _ hφP h2]
    simp only [hc]
    rw [integral_const_mul, sphere_inner_moment 5 e a, real_inner_comm, hae]
    simp
  have key := (sphere_harmonicLadder (d := 5) he).cubic_le_of_orthogonal hv hv0
    (inner_toLp_eq_zero_of_one (d := 5) hk h1)
  rw [cubic_aux_moment hk a hva, norm_sq_proj_toLp (d := 5) hk, hvn] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end Scalar

/-- **Fourth moments** (`main.tex` lines 650–653) in every dimension:
`(d + 1) (d + 3) ∫ ⟨ξ, e⟩² ⟨ξ, a⟩² = |a|² + 2 ⟨a, e⟩²` for `|e| = 1`. For `d = 5` this contains
`∫ x⁴ = 1 / 16` and `∫ x² ξ_i² = 1 / 48`. -/
theorem sphere_inner_sq_mul_inner_sq {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ((d : ℝ) + 1) * ((d : ℝ) + 3)
        * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖a‖ ^ 2 + 2 * ⟪a, e⟫ ^ 2 := by
  have hm := sphere_harmonicLadder (d := d) he
  obtain ⟨v, hv, hva, hvn⟩ := exists_linear_mem (d := d) a
  obtain ⟨p, hp, q, hq, hpq, hid⟩ := hm.succ 0 v hv
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmv : ⇑(sphereMul d e v) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ := by
    filter_upwards [coeFn_sphereMul d e v, hva] with ξ h1 h2
    rw [h1, h2]
  have h1 : ‖sphereMul d e v‖ ^ 2 = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
      * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hmv hmv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    ring
  have h2 : ‖sphereMul d e v‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [hpq, norm_add_sq_real, hm.orthogonal 2 0 (by norm_num) p hp q hq]
    ring
  -- `q` is the constant `⟨a, e⟩ / (d + 1)`
  obtain ⟨Q, hQ, -, hqQ⟩ := exists_harmonicPoly_of_mem hq
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const d Q hQ
  have hqc : ⇑q =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun _ => c := by
    filter_upwards [hqQ] with ξ h
    rw [h, hc]
  have h3 : ‖q‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hqc hqc, integral_const,
      probReal_univ, one_smul, sq]
  have h6 : ((d : ℝ) + 1) * c = ⟪a, e⟫ := by
    obtain ⟨o, ho, hoe⟩ := exists_mem_of_harmonicPoly (d := d) (j := 0) (P := 1)
      (MvPolynomial.isHomogeneous_one _ _) (by simp)
    have ho1 : ⇑o =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun _ => 1 := by
      filter_upwards [hoe] with ξ h
      rw [h, map_one]
    have h5 : ⟪o, sphereMul d e v⟫ = ⟪o, q⟫ := by
      rw [hpq, inner_add_right, hm.orthogonal 0 2 (by norm_num) o ho p hp, zero_add]
    rw [inner_eq_integral_of_aeeq _ _ ho1 hmv, inner_eq_integral_of_aeeq _ _ ho1 hqc] at h5
    simp only [one_mul] at h5
    rw [sphere_inner_moment d e a, integral_const, probReal_univ, one_smul,
      real_inner_comm] at h5
    rw [← h5]
    field_simp
  rw [← h1, h2]
  push_cast at hid
  rw [h3] at hid ⊢
  rw [hvn] at hid
  have h7 : ((d : ℝ) + 3) * ‖p‖ ^ 2 * ((d : ℝ) + 1)
      = ‖a‖ ^ 2 + ((d : ℝ) - 1) * c ^ 2 * ((d : ℝ) + 1) := by
    have := congrArg (· * ((d : ℝ) + 1)) hid
    simp only [add_mul] at this
    rw [div_mul_cancel₀ _ hd.ne'] at this
    linarith
  rw [← h6]
  nlinarith

/-- Bessel's inequality in degree one: `(d + 1) |∫ f ξ|² ≤ ∫ f²`. -/
theorem sphere_bessel_one {d : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : Continuous f) :
    ((d : ℝ) + 1) * ‖∫ ξ, f ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2
      ≤ ∫ ξ, f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hm : MemLp f 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ξ => hC ξ (Set.mem_univ _))
  have h1 := norm_sq_proj_one (hm.toLp f)
  have h2 : ∫ ξ, (hm.toLp f) ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, f ξ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with ξ h
    rw [h]
  rw [← h2, ← h1]
  have h3 := (sphericalHarmonic d 1).norm_orthogonalProjectionOnto_apply_le (hm.toLp f)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [norm_sq_toLp_eq_integral] at h4
  simpa only [Real.norm_eq_abs, sq_abs] using h4

end HarmonicMap
