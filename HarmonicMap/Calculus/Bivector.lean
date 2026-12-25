module

public import HarmonicMap.Defs.SixSphereExterior

/-!
# Inner products and bilinearity of the exterior product

`main.tex` II.A.2. The exterior product `a ∧ b` is skew and bilinear, and its inner products obey
the Gram identity `⟨a ∧ b, c ∧ e⟩ = (a · c)(b · e) - (a · e)(b · c)`. In particular
`|a ∧ b|² = |a|² |b|² - (a · b)²`.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ}

/-- The exterior product is additive in its first argument. -/
theorem bivector_add_left (a a' b : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector (a + a') b = bivector a b + bivector a' b := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.add_apply]
  ring

/-- The exterior product is additive in its second argument. -/
theorem bivector_add_right (a b b' : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector a (b + b') = bivector a b + bivector a b' := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.add_apply]
  ring

/-- The exterior product is subtractive in its first argument. -/
theorem bivector_sub_left (a a' b : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector (a - a') b = bivector a b - bivector a' b := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.sub_apply]
  ring

/-- The exterior product is subtractive in its second argument. -/
theorem bivector_sub_right (a b b' : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector a (b - b') = bivector a b - bivector a b' := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.sub_apply]
  ring

/-- The exterior product is homogeneous in its first argument. -/
theorem bivector_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector (c • a) b = c • bivector a b := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The exterior product is homogeneous in its second argument. -/
theorem bivector_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    bivector a (c • b) = c • bivector a b := by
  ext α
  simp only [bivector, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The Gram identity `⟨a ∧ b, c ∧ e⟩ = (a · c)(b · e) - (a · e)(b · c)`. -/
theorem inner_bivector (a b c e : EuclideanSpace ℝ (Fin (k + 1))) :
    ⟪bivector a b, bivector c e⟫ = ⟪a, c⟫ * ⟪b, e⟫ - ⟪a, e⟫ * ⟪b, c⟫ := by
  have hsqrt : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have straight : ∀ f g : Fin (k + 1) → ℝ, ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ i, g i) :=
    fun f g => (Fintype.sum_mul_sum f g).symm
  have cross : ∀ f g : Fin (k + 1) → ℝ, ∑ i, ∑ j, f j * g i = (∑ i, f i) * (∑ i, g i) := by
    intro f g; rw [Finset.sum_comm]; exact (Fintype.sum_mul_sum f g).symm
  simp only [bivector, PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type]
  have key : ∀ i j : Fin (k + 1),
      (a i * b j - a j * b i) / √2 * ((c i * e j - c j * e i) / √2)
        = ((a i * c i) * (b j * e j) - (a i * e i) * (b j * c j)
          + ((a j * c j) * (b i * e i) - (a j * e j) * (b i * c i))) / 2 := by
    intro i j; rw [div_mul_div_comm, hsqrt]; ring
  simp only [key, ← Finset.sum_div]
  rw [div_eq_iff (two_ne_zero)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [straight (fun i => a i * c i) (fun i => b i * e i),
    straight (fun i => a i * e i) (fun i => b i * c i),
    cross (fun i => a i * c i) (fun i => b i * e i),
    cross (fun i => a i * e i) (fun i => b i * c i)]
  ring

/-- `|a ∧ b|² = |a|² |b|² - (a · b)²`. -/
theorem normSq_bivector (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖bivector a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_bivector, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

end HarmonicMap
