module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rotations of an orthonormal pair in its plane
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Two orthogonal unit vectors as an orthonormal family. -/
theorem orthonormal_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b b' : F}
    (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (h : ⟪b, b'⟫ = 0) : Orthonormal ℝ ![b, b'] := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    exacts [hb, hb']
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, (real_inner_comm _ _).trans h, absurd rfl hij]

/-- Two orthonormal vectors can be rotated in their plane so that their images under `A` are
orthogonal. -/
theorem exists_rotation_orthogonal {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) {e e' : E} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (h : ⟪e, e'⟫ = 0) :
    ∃ f f' : E, ‖f‖ = 1 ∧ ‖f'‖ = 1 ∧ ⟪f, f'⟫ = 0 ∧ ⟪A f, A f'⟫ = 0 ∧
      ‖A f‖ ^ 2 + ‖A f'‖ ^ 2 = ‖A e‖ ^ 2 + ‖A e'‖ ^ 2 := by
  -- the angle `θ` with `2 θ = arg (D + 2 p i)`, `D = |A e|² - |A e'|²`, `p = A e · A e'`
  set z : ℂ := ⟨‖A e‖ ^ 2 - ‖A e'‖ ^ 2, 2 * ⟪A e, A e'⟫⟩ with hz
  set θ := z.arg / 2 with hθ
  have h1 : ‖z‖ * Real.cos (2 * θ) = ‖A e‖ ^ 2 - ‖A e'‖ ^ 2 := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_cos_arg]
  have h2 : ‖z‖ * Real.sin (2 * θ) = 2 * ⟪A e, A e'⟫ := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_sin_arg]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hn : ∀ a b : ℝ, ‖a • e + b • e'‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul, he,
      he', mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hone : ∀ {v : E}, ‖v‖ ^ 2 = 1 → ‖v‖ = 1 := fun {v} hv =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 hv
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hee' : ⟪e', e'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he']; norm_num
  have h' : ⟪e', e⟫ = 0 := by rw [real_inner_comm]; exact h
  refine ⟨Real.cos θ • e + Real.sin θ • e', (-Real.sin θ) • e + Real.cos θ • e', hone ?_, hone ?_,
    ?_, ?_, ?_⟩
  · rw [hn]; linarith
  · rw [hn]; linarith
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee,
      hee', h, h']; ring
  · have h3 : ⟪A (Real.cos θ • e + Real.sin θ • e'), A ((-Real.sin θ) • e + Real.cos θ • e')⟫
        = Real.cos (2 * θ) * ⟪A e, A e'⟫
          - Real.sin (2 * θ) / 2 * (‖A e‖ ^ 2 - ‖A e'‖ ^ 2) := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (A e) (A e')]
      rw [Real.cos_two_mul', Real.sin_two_mul]; ring
    rw [h3]
    rcases eq_or_ne ‖z‖ 0 with h0 | h0
    · rw [h0, zero_mul] at h1 h2
      rw [← h1]; linear_combination (Real.cos (2 * θ) / 2) * (-h2)
    · have h4 : ‖z‖ * (Real.cos (2 * θ) * ⟪A e, A e'⟫
          - Real.sin (2 * θ) / 2 * (‖A e‖ ^ 2 - ‖A e'‖ ^ 2)) = 0 := by
        linear_combination ⟪A e, A e'⟫ * h1 - (‖A e‖ ^ 2 - ‖A e'‖ ^ 2) / 2 * h2
      exact (mul_eq_zero.1 h4).resolve_left h0
  · simp only [map_add, map_smul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (A e) (A e')]
    linear_combination (⟪A e, A e⟫ + ⟪A e', A e'⟫) * hcs

end HarmonicMap
