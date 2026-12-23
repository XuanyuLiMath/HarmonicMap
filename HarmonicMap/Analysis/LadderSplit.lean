module

public import HarmonicMap.Defs.HarmonicLadder
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The ladder identity, polarized

`HarmonicLadder` states the ladder identity for the square of one operator on one vector. For a
family `m a` of ladders that is linear in the vector `a`, the identity is polarized here in `a` and
in the argument. Stated in an abstract Hilbert space.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The projections of `p + q` onto two orthogonal subspaces containing `p` and `q`. -/
theorem starProjection_add_of_orthogonal {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] {K K' : Submodule ℝ 𝓗} [K.HasOrthogonalProjection]
    (h : ∀ x ∈ K, ∀ y ∈ K', ⟪x, y⟫ = 0) {p q : 𝓗} (hp : p ∈ K) (hq : q ∈ K') :
    K.starProjection (p + q) = p := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp fun w hw => ?_
  rw [add_sub_cancel_left, real_inner_comm]
  exact h w hw q hq

/-- Polarization of `c ‖S a φ‖² = ‖a‖² ‖φ‖² + c' ‖T a φ‖²` in both arguments. -/
theorem polarize_bilinear {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S T : E → V → W) (K : Submodule ℝ V) (c c' : ℝ)
    (hS : ∀ a b φ, S (a + b) φ = S a φ + S b φ) (hS' : ∀ a φ ψ, S a (φ + ψ) = S a φ + S a ψ)
    (hT : ∀ a b φ, T (a + b) φ = T a φ + T b φ) (hT' : ∀ a φ ψ, T a (φ + ψ) = T a φ + T a ψ)
    (h : ∀ a, ∀ φ ∈ K, c * ‖S a φ‖ ^ 2 = ‖a‖ ^ 2 * ‖φ‖ ^ 2 + c' * ‖T a φ‖ ^ 2) (a b : E) {φ ψ : V}
    (hφ : φ ∈ K) (hψ : ψ ∈ K) :
    c * (⟪S a φ, S b ψ⟫ + ⟪S b φ, S a ψ⟫)
      = 2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + c' * (⟪T a φ, T b ψ⟫ + ⟪T b φ, T a ψ⟫) := by
  have h1 : ∀ φ ∈ K, c * ⟪S a φ, S b φ⟫ = ⟪a, b⟫ * ‖φ‖ ^ 2 + c' * ⟪T a φ, T b φ⟫ := fun φ hφ => by
    have e1 := h (a + b) φ hφ
    have e2 := h a φ hφ
    have e3 := h b φ hφ
    rw [hS, hT, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at e1
    linear_combination (1 / 2 : ℝ) * (e1 - e2 - e3)
  have e1 := h1 (φ + ψ) (K.add_mem hφ hψ)
  have e2 := h1 φ hφ
  have e3 := h1 ψ hψ
  rw [hS', hS', hT', hT', norm_add_sq_real] at e1
  simp only [inner_add_left, inner_add_right] at e1
  rw [real_inner_comm (S a ψ) (S b φ), real_inner_comm (T a ψ) (T b φ)]
  linear_combination e1 - e2 - e3

section Family

variable {E 𝓗 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {d : ℕ} {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]
  {m : E → 𝓗 →L[ℝ] 𝓗}

/-- For a family of ladders `m a`, homogeneous in the vector `a`: `m a φ` has only the degrees `l`
and `l + 2` if `φ` has degree `l + 1`, and its parts satisfy the ladder identity. -/
theorem ladder_split (hsmul : ∀ (t : ℝ) a φ, m (t • a) φ = t • m a φ)
    (hm : ∀ a, ‖a‖ = 1 → HarmonicLadder d H (m a)) (l : ℕ) (a : E) {φ : 𝓗} (hφ : φ ∈ H (l + 1)) :
    m a φ = (H (l + 2)).starProjection (m a φ) + (H l).starProjection (m a φ) ∧
      (2 * (l : ℝ) + d + 3) * ‖(H (l + 2)).starProjection (m a φ)‖ ^ 2
        = ‖a‖ ^ 2 * ‖φ‖ ^ 2
          + (2 * (l : ℝ) + d - 1) * ‖(H l).starProjection (m a φ)‖ ^ 2 := by
  have hunit : ∀ {e : E}, ‖e‖ = 1 →
      m e φ = (H (l + 2)).starProjection (m e φ) + (H l).starProjection (m e φ) ∧
      (2 * (l : ℝ) + d + 3) * ‖(H (l + 2)).starProjection (m e φ)‖ ^ 2
        = ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖(H l).starProjection (m e φ)‖ ^ 2 :=
    fun {e} he => by
      obtain ⟨p, hp, q, hq, hpq, hn⟩ := (hm e he).succ l φ hφ
      have ho := (hm e he).orthogonal
      have h1 : (H (l + 2)).starProjection (m e φ) = p := by
        rw [hpq]; exact starProjection_add_of_orthogonal (ho (l + 2) l (by omega)) hp hq
      have h2 : (H l).starProjection (m e φ) = q := by
        rw [hpq, add_comm]
        exact starProjection_add_of_orthogonal (ho l (l + 2) (by omega)) hq hp
      rw [h1, h2]
      exact ⟨hpq, hn⟩
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : m (0 : E) φ = 0 := by simpa using hsmul 0 0 φ
    simp [h0]
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have h1 : m a φ = ‖a‖ • m (‖a‖⁻¹ • a) φ := by
      rw [← hsmul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    obtain ⟨e1, e2⟩ := hunit (e := ‖a‖⁻¹ • a) (by simp [norm_smul, hn])
    rw [h1, map_smul, map_smul, ← smul_add, ← e1, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs]
    exact ⟨rfl, by linear_combination ‖a‖ ^ 2 * e2⟩

/-- The ladder identity, polarized in the function and in the vector. -/
theorem ladder_split_polar (hadd : ∀ a b φ, m (a + b) φ = m a φ + m b φ)
    (hsmul : ∀ (t : ℝ) a φ, m (t • a) φ = t • m a φ)
    (hm : ∀ a, ‖a‖ = 1 → HarmonicLadder d H (m a)) (l : ℕ) (a b : E) {φ ψ : 𝓗}
    (hφ : φ ∈ H (l + 1)) (hψ : ψ ∈ H (l + 1)) :
    (2 * (l : ℝ) + d + 3)
        * (⟪(H (l + 2)).starProjection (m a φ), (H (l + 2)).starProjection (m b ψ)⟫
          + ⟪(H (l + 2)).starProjection (m b φ), (H (l + 2)).starProjection (m a ψ)⟫)
      = 2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + (2 * (l : ℝ) + d - 1)
        * (⟪(H l).starProjection (m a φ), (H l).starProjection (m b ψ)⟫
          + ⟪(H l).starProjection (m b φ), (H l).starProjection (m a ψ)⟫) :=
  polarize_bilinear (fun a φ => (H (l + 2)).starProjection (m a φ))
    (fun a φ => (H l).starProjection (m a φ)) (H (l + 1)) _ _
    (fun a b φ => by simp only [hadd, map_add]) (fun a φ ψ => by simp only [map_add])
    (fun a b φ => by simp only [hadd, map_add]) (fun a φ ψ => by simp only [map_add])
    (fun a φ hφ => (ladder_split hsmul hm l a hφ).2) a b hφ hψ

/-- `⟨m a φ, m b ψ⟩` splits into the degrees `l` and `l + 2`. -/
theorem ladder_split_inner (hsmul : ∀ (t : ℝ) a φ, m (t • a) φ = t • m a φ)
    (hm : ∀ a, ‖a‖ = 1 → HarmonicLadder d H (m a)) (ho : ∀ i j, i ≠ j → ∀ φ ∈ H i, ∀ ψ ∈ H j,
      ⟪φ, ψ⟫ = 0) (l : ℕ) (a b : E) {φ ψ : 𝓗} (hφ : φ ∈ H (l + 1)) (hψ : ψ ∈ H (l + 1)) :
    ⟪m a φ, m b ψ⟫ = ⟪(H (l + 2)).starProjection (m a φ), (H (l + 2)).starProjection (m b ψ)⟫
      + ⟪(H l).starProjection (m a φ), (H l).starProjection (m b ψ)⟫ := by
  have e1 := (ladder_split hsmul hm l a hφ).1
  have e2 := (ladder_split hsmul hm l b hψ).1
  have o1 := ho (l + 2) l (by omega) _ (Submodule.starProjection_apply_mem _ (m a φ)) _
    (Submodule.starProjection_apply_mem _ (m b ψ))
  have o2 := ho l (l + 2) (by omega) _ (Submodule.starProjection_apply_mem _ (m a φ)) _
    (Submodule.starProjection_apply_mem _ (m b ψ))
  calc ⟪m a φ, m b ψ⟫ = ⟪(H (l + 2)).starProjection (m a φ) + (H l).starProjection (m a φ),
        (H (l + 2)).starProjection (m b ψ) + (H l).starProjection (m b ψ)⟫ := by rw [← e1, ← e2]
    _ = _ := by rw [inner_add_left, inner_add_right, inner_add_right, o1, o2]; ring

end Family

end HarmonicMap
