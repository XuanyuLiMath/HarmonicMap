module

public import HarmonicMap.SixSphere.SelfG18Split
public import HarmonicMap.Analysis.QuadraticLadder

/-!
# Orthogonal raising of the mixed quadratic slices

III.1.26, `main.tex` lines 10191–10209. A diagonal multiplier and
its harmonic projections preserve the signs of a coordinate pair.
Distinct pairs therefore have orthogonal images in every degree.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem reflect_operator (m : Fin 7 → E →L[ℝ] E) (a : Fin 7)
    {T : E →ₗᵢ[ℝ] E} (hm : ∀ i φ, T (m i φ) =
      (if a = i then (-1 : ℝ) else 1) • m i (T φ))
    (w : Fin 7 → ℝ) (φ : E) :
    T (quadraticOp m w φ) = quadraticOp m w (T φ) := by
  rw [quadraticOp_apply, quadraticOp_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, hm, hm, map_smul]
  split_ifs <;> simp

private theorem project_commute (T : E →ₗᵢ[ℝ] E) (A Q : E →L[ℝ] E)
    (ha : ∀ φ, T (A φ) = A (T φ)) (hq : ∀ φ, T (Q φ) = Q (T φ))
    (φ : E) : T (A (Q φ)) = A (Q (T φ)) :=
  (ha _).trans (congrArg A (hq φ))

private theorem orthogonal_sum (p : Fin 6 → E) (h : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) :
    ‖∑ i, p i‖ ^ 2 = ∑ i, ‖p i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i, real_inner_self_eq_norm_sq]
  · exact fun j _ hj => h i j (Ne.symm hj)
  · simp

private theorem reflected_sum (P : Fin 6 → E) (A : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (hr : ∀ j, ∃ T : E →ₗᵢ[ℝ] E, (∀ φ, T (A 0 φ) = A 0 φ) ∧
      (∀ l φ, T (A l (Q φ)) = A l (Q (T φ))) ∧
      ∀ i, T (P i) = if i = j then -P i else P i) :
    ‖∑ i, P i‖ ^ 2 = ∑ i, ‖P i‖ ^ 2 ∧ (∀ i, A 0 (Q (P i)) = 0) ∧
      ∀ l, ‖A l (Q (∑ i, P i))‖ ^ 2 = ∑ i, ‖A l (Q (P i))‖ ^ 2 := by
  refine ⟨orthogonal_sum _ ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨T, -, -, h⟩ := hr i
    have he := T.inner_map_map (P i) (P j)
    rw [h, h, ite_eq_left rfl, ite_eq_right (Ne.symm hij), inner_neg_left] at he
    linarith only [he]
  · intro i
    obtain ⟨T, h₀, hT, h⟩ := hr i
    let v := A 0 (Q (P i))
    have he : T v = v := h₀ _
    have hn : T v = -v := by
      unfold v
      rw [hT, h, ite_eq_left rfl, map_neg, map_neg]
    have hz : (2 : ℝ) • v = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact he.symm.trans hn
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro l
    rw [map_sum, map_sum]
    refine orthogonal_sum _ ?_
    intro i j hij
    obtain ⟨T, -, hT, h⟩ := hr i
    have he := T.inner_map_map (A l (Q (P i)))
      (A l (Q (P j)))
    rw [hT, hT, h, h, ite_eq_left rfl, ite_eq_right (Ne.symm hij), map_neg,
      map_neg, inner_neg_left] at he
    linarith only [he]

end

/-- Diagonal quadratic multipliers commute with any frame reflection. -/
theorem self_reflection_quadratic (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (a : Fin 7)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if a = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (φ : 𝓛) :
    T (quadraticOp (fun i => sphereMul 6 (e i)) w φ) =
      quadraticOp (fun i => sphereMul 6 (e i)) w (T φ) := by
  exact reflect_operator (fun i => sphereMul 6 (e i)) a hm w φ

variable {P : Fin 6 → 𝓛} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    (hp : ∀ i, P i ∈ sphericalHarmonic 6 2)
    (hc : ∀ i c d, ¬ ((c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc)) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (P i)) = 0)

include hp hc in
private theorem reflected_sign (j : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (h₂ : ∀ φ ∈ sphericalHarmonic 6 2, T φ ∈ sphericalHarmonic 6 2)
    (hs : ∀ l a φ, T (dirStep 6 l (e a) φ) =
      (if j.castSucc = a then (-1 : ℝ) else 1) • dirStep 6 l (e a) (T φ)) :
    ∀ i, T (P i) = if i = j then -P i else P i := by
  intro i
  refine self_quadratic_ext e (h₂ _ (hp i)) (by
    split
    · exact Submodule.neg_mem _ (hp i)
    · exact hp i) ?_
  intro c d
  have h := self_reflection_slice e j.castSucc h₀ hs (P i) c d
  dsimp only at h
  rw [h]
  have hj := Fin.castSucc_ne_last j
  by_cases hd : (c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc)
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Ne.symm hj] <;> by_cases hij : i = j <;> simp [hij]
  · split_ifs <;> simp [hc i c d hd]

private theorem axis_operator (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (j : Fin 6) :
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧
      (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      ∀ i φ, T (sphereMul 6 (e i) φ) =
        (if j.castSucc = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ) := by
  obtain ⟨R, hr, he⟩ := self_axis_flip e j.castSucc
  obtain ⟨T, hT, ha, hm⟩ := self_axis_pullback hr e
    (fun a => if j.castSucc = a then (-1 : ℝ) else 1) he
  exact ⟨T, hT, self_reflection_constants ha, hm⟩

private theorem reflected_project (w : Fin 7 → ℝ) (j : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if j.castSucc = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let Q := quadraticOp (fun a => sphereMul 6 (e a)) w
    ∀ l φ, T ((sphericalHarmonic 6 l).starProjection (Q φ)) =
      (sphericalHarmonic 6 l).starProjection (Q (T φ)) := by
  intro Q l φ
  exact project_commute T _ Q ((self_flip_degree e hT h₀ hm) l).2.1
    (self_reflection_quadratic e j.castSucc hm w) φ

include hp hc in
/-- The mixed inputs add in squared norm, as do all their projected
diagonal products. Each degree-zero projection vanishes individually. -/
theorem self_g_eighteen_orthogonal (w : Fin 7 → ℝ) :
    let Q := quadraticOp (fun a => sphereMul 6 (e a)) w
    ‖∑ i, P i‖ ^ 2 = ∑ i, ‖P i‖ ^ 2 ∧
      (∀ i, (sphericalHarmonic 6 0).starProjection (Q (P i)) = 0) ∧
      ∀ l, ‖(sphericalHarmonic 6 l).starProjection (Q (∑ i, P i))‖ ^ 2 =
        ∑ i, ‖(sphericalHarmonic 6 l).starProjection (Q (P i))‖ ^ 2 := by
  intro Q
  refine reflected_sum P (fun l => (sphericalHarmonic 6 l).starProjection) Q
    (fun j => ?_)
  obtain ⟨T, hT, h₀, hm⟩ := axis_operator e j
  have ht := self_flip_degree e hT h₀ hm
  exact ⟨T, fun φ => h₀ _ (Submodule.starProjection_apply_mem _ φ),
    reflected_project w j hT h₀ hm, reflected_sign hp hc j h₀ (ht 2).1 (fun l => (ht l).2.2)⟩

end HarmonicMap
