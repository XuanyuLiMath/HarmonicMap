module

public import HarmonicMap.SixSphere.SelfOddFlip
public import HarmonicMap.SixSphere.SelfOddProject
public import HarmonicMap.SixSphere.SelfSNGeneral

/-!
# Weighted estimate for a reflection-odd input

III.3B.2, `main.tex` lines 12228–12252. In the symmetric expansion of
the field, mixed entries vanish and the 77 entry is purely scalar.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_tensor_mixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) (V : Fin 7 → E) :
    let D := Matrix.diagonal w
    let b := selfREArray δ
    let Q := fun r p q : Fin 7 => D p q • V r - (h / 2) •
      ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
    (∀ r (i : Fin 6), Q r i.castSucc (Fin.last 6) = 0) ∧
    (∀ r (i : Fin 6), Q r (Fin.last 6) i.castSucc = 0) ∧
    ∀ r, ‖Q r (Fin.last 6) (Fin.last 6)‖ ^ 2 = w (Fin.last 6) ^ 2 * ‖V r‖ ^ 2 := by
  intro D b Q
  have hb (r) : b (Fin.last 6) r = 0 := by
    simp only [b, selfREArray, Fin.lastCases_last]
  have hb' (i : Fin 6) : b i.castSucc (Fin.last 6) = 0 := by
    simp only [b, selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hz (i : Fin 6) (r : Fin 7) :
      (if Fin.last 6 = r then b i.castSucc r • V i.castSucc else 0) = 0 := by
    split
    · subst r
      rw [hb', zero_smul]
    · rfl
  refine ⟨fun r i => ?_, fun r i => ?_, fun r => ?_⟩
  · simp only [Q, D, Matrix.diagonal_apply_ne w (Fin.castSucc_ne_last i), hz, hb,
      zero_smul, ite_self, add_zero, smul_zero, sub_zero]
  · simp only [Q, D, Matrix.diagonal_apply_ne w (Fin.castSucc_ne_last i).symm, hz, hb,
      zero_smul, ite_self, add_zero, smul_zero, sub_zero]
  · simp only [Q, D, Matrix.diagonal_apply_eq, hb, zero_smul, ite_self, add_zero, smul_zero,
      sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem odd_tensor_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ)
    (h : ℝ) (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (ho : ∀ i, T (V i) = -V i) (r : Fin 7) :
    let D := Matrix.diagonal w
    let b := selfREArray δ
    let Q := fun r p q : Fin 7 => D p q • V r - (h / 2) •
      ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
    ‖(sphericalHarmonic 6 5).starProjection (selfREField e D b h V r)‖ ^ 2 ≤
      20 / (13 * 15) * (0.6 * (∑ p, ∑ q, ‖Q r p q‖ ^ 2) +
        0.4 * (w (Fin.last 6) ^ 2 * ‖V r‖ ^ 2)) := by
  intro D b Q
  have hQ (r p q : Fin 7) : Q r p q ∈ sphericalHarmonic 6 3 := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (hV r)) (Submodule.smul_mem _ _
      (Submodule.add_mem _ ?_ ?_))
    · split
      · exact Submodule.smul_mem _ _ (hV _)
      · exact Submodule.zero_mem _
    · split
      · exact Submodule.smul_mem _ _ (hV _)
      · exact Submodule.zero_mem _
  obtain ⟨h₁, h₂, h₇⟩ := odd_tensor_mixed w δ h V
  have he : selfREField e D b h V r =
      ∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q r p q)) :=
    self_sn_field e D b h V r
  have hr := self_odd_raise e hT h₀ hm w δ h ho r 5
  have hx : T ((sphericalHarmonic 6 5).starProjection (selfREField e D b h V r)) =
      -((sphericalHarmonic 6 5).starProjection (selfREField e D b h V r)) := hr
  rw [he] at hx ⊢
  have hp := self_odd_project e h₀ (fun j => (self_flip_degree e hT h₀ hm j).2.2)
    (Q r) (hQ r) (h₁ r) (h₂ r) hx
  have hlast : ‖Q r (Fin.last 6) (Fin.last 6)‖ ^ 2 =
      w (Fin.last 6) ^ 2 * ‖V r‖ ^ 2 := h₇ r
  rw [hlast] at hp
  exact hp

private theorem odd_tensor_sum {a c : Fin 7 → ℝ} {d : ℝ} (b : Fin 7 → ℝ)
    (hb : ∑ i, b i = d)
    (h : ∀ i, a i ≤ 20 / (13 * 15) * (0.6 * b i + 0.4 * c i)) :
    (∑ i, a i) ≤ 20 / (13 * 15) * (0.6 * d + 0.4 * (∑ i, c i)) := by
  rw [← hb, mul_sum _ _ 0.6, mul_sum _ _ 0.4, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun r _ => h r

/-- The squared projection bound with reciprocal weight 3/5 on the
strong pairs and with the seventh diagonal entry at full weight. -/
theorem self_odd_tensor (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (hb : ∀ i r, selfREArray δ i r = -selfREArray δ r i)
    (h : ℝ) (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (ho : ∀ i, T (V i) = -V i) :
    let D := Matrix.diagonal w
    let b := selfREArray δ
    (∑ r, ‖(sphericalHarmonic 6 5).starProjection (selfREField e D b h V r)‖ ^ 2) ≤
      20 / (13 * 15) * (0.6 * (∑ i, ((∑ p, ∑ q, D p q ^ 2) +
        h ^ 2 / 2 * (∑ j, b i j ^ 2)) * ‖V i‖ ^ 2) +
        0.4 * ∑ r, w (Fin.last 6) ^ 2 * ‖V r‖ ^ 2) := by
  intro D b
  let Q := fun r p q : Fin 7 => D p q • V r - (h / 2) •
    ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
  have ht : (∑ r, ∑ p, ∑ q, ‖Q r p q‖ ^ 2) =
      ∑ i, ((∑ p, ∑ q, D p q ^ 2) + h ^ 2 / 2 * (∑ j, b i j ^ 2)) * ‖V i‖ ^ 2 :=
    self_sn_tensor D b hb h V
  exact odd_tensor_sum (fun r => ∑ p, ∑ q, ‖Q r p q‖ ^ 2) ht
    (odd_tensor_row e hT h₀ hm w δ h V hV ho)

end HarmonicMap
