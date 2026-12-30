module

public import HarmonicMap.Defs.HarmonicLadder
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-!
# Splitting the skew pairing in (G18)

III.1.26, `main.tex` lines 10158–10173. The nonzero skew coefficients
involve only multipliers commuting with the last-axis reflection.
Preservation of the inner product then separates the two parts.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem eighteen_skew_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗᵢ[ℝ] V) (A B : V →L[ℝ] V) (hA : ∀ x, T (A x) = A (T x))
    (hB : ∀ x, T (B x) = B (T x)) (x y : V) :
    ⟪B (A x), y⟫ =
      ⟪B (A ((2 : ℝ)⁻¹ • (x + T x))), (2 : ℝ)⁻¹ • (y + T y)⟫ +
      ⟪B (A ((2 : ℝ)⁻¹ • (x - T x))), (2 : ℝ)⁻¹ • (y - T y)⟫ := by
  have h : ⟪B (A (T x)), T y⟫ = ⟪B (A x), y⟫ := by
    rw [← hA, ← hB, T.inner_map_map]
  simp only [map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, h]
  ring

private theorem eighteen_skew_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Fin 7 → V →L[ℝ] V) (T : V →ₗᵢ[ℝ] V)
    (hm : ∀ i φ, T (A i φ) = (if Fin.last 6 = i then (-1 : ℝ) else 1) • A i (T φ))
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (h₇ : ∀ i, b i (Fin.last 6) = 0) (p q : Fin 7 → V) :
    let N := fun a d : Fin 7 → V => Real.sqrt 63 * ∑ i, ∑ h,
      b i h * ⟪A h (A i (a i)), d h⟫
    let E := fun φ : V => (2 : ℝ)⁻¹ • (φ + T φ)
    let O := fun φ : V => (2 : ℝ)⁻¹ • (φ - T φ)
    N p q = N (fun i => E (p i)) (fun i => E (q i)) +
      N (fun i => O (p i)) (fun i => O (q i)) := by
  intro N E O
  have hcomm (i) (hi : Fin.last 6 ≠ i) (φ : V) : T (A i φ) = A i (T φ) := by
    rw [hm, ite_eq_right hi, one_smul]
  unfold N
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg (Real.sqrt 63 * ·) (sum_congr rfl fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_add]
  by_cases hi : Fin.last 6 = i
  · subst i
    rw [hb, h₇, neg_zero, zero_mul, zero_mul]
  by_cases hh : Fin.last 6 = h
  · subst h
    rw [h₇, zero_mul, zero_mul]
  exact congrArg (b i h * ·) (eighteen_skew_pair T (A i) (A h)
    (hcomm i hi) (hcomm h hh) (p i) (q h))

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The rotation pairing splits into the two pairings of the same parity. -/
theorem self_g_eighteen_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝓛 →ₗᵢ[ℝ] 𝓛)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (h₇ : ∀ i, b i (Fin.last 6) = 0) (p q : Fin 7 → 𝓛) :
    let N := fun a d : Fin 7 → 𝓛 => Real.sqrt 63 * ∑ i, ∑ h,
      b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (a i)), d h⟫
    let E := fun φ : 𝓛 => (2 : ℝ)⁻¹ • (φ + T φ)
    let O := fun φ : 𝓛 => (2 : ℝ)⁻¹ • (φ - T φ)
    N p q = N (fun i => E (p i)) (fun i => E (q i)) +
      N (fun i => O (p i)) (fun i => O (q i)) :=
  eighteen_skew_sum (fun i => sphereMul 6 (e i)) T hm hb h₇ p q

end HarmonicMap
