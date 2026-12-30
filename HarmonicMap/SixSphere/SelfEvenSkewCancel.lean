module

public import HarmonicMap.SixSphere.SelfEvenConstant
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.LadderPolar
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the scalar and skew pairings

III.3C.3–4, `main.tex` lines 12547–12569 and 12743–12764.
The scalar multiplier commutes
with each coordinate, so the full pairing vanishes by skew symmetry.
With zero diagonal entries the scalar product has no constant part,
leaving opposite pairings in degrees two and four.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_skew_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Fin 7 → E →L[ℝ] E) (hsym : ∀ i x y, ⟪M i x, y⟫ = ⟪x, M i y⟫)
    (hcomm : ∀ i j x, M i (M j x) = M j (M i x)) (c : Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i) (V : Fin 7 → E) :
    let Q := quadraticOp M c
    let L := fun r => ∑ i, b i r • M r (M i (V i))
    (∑ r, ⟪Q (V r), L r⟫) = 0 := by
  intro Q L
  have hc (r : Fin 7) (x : E) : M r (Q x) = Q (M r x) := by
    unfold Q
    rw [quadraticOp_apply, quadraticOp_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hcomm r i (M i x), hcomm r i x]
  have hq (x y : E) : ⟪Q x, y⟫ = ⟪x, Q y⟫ := by
    unfold Q
    rw [quadraticOp_apply, quadraticOp_apply, sum_inner, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hsym, hsym]
  have he (r i) : ⟪Q (V r), M r (M i (V i))⟫ = ⟪Q (V i), M i (M r (V r))⟫ := by
    rw [← hsym, hc, hq, real_inner_comm, ← hc, hsym]
  have hs : (∑ r, ⟪Q (V r), L r⟫) = -(∑ r, ⟪Q (V r), L r⟫) := by
    simp only [L, inner_sum, real_inner_smul_right]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun r _ => by rw [hb i r, he r i, neg_mul]
  linarith only [hs]

private theorem even_skew_inner (j : ℕ) (U ψ : 𝓛) :
    let P := (sphericalHarmonic 6 j).starProjection
    ⟪P U, P ψ⟫ = ⟪ψ, P U⟫ := by
  intro P
  have hp : P U ∈ sphericalHarmonic 6 j := Submodule.starProjection_apply_mem _ _
  rw [real_inner_comm (P U) ψ]
  exact inner_starProjection_of_mem hp ψ

private theorem even_skew_three (f : ℕ → ℝ) {s : ℝ} (hs : HasSum f s)
    (hz : ∀ j ∉ ({0, 2, 4} : Finset ℕ), f j = 0) :
    s = (f 0 + f 2) + f 4 := by
  have h := hs.unique (hasSum_sum_of_ne_finset_zero hz)
  rw [sum_insert (by decide : (0 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    sum_pair (by decide : (2 : ℕ) ≠ 4)] at h
  exact h.trans (add_assoc _ _ _).symm

private theorem even_skew_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : Fin 7 → ℝ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (ψ : 𝓛) :
    let U := quadraticOp (fun i => sphereMul 6 (e i)) c φ
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    ⟪U, ψ⟫ = (⟪ψ, P 0 U⟫ + ⟪ψ, P 2 U⟫) + ⟪P 4 U, P 4 ψ⟫ := by
  intro U P
  have hz : ∀ j ∉ ({0, 2, 4} : Finset ℕ), ⟪P j U, P j ψ⟫ = (0 : ℝ) := by
    intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    have h : P j U = 0 := starProjection_quadraticOp_eq_zero
      (fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)) c hφ hj.2.1 hj.2.2 (by omega)
    rw [h, inner_zero_left]
  exact (even_skew_three (fun j => ⟪P j U, P j ψ⟫)
    (hasSum_inner_starProjection (d := 6) U ψ) hz).trans
    (congrArg (· + ⟪P 4 U, P 4 ψ⟫)
      (congrArg₂ (· + ·) (even_skew_inner 0 U ψ) (even_skew_inner 2 U ψ)))

/-- Cancellation with both lower degrees retained for the full quadratic. -/
theorem self_even_skew_full (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i) (V : Fin 7 → 𝓛)
    (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e b V
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    (∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫) =
      -(∑ r, (⟪L r, P 0 (Q (V r))⟫ + ⟪L r, P 2 (Q (V r))⟫)) := by
  intro Q L P
  have hz : (∑ r, ⟪Q (V r), L r⟫) = 0 :=
    even_skew_zero (fun i => sphereMul 6 (e i)) (fun i => sphereMul_symm 6 (e i))
      (fun i j => sphereMul_comm (e i) (e j)) c b hb V
  have hp (r) : ⟪Q (V r), L r⟫ =
      (⟪L r, P 0 (Q (V r))⟫ + ⟪L r, P 2 (Q (V r))⟫) + ⟪P 4 (Q (V r)), P 4 (L r)⟫ :=
    even_skew_pair e c (hV r) (L r)
  simp only [hp, sum_add_distrib] at hz ⊢
  linarith only [hz]

/-- The fourth-degree scalar-skew pairing is minus the quadratic pairing. -/
theorem self_even_skew_cancel (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i) (V : Fin 7 → 𝓛)
    (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) (hm : ∀ r i, selfEvenEntry e (V r) i i = 0) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e b V
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    (∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫) = -(∑ r, ⟪L r, P 2 (Q (V r))⟫) := by
  intro Q L P
  have h₀ (r) : P 0 (Q (V r)) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    simpa only [hm, mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)] using
      self_even_constant e c (hV r)
  have he := self_even_skew_full e c b hb V hV
  change (∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫) =
    -(∑ r, (⟪L r, P 0 (Q (V r))⟫ + ⟪L r, P 2 (Q (V r))⟫)) at he
  simpa only [h₀, inner_zero_right, zero_add] using he

end HarmonicMap
