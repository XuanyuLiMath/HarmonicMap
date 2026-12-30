module

public import HarmonicMap.SixSphere.SelfOddTest
import HarmonicMap.SixSphere.SelfRotationMass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The odd fifth-degree projection in (RE5)

III.3B.2, `main.tex` lines 12230–12252. Apply the quadratic inequality
to each pairing with the lowered test. The coefficient on the six
strong directions is reciprocal to the test weight 5/3.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "z₇" => Fin.last 6

private theorem odd_project_split (a : Fin 7 → Fin 7 → ℝ)
    (h₁ : ∀ i : Fin 6, a i.castSucc z₇ = 0) (h₂ : ∀ i : Fin 6, a z₇ i.castSucc = 0) :
    (∑ p, ∑ q, a p q) =
      (∑ p : Fin 6, ∑ q : Fin 6, a p.castSucc q.castSucc) + a z₇ z₇ := by
  have he (p : Fin 7) := Fin.sum_univ_castSucc (a p)
  rw [Fin.sum_univ_castSucc (fun p => ∑ q, a p q)]
  simp only [he, h₁, h₂, sum_const_zero, add_zero, zero_add]

private theorem odd_project_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q R : Fin 7 → Fin 7 → E)
    (h₁ : ∀ i : Fin 6, Q i.castSucc z₇ = 0) (h₂ : ∀ i : Fin 6, Q z₇ i.castSucc = 0) :
    2 * (∑ p, ∑ q, ⟪Q p q, R p q⟫) ≤
      20 / (13 * 15) * (0.6 * (∑ p, ∑ q, ‖Q p q‖ ^ 2) + 0.4 * ‖Q z₇ z₇‖ ^ 2) +
      (13 * 15) / 20 * (5 / 3 * (∑ p : Fin 6, ∑ q : Fin 6, ‖R p.castSucc q.castSucc‖ ^ 2) +
        ‖R z₇ z₇‖ ^ 2) := by
  have ht (x y : E) : 2 * ⟪x, y⟫ ≤
      20 / (13 * 15) * 0.6 * ‖x‖ ^ 2 + (13 * 15) / 20 * (5 / 3) * ‖y‖ ^ 2 := by
    linarith only [real_inner_le_norm x y, sq_nonneg (4 * ‖x‖ - 65 * ‖y‖)]
  have h := sum_le_sum (s := univ) fun p : Fin 6 => fun _ =>
    sum_le_sum (s := univ) fun q : Fin 6 => fun _ =>
      ht (Q p.castSucc q.castSucc) (R p.castSucc q.castSucc)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [odd_project_split (fun p q => ⟪Q p q, R p q⟫)
      (fun i => by rw [h₁, inner_zero_left]) (fun i => by rw [h₂, inner_zero_left]),
    odd_project_split (fun p q => ‖Q p q‖ ^ 2)
      (fun i => by rw [h₁, norm_zero]; norm_num) (fun i => by rw [h₂, norm_zero]; norm_num)]
  linarith only [h, real_inner_le_norm (Q z₇ z₇) (R z₇ z₇),
    sq_nonneg (4 * ‖Q z₇ z₇‖ - 39 * ‖R z₇ z₇‖)]

private theorem odd_project_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 5) :
    (∑ p, ∑ q, ‖dirStep 6 3 (e q) (dirStep 6 4 (e p) φ)‖ ^ 2) =
      20 / (13 * 15) * ‖φ‖ ^ 2 := by
  have hs (p) : (∑ q, ‖dirStep 6 3 (e q) (dirStep 6 4 (e p) φ)‖ ^ 2) =
      4 / 13 * ‖dirStep 6 4 (e p) φ‖ ^ 2 := by
    have h := (sum_normSq_dirStep e 3 (dirStep_mem 4 (e p) φ)).1
    push_cast at h
    linarith only [h]
  rw [sum_congr rfl fun p _ => hs p, ← mul_sum]
  have h := (sum_normSq_dirStep e 4 hφ).1
  push_cast at h
  linarith only [h]

/-- The weighted projection estimate for one row of (RE5). -/
theorem self_odd_project (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (Q : Fin 7 → Fin 7 → 𝓛) (hQ : ∀ p q, Q p q ∈ sphericalHarmonic 6 3)
    (h₁ : ∀ i : Fin 6, Q i.castSucc z₇ = 0) (h₂ : ∀ i : Fin 6, Q z₇ i.castSucc = 0)
    (ho : T ((sphericalHarmonic 6 5).starProjection
        (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q)))) =
      -((sphericalHarmonic 6 5).starProjection
        (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q))))) :
    ‖(sphericalHarmonic 6 5).starProjection
      (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q)))‖ ^ 2 ≤
      20 / (13 * 15) * (0.6 * (∑ p, ∑ q, ‖Q p q‖ ^ 2) + 0.4 * ‖Q z₇ z₇‖ ^ 2) := by
  let U := ∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q))
  let W := (sphericalHarmonic 6 5).starProjection U
  have hW : W ∈ sphericalHarmonic 6 5 := Submodule.starProjection_apply_mem _ _
  let R := fun p q => dirStep 6 3 (e q) (dirStep 6 4 (e p) W)
  have he : ‖W‖ ^ 2 = ∑ p, ∑ q, ⟪Q p q, R p q⟫ := by
    have h := Submodule.starProjection_inner_eq_zero U W hW
    rw [inner_sub_left, sub_eq_zero] at h
    change ⟪U, W⟫ = ⟪W, W⟫ at h
    rw [← real_inner_self_eq_norm_sq, ← h]
    simp only [U, sum_inner]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      self_rotation_lower_pair (j := 3) (e q) (e p) (hQ p q) hW
  have ht : 5 / 3 * (∑ p : Fin 6, ∑ q : Fin 6, ‖R p.castSucc q.castSucc‖ ^ 2) +
      ‖R z₇ z₇‖ ^ 2 ≤ 20 / (13 * 15) * ‖W‖ ^ 2 :=
    (self_odd_test e h₀ hd hW ho).trans_eq (odd_project_mass e hW)
  have h := odd_project_pair Q R h₁ h₂
  rw [← he] at h
  change ‖W‖ ^ 2 ≤ _
  linarith only [ht, h]

end HarmonicMap
