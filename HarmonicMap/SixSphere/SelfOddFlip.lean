module

public import HarmonicMap.SixSphere.SelfREPairing
public import HarmonicMap.SixSphere.SelfG18Orthogonal
public import HarmonicMap.SixSphere.SelfFlipDegree
import HarmonicMap.Sphere.DirStepSums

/-!
# The rotation field under the last reflection

III.3B, `main.tex` lines 12142–12161 and 12228–12244.
Every skew term uses only strong coordinates. The scalar part
commutes with the reflection because its matrix is diagonal.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The full field intertwines reflection for any diagonal scalar part. -/
theorem self_odd_flip (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) (r : Fin 7) :
    T (selfREField e (Matrix.diagonal w) (selfREArray δ) h V r) =
      selfREField e (Matrix.diagonal w) (selfREArray δ) h (fun i => T (V i)) r := by
  rw [self_re_field_diagonal, self_re_field_diagonal, map_sub,
    self_reflection_quadratic e _ hm, map_smul]
  congr 2
  unfold selfRESkew
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  induction i using Fin.lastCases with
  | last => simp only [selfREArray, Fin.lastCases_last, zero_smul, map_zero]
  | cast i =>
    induction r using Fin.lastCases with
    | last =>
      simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul, map_zero]
    | cast r =>
      simp only [map_smul, hm, ite_eq_right (Fin.castSucc_ne_last r).symm,
        ite_eq_right (Fin.castSucc_ne_last i).symm, one_smul]

/-- Raising a reflection-odd family keeps every row reflection-odd. -/
theorem self_odd_raise (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) {V : Fin 7 → 𝓛}
    (ho : ∀ i, T (V i) = -V i) (r : Fin 7) (j : ℕ) :
    let F := selfREField e (Matrix.diagonal w) (selfREArray δ) h V r
    T ((sphericalHarmonic 6 j).starProjection F) =
      -(sphericalHarmonic 6 j).starProjection F := by
  intro F
  rw [(self_flip_degree e hT h₀ hm j).2.1]
  unfold F
  rw [self_odd_flip e hm]
  have hneg : selfREField e (Matrix.diagonal w) (selfREArray δ) h (fun i => T (V i)) r =
      -selfREField e (Matrix.diagonal w) (selfREArray δ) h V r := by
    simp only [self_re_field_diagonal, selfRESkew, ho, map_neg, smul_neg, sum_neg_distrib,
      neg_sub_neg, neg_sub]
  rw [hneg, map_neg]

/-- A common scalar shift has no matrix entry between distinct degrees. -/
theorem self_odd_shift (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (h c : ℝ) {V : Fin 7 → 𝓛} {j k : ℕ}
    (hV : ∀ i, V i ∈ sphericalHarmonic 6 j) (hne : k ≠ j) (r : Fin 7) :
    (sphericalHarmonic 6 k).starProjection
      (selfREField e (Matrix.diagonal (fun i => w i + c)) b h V r) =
    (sphericalHarmonic 6 k).starProjection
      (selfREField e (Matrix.diagonal w) b h V r) := by
  have hz : (sphericalHarmonic 6 k).starProjection (V r) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun φ hφ => (sphere_harmonicLadder (e := e 0) (e.orthonormal.norm_eq_one _)).orthogonal
      k j hne φ hφ (V r) (hV r)
  simp only [self_re_field_diagonal, quadraticOp_apply, add_smul, sum_add_distrib,
    ← smul_sum, sum_sphereMul_sphereMul_basis, map_sub, map_add, map_smul, hz, smul_zero, add_zero]

end HarmonicMap
