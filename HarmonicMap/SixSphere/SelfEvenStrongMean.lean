module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.Defs.DirStep
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The skew multiplier on the mean

III.3C.4, `main.tex` lines 12707–12763. Each surviving coordinate
product has distinct strong indices. The degree-zero pairing and
the polarized ladder therefore put it in angular degree two.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem strong_mean_constant (a b : 𝔼) (hab : ⟪a, b⟫ = (0 : ℝ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 0) :
    dirStep 6 0 b (sphereMul 6 a φ) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hz := dirStep_mem (d := 6) 0 b (sphereMul 6 a φ)
  rw [inner_dirStep_left _ _ _ hz]
  have h := (sphereMul_zero_dirStep a b hφ hz).2
  rw [hab, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem strong_mean_product (a b : 𝔼) (hab : ⟪a, b⟫ = (0 : ℝ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 1)
    (ha : dirStep 6 0 a φ = 0) (hb : dirStep 6 0 b φ = 0) :
    sphereMul 6 a φ ∈ sphericalHarmonic 6 2 ∧ dirStep 6 1 b (sphereMul 6 a φ) = 0 := by
  constructor
  · rw [(sphereMul_eq_dirStep_add (l := 0) a hφ).1, ha, add_zero]
    exact dirStep_mem _ _ _
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hψ := dirStep_mem (d := 6) 1 b (sphereMul 6 a φ)
  rw [inner_dirStep_left _ _ _ hψ]
  have hp := ladder_split_polar (d := 6) (H := sphericalHarmonic 6) (m := sphereMul 6)
    sphereMul_add sphereMul_smul (fun x hx => sphere_harmonicLadder hx) 0 a b hφ hψ
  have h₁ := inner_sphereMul_dirStep (l := 0) a b hφ hψ
  have h₂ := inner_sphereMul_dirStep (l := 0) b a hφ hψ
  rw [inner_sphereMul_comm] at h₂
  simp only [dirStep, ContinuousLinearMap.comp_apply] at ha hb h₁ h₂ hp ⊢
  simp only [ha, hb, hab, inner_zero_left, zero_add, add_zero, mul_zero, zero_mul] at hp h₁ h₂
  norm_num at hp
  linarith only [hp, h₁, h₂]

/-- Applying the skew multiplier to a constant field gives only strong quadratics. -/
theorem self_even_strong_mean (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) {V : Fin 7 → 𝓛} (hV : ∀ i, V i ∈ sphericalHarmonic 6 0) :
    let L := selfRESkew e (selfREArray δ) V
    ∀ r, L r ∈ sphericalHarmonic 6 2 ∧ dirStep 6 1 (e (Fin.last 6)) (L r) = 0 := by
  intro L r
  let J := sphericalHarmonic 6 2 ⊓ LinearMap.ker (dirStep 6 1 (e (Fin.last 6))).toLinearMap
  change L r ∈ J
  unfold L selfRESkew
  refine J.sum_mem fun i _ => ?_
  induction i using Fin.lastCases with
  | last => simp only [selfREArray, Fin.lastCases_last, zero_smul, J.zero_mem]
  | cast i =>
    induction r using Fin.lastCases with
    | last => simp only [selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul,
        J.zero_mem]
    | cast r =>
      by_cases hir : i = r
      · subst r
        simp only [selfREArray, Fin.lastCases_castSucc, sub_self, zero_smul, J.zero_mem]
      refine J.smul_mem _ ?_
      have hi := hV i.castSucc
      exact strong_mean_product (e r.castSucc) (e (Fin.last 6))
        (e.orthonormal.2 (Fin.castSucc_ne_last r))
        (sphereMul_mem_of_zero (e.norm_eq_one _) hi).1
        (strong_mean_constant _ _ (e.orthonormal.2 ((Fin.castSucc_injective 6).ne hir)) hi)
        (strong_mean_constant _ _ (e.orthonormal.2 (Fin.castSucc_ne_last i)) hi)

end HarmonicMap
