module

public import HarmonicMap.Defs.SelfLAProduct
public import Mathlib.Analysis.Matrix.Normed
import HarmonicMap.SixSphere.SelfWGLinear
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Bilinear angular products

III.6A.5 of `main.tex`, (EC5) and (EV9). The two input spaces are
finite dimensional. The three components of the angular product are
obtained by composing with fixed continuous linear projections.
-/

open MeasureTheory Finset
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem la_product_rows (M N : 𝕄) (a : 𝔽) (r : ℝ) :
    selfLAProduct (M + N) a = selfLAProduct M a + selfLAProduct N a ∧
    selfLAProduct (r • M) a = r • selfLAProduct M a := by
  let row := fun (M : 𝕄) (k : Fin 6) => (WithLp.toLp 2 (M k) : 𝔽)
  constructor
  · funext k
    have h : selfLALinear (row (M + N) k) = selfLALinear (row M k) + selfLALinear (row N k) := by
      change selfLALinear (row M k + row N k) = _
      simpa only [selfLALinear, one_smul] using self_wg_linear_add (row M k) (row N k) 1 1
    change Real.sqrt 6 • dirStep 5 2 a (selfLALinear (row (M + N) k)) =
      Real.sqrt 6 • dirStep 5 2 a (selfLALinear (row M k)) +
        Real.sqrt 6 • dirStep 5 2 a (selfLALinear (row N k))
    rw [h, map_add, smul_add]
  · funext k
    have h : selfLALinear (row (r • M) k) = r • selfLALinear (row M k) := by
      change selfLALinear (r • row M k) = _
      simpa only [selfLALinear, zero_smul, add_zero] using
        self_wg_linear_add (row M k) (row M k) r 0
    change Real.sqrt 6 • dirStep 5 2 a (selfLALinear (row (r • M) k)) =
      r • Real.sqrt 6 • dirStep 5 2 a (selfLALinear (row M k))
    rw [h, map_smul, smul_comm]

private theorem la_product_map :
    ∃ X : 𝕄 →L[ℝ] 𝔽 →L[ℝ] 𝓑, ∀ M a, X M a = selfLAProduct M a := by
  choose T hT using fun (M : 𝕄) (k : Fin 6) =>
    exists_clm_dirStep (d := 5) 2 (selfLALinear (WithLp.toLp 2 (M k)))
  let X : 𝕄 → 𝔽 →L[ℝ] 𝓑 := fun M =>
    ContinuousLinearMap.pi fun k => Real.sqrt 6 • T M k
  have hx (M a) : X M a = selfLAProduct M a :=
    funext fun k => congrArg (Real.sqrt 6 • ·) (hT M k a)
  have ha (M N : 𝕄) : X (M + N) = X M + X N := by
    refine ContinuousLinearMap.ext fun a => ?_
    change X (M + N) a = X M a + X N a
    rw [hx, hx, hx, (la_product_rows M N a 0).1]
  have hs (r : ℝ) (M : 𝕄) : X (r • M) = r • X M := by
    refine ContinuousLinearMap.ext fun a => ?_
    change X (r • M) a = r • X M a
    rw [hx, hx, (la_product_rows M M a r).2]
  exact ⟨LinearMap.toContinuousLinearMap
    { toFun := X, map_add' := ha, map_smul' := hs }, hx⟩

private theorem la_coordinate_map (i : ℕ) (r : ℝ) :
    ∃ C : 𝓑 →L[ℝ] 𝓛, ∀ x, C x = r⁻¹ • ∑ k, degreeStep 5 i k (x k) := by
  let T : Fin 6 → 𝓑 →L[ℝ] 𝓛 := fun k =>
    (degreeStep 5 i k).comp (ContinuousLinearMap.proj k)
  refine ⟨r⁻¹ • ∑ k, T k, fun x => ?_⟩
  change r⁻¹ • (∑ k, T k) x = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  rfl

private theorem la_embed_map (r : ℝ) :
    ∃ E : 𝓛 →L[ℝ] 𝓑, ∀ x, E x = selfModeEmbed 2 r x :=
  ⟨ContinuousLinearMap.pi fun k => r⁻¹ • degreeStep 5 2 k, fun _ => rfl⟩

private theorem la_components {D E U V : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : D → E → U} {p q : U → V} {r s : V → U}
    (hx : ∃ X : D →L[ℝ] E →L[ℝ] U, ∀ M a, X M a = x M a)
    (hp : ∃ P : U →L[ℝ] V, ∀ z, P z = p z) (hq : ∃ Q : U →L[ℝ] V, ∀ z, Q z = q z)
    (hr : ∃ R : V →L[ℝ] U, ∀ z, R z = r z) (hs : ∃ S : V →L[ℝ] U, ∀ z, S z = s z) :
    ∃ (A : D →L[ℝ] E →L[ℝ] V) (B : D →L[ℝ] E →L[ℝ] U)
      (L : D →L[ℝ] E →L[ℝ] V) (X : D →L[ℝ] E →L[ℝ] U),
      (∀ M a, A M a = p (x M a)) ∧
      (∀ M a, B M a = x M a - (r (p (x M a)) + s (q (x M a)))) ∧
      (∀ M a, L M a = q (x M a)) ∧ (∀ M a, X M a = x M a) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  obtain ⟨R, hR⟩ := hr
  obtain ⟨S, hS⟩ := hs
  let A := (ContinuousLinearMap.compL ℝ E U V P).comp X
  let L := (ContinuousLinearMap.compL ℝ E U V Q).comp X
  let R' := ContinuousLinearMap.compL ℝ E V U R
  let S' := ContinuousLinearMap.compL ℝ E V U S
  refine ⟨A, X - (R'.comp A + S'.comp L), L, X, ?_, ?_, ?_, hX⟩
  · intro M a
    change P (X M a) = _
    rw [hP, hX]
  · intro M a
    change X M a - (R (P (X M a)) + S (Q (X M a))) = _
    rw [hR, hS, hP, hQ, hX]
  · intro M a
    change Q (X M a) = _
    rw [hQ, hX]

/-- The raising, tangential, lowering and total fields are continuous bilinear functions. -/
theorem self_la_product_linear :
    ∃ (A : 𝕄 →L[ℝ] 𝔽 →L[ℝ] 𝓛) (B : 𝕄 →L[ℝ] 𝔽 →L[ℝ] 𝓑)
      (L : 𝕄 →L[ℝ] 𝔽 →L[ℝ] 𝓛) (X : 𝕄 →L[ℝ] 𝔽 →L[ℝ] 𝓑),
      (∀ M a, A M a = selfLARaise M a) ∧ (∀ M a, B M a = selfLATangent M a) ∧
      (∀ M a, L M a = selfLALower M a) ∧ (∀ M a, X M a = selfLAProduct M a) :=
  la_components (D := 𝕄) (E := 𝔽) (U := 𝓑) (V := 𝓛) (x := selfLAProduct)
    (p := fun y => (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (y k))
    (q := fun y => (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (y k))
    (r := selfModeEmbed 2 (selfModeU 2)) (s := selfModeEmbed 2 (selfModeV 2))
    la_product_map (la_coordinate_map 3 (selfModeU 2)) (la_coordinate_map 1 (selfModeV 2))
    (la_embed_map (selfModeU 2)) (la_embed_map (selfModeV 2))

end HarmonicMap
