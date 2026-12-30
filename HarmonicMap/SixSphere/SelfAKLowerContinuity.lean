module

public import HarmonicMap.Defs.SelfAK
import HarmonicMap.SixSphere.SelfAWTwoMatrix

/-!
# Continuity of the matrix of the lowering cubic

III.5A.1–3 of `main.tex`. The normalized lowering projection is continuous.
The quadratic isometry transfers its distances to the matrices in (5A.2).
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A continuous family of degree-three inputs has continuous lowering matrices. -/
theorem self_ak_lower_continuity {P : ℝ → Fin 6 → 𝓛} {Y : ℝ → 𝕄}
    (hp : ContinuousOn P (Icc (-1) 1))
    (hs : ∀ t ∈ Icc (-1) 1, (Y t)ᵀ = Y t)
    (ht : ∀ t ∈ Icc (-1) 1, (Y t).trace = 0)
    (he : ∀ t ∈ Icc (-1) 1, (Real.sqrt 3 / 2)⁻¹ • (∑ k, degreeStep 5 2 k (P t k)) =
      harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta (Y t) η)) :
    ContinuousOn Y (Icc (-1) 1) := by
  let Q := fun t => harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta (Y t) η)
  have hc : ContinuousOn (fun t => ∑ k, degreeStep 5 2 k (P t k)) (Icc (-1) 1) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (degreeStep 5 2 k).continuous.comp_continuousOn (continuousOn_pi.mp hp k)
  have hQ : ContinuousOn Q (Icc (-1) 1) :=
    ((continuousOn_const (c := (Real.sqrt 3 / 2)⁻¹)).smul hc).congr fun t h => (he t h).symm
  refine Metric.continuousOn_iff.mpr fun t ht' ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.mp hQ t ht' ε hε
  refine ⟨δ, hδ, fun s hs' hst => ?_⟩
  have h : dist (Q s) (Q t) = dist (Y s) (Y t) := by
    simpa only [dist_eq_norm, one_smul, neg_one_smul, sub_eq_add_neg, Q, selfAKTheta] using
      (self_aw_two_matrix (Y s) (Y t) (hs s hs') (ht s hs') (hs t ht') (ht t ht') 1 (-1)).2
  exact h.symm.trans_lt (hd s hs' hst)

end HarmonicMap
