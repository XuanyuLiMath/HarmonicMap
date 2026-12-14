module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Link.AffineEnergy
public import HarmonicMap.LinearAlgebra.Isometry
public import HarmonicMap.Sphere.Green

/-!
# Rigidity of affine harmonic links

`main.tex` lines 351–354: a smooth harmonic link with positive defect that is affine on the
sphere, `u = ū + v`, has `ū = 0` and `v = A ξ` with `Aᵀ A = 1` (also for rectangular `A`).
-/

open MeasureTheory Metric Matrix
open scoped Laplacian

@[expose] public section

namespace HarmonicMap

/-- An affine harmonic link with positive defect is a linear isometric embedding (`d ≥ 1`; on
`S⁰` every map is affine and the statement fails). -/
theorem orthogonal_of_affine (d k : ℕ) (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2)
    (haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ) :
    ∃ A : Matrix (Fin (k + 1)) (Fin (d + 1)) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, u ξ = toEuclideanLin A ξ := by
  -- `‖b + A ξ‖ = 1` on `S^d`.
  have hunit : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ‖sphereAverage u + firstHarmonic u ξ‖ = 1 := by
    intro ξ hξ
    rw [← haff ξ hξ]
    exact mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  -- `‖A ξ‖² = c` on `S^d`.
  have hnormsq : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ‖firstHarmonic u ξ‖ ^ 2 = 1 - ‖sphereAverage u‖ ^ 2 := fun ξ hξ =>
    normSq_apply_of_affine_unit (firstHarmonic u) (sphereAverage u) hunit ξ hξ
  -- `⟪A x, A y⟫ = c ⟪x, y⟫`.
  have hinner := inner_apply_of_normSq_sphere (firstHarmonic u)
    (1 - ‖sphereAverage u‖ ^ 2) hnormsq
  -- `|∇u|² = c d` on `S^d` (`finrank = d + 1`).
  have hgrad : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt u) ξ = (1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ) := by
    intro ξ hξ
    rw [gradNormSq_homExt_affine u (sphereAverage u) (firstHarmonic u)
        (1 - ‖sphereAverage u‖ ^ 2) haff hinner ξ hξ, finrank_euclideanSpace_fin]
    push_cast
    ring
  -- Harmonic equation on `S^d`: `Δ(homExt u) = -(c d) • u`.
  have hΔ : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        = (-((1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ)))
            • u (ξ : EuclideanSpace ℝ (Fin (d + 1))) := by
    intro ξ
    have hξ : (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ξ.2
    have hnorm : ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have heq := hharm (ξ : EuclideanSpace ℝ (Fin (d + 1))) hξ
    rw [hgrad (ξ : EuclideanSpace ℝ (Fin (d + 1))) hξ,
        show homExt u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            = u (ξ : EuclideanSpace ℝ (Fin (d + 1))) by simp [homExt, hnorm]] at heq
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left heq
  -- Integrate the harmonic equation over `S^d` against `∫ Δ = 0`: `(-c d) • ū = 0`.
  have hintΔ : ∫ ξ, Δ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
    sphere_integral_laplacian_zero d u hu.contDiffOn
  have hint_u : ∫ ξ, Δ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (-((1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ))) • sphereAverage u := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hΔ), integral_smul]
    rfl
  have hzero : (-((1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ))) • sphereAverage u = 0 := by
    rw [← hint_u]; exact hintΔ
  -- `c d ≠ 0`, so `ū = 0` and hence `c = 1`.
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos : 0 < (1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ) := mul_pos hc hdpos
  have hcd_ne : -((1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ)) ≠ 0 := by
    have hne : (1 - ‖sphereAverage u‖ ^ 2) * (d : ℝ) ≠ 0 := ne_of_gt hpos
    simpa using hne
  have hb0 : sphereAverage u = 0 :=
    (eq_zero_or_eq_zero_of_smul_eq_zero hzero).resolve_left hcd_ne
  -- `ū = 0` gives `c = 1`, so `A = firstHarmonic u` is a linear isometric embedding.
  obtain ⟨M, hMtr, hML⟩ := exists_transpose_mul_self_of_isometry (firstHarmonic u)
    (fun x y => by rw [hinner x y, hb0, norm_zero]; ring)
  refine ⟨M, hMtr, ?_⟩
  intro ξ hξ
  rw [haff ξ hξ, hb0, zero_add]
  exact hML ξ

end HarmonicMap
