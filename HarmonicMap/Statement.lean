module

public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link

/-!
# Headline statements

Smooth version of `th:main` (`main.tex` lines 95–109; scope in `CLAUDE.md`), case `n = 4`,
`k = 3`, and the two intermediate statements it is proved from:

* `link_of_homogeneous`: the smooth half of `pr:link` (`main.tex` lines 232–271);
* `link_classification_d3`: `pr:low` for `d = k = 3` (`main.tex` lines 404–410).

All proofs are `sorry` at this stage. Definitions live in `HarmonicMap/Defs/`.
-/

open Metric Matrix

@[expose] public section

namespace HarmonicMap

/-- **Smooth half of `pr:link`.** The restriction to `S^d` of a smooth stable degree-0
homogeneous harmonic map `U : ℝ^{d+1} \ {0} → S^k` satisfies `eq:link`: it is a smooth harmonic
link with `H(W) ≥ 0` for every smooth `W` along `U|_{S^d}` perpendicular to it. -/
theorem link_of_homogeneous (d k : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hU : IsStableTangentMap (d + 1) k U) :
    IsStableLink d k U := by
  sorry

/-- **`pr:low`, `d = k = 3`.** A nonconstant smooth link `u : S³ → S³` satisfying `eq:link` is
the restriction of an orthogonal map. -/
theorem link_classification_d3 (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ = toEuclideanLin A ξ := by
  sorry

/-- **Smooth `th:main`, `n = 4`, `k = 3`.** A nonconstant smooth stable harmonic map
`U : ℝ⁴ \ {0} → S³`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. -/
theorem main_n4 (U : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hU : IsStableTangentMap 4 3 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 3 3 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d3 U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)

end HarmonicMap
