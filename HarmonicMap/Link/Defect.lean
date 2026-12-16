module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Sphere.Measure
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Positivity of the defect of a nonconstant link

`main.tex` line 346: for a nonconstant link, `c = 1 - ‖ū‖² > 0`.

The proof is the (strict) variance identity for the normalized measure.  With `ū = sphereAverage u`
and `‖u ξ‖ = 1` on the sphere,
`∫ ‖u ξ − ū‖² = ∫ ‖u‖² − 2⟪ū, ∫ u⟫ + ‖ū‖² = 1 − ‖ū‖²`, which is `≥ 0`; equality would force
`u = ū` a.e. (`vanish_of_integral_normSq_zero`), hence everywhere on the sphere by continuity,
contradicting nonconstancy.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- A nonconstant smooth link has positive defect `1 - ‖ū‖²`. -/
theorem defect_pos (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, u ξ ≠ u η) :
    0 < 1 - ‖sphereAverage u‖ ^ 2 := by
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) with hμ
  have hPM : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  -- `u` restricted to the sphere is continuous: `homExt u` is continuous off `0` and agrees with
  -- `u` on the sphere (where `‖ξ‖ = 1`).
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ↑ξ) := by
    have hcomp : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => homExt u ↑ξ) :=
      hu.contDiffOn.continuousOn.comp_continuous continuous_subtype_val fun ξ =>
        ne_zero_of_mem_unit_sphere ξ
    refine hcomp.congr fun ξ => ?_
    change u (‖(↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • ↑ξ) = u ↑ξ
    rw [mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  -- Integrability of `u`, of `‖u‖²` and of `2⟪ū, u⟫` on the sphere.
  have hf : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ↑ξ) μ :=
    integrable_sphere_of_continuous d _ hu_cont
  have hbar : (∫ ξ, u ↑ξ ∂μ) = sphereAverage u := rfl
  have hp_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖u ↑ξ‖ ^ 2) :=
    hu_cont.norm.pow 2
  have hp : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖u ↑ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous d _ hp_cont
  have hq : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪sphereAverage u, u ↑ξ⟫) μ :=
    (hf.const_inner (sphereAverage u)).const_mul 2
  have hA : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖u ↑ξ‖ ^ 2 - 2 * ⟪sphereAverage u, u ↑ξ⟫) μ := hp.sub hq
  -- Values of the three integrals.
  have hI1 : (∫ ξ, ‖u ↑ξ‖ ^ 2 ∂μ) = 1 := sphere_integral_normSq_one d k u hu
  have hI2 : (∫ ξ, 2 * ⟪sphereAverage u, u ↑ξ⟫ ∂μ) = 2 * ‖sphereAverage u‖ ^ 2 := by
    rw [integral_const_mul, integral_inner hf, hbar, real_inner_self_eq_norm_sq]
  have hI3 : (∫ _ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ‖sphereAverage u‖ ^ 2 ∂μ) = ‖sphereAverage u‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  -- The variance identity `∫ ‖u − ū‖² = 1 − ‖ū‖²`.
  have key : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖u ↑ξ - sphereAverage u‖ ^ 2)
      = fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖u ↑ξ‖ ^ 2 - 2 * ⟪sphereAverage u, u ↑ξ⟫ + ‖sphereAverage u‖ ^ 2 := by
    funext ξ
    rw [norm_sub_sq_real, real_inner_comm]
  have hvar : (∫ ξ, ‖u ↑ξ - sphereAverage u‖ ^ 2 ∂μ) = 1 - ‖sphereAverage u‖ ^ 2 := by
    rw [key, integral_add hA (integrable_const (‖sphereAverage u‖ ^ 2)), integral_sub hp hq,
      hI1, hI2, hI3]
    ring
  -- Non-negativity.
  have hge : 0 ≤ 1 - ‖sphereAverage u‖ ^ 2 := by
    rw [← hvar]; exact integral_nonneg fun ξ => sq_nonneg _
  -- Strict positivity: equality would force `u = ū` on the sphere, contradicting `hnc`.
  rcases hge.lt_or_eq with h | h
  · exact h
  · exfalso
    have hzero : (∫ ξ, ‖u ↑ξ - sphereAverage u‖ ^ 2 ∂μ) = 0 := by rw [hvar]; exact h.symm
    have hg_smooth : ContDiffOn ℝ ∞ (homExt (fun ζ => u ζ - sphereAverage u)) {0}ᶜ := by
      have hgext : homExt (fun ζ => u ζ - sphereAverage u)
          = fun x => homExt u x - sphereAverage u := by
        funext x; rfl
      rw [hgext]
      exact hu.contDiffOn.sub contDiffOn_const
    have hvanish := vanish_of_integral_normSq_zero d
      (fun ζ => u ζ - sphereAverage u) hg_smooth hzero
    obtain ⟨ξ, hξ, η, hη, hne⟩ := hnc
    apply hne
    have e1 : u ξ - sphereAverage u = 0 := hvanish ξ hξ
    have e2 : u η - sphereAverage u = 0 := hvanish η hη
    rw [sub_eq_zero] at e1 e2
    rw [e1, e2]

end HarmonicMap
