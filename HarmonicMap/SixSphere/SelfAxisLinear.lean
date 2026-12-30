module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.SixSphere.CouplingScalar

/-!
# The degree-one projection in the axis estimate

III.1.12, `main.tex` lines 7337–7354 and 7675. The middle line of (AX1)
uses the triangle inequality for the two steps into degree one. Keeping
the squared lowering norm as a mass avoids division by the degree-two mass.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (𝔼 6))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

private theorem axis_linear_steps (hu : IsSmoothLink 6 k u) (b : 𝔼 6) (α : Fin (k + 1)) :
    harmonicProj 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * evenPart u ξ α) =
      dirStep 6 1 b (harmonicProj 6 0 (fun ξ => u ξ α)) +
      dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α)) := by
  have hm := memLp_sphere_of_continuousOn_homExt 6 (fun ξ => evenPart u ξ α)
    (contDiffOn_homExt_evenPart_coord hu α).continuousOn
  have hp (j : ℕ) (hj : Even j) :
      harmonicProj 6 j (fun ξ => evenPart u ξ α) = harmonicProj 6 j (fun ξ => u ξ α) := by
    simp only [evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      harmonicProj_evenPart (contDiffOn_homExt_coord hu α), ite_eq_left hj]
  rw [← hp 0 (by decide), ← hp 2 (by decide),
    harmonicProj_of_ae_eq (sphereMul_toLp (d := 6) (g := fun ξ => evenPart u ξ α) b hm).symm,
    harmonicProj_of_ae_eq (j := 0) hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (j := 2) hm.coeFn_toLp.symm]
  exact dirStep_eq_neighbours 0 b (hm.toLp _)

/-- The degree-two lowering bound (equivalently `ω ≤ 6/7`) and the unscaled
upper bound for `I⁻` in (AX1). -/
theorem self_axis_linear (hu : IsSmoothLink 6 k u) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 6 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    let L := ∑ α, ‖dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α))‖ ^ 2
    L ≤ (4 / 21) * degreeMass u 2 ∧
      degreeMass g 1 ≤ (Real.sqrt (‖sphereAverage u‖ ^ 2 / 7) + Real.sqrt L) ^ 2 := by
  intro g L
  constructor
  · rw [degreeMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [harmonicComponentSq_eq_normSq]
    have hφ := harmonicProj_mem 6 2 (fun ξ => u ξ α)
    exact (sphere_harmonicLadder hb).down_six_1 hφ (dirStep_mem 3 b _) (dirStep_mem 1 b _)
      (sphereMul_eq_dirStep_add (l := 1) b hφ).1
  · let A : PiLp 2 (fun _ : Fin (k + 1) => 𝓛) :=
      WithLp.toLp 2 fun α => dirStep 6 1 b (harmonicProj 6 0 (fun ξ => u ξ α))
    let B : PiLp 2 (fun _ : Fin (k + 1) => 𝓛) :=
      WithLp.toLp 2 fun α => dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α))
    have hA : (∑ α, ‖A α‖ ^ 2) = ‖sphereAverage u‖ ^ 2 / 7 := by
      rw [← (degreeMass_sums hu).2.2.1, degreeMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hφ := harmonicProj_mem 6 0 (fun ξ => u ξ α)
      obtain ⟨he, hn⟩ := sphereMul_zero_dirStep b b hφ hφ
      rw [he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hb, one_pow, one_mul] at hn
      rw [harmonicComponentSq_eq_normSq, eq_div_iff (by norm_num : (7 : ℝ) ≠ 0), mul_comm]
      norm_num at hn
      exact hn
    have hg : degreeMass g 1 = ‖A + B‖ ^ 2 := by
      rw [degreeMass, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [g, PiLp.smul_apply, smul_eq_mul, harmonicComponentSq_eq_normSq,
        axis_linear_steps hu b α, PiLp.add_apply]
      rfl
    rw [hg, ← hA]
    have ht := norm_add_le A B
    rw [PiLp.norm_eq_of_L2 A, PiLp.norm_eq_of_L2 B] at ht
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2

end HarmonicMap
