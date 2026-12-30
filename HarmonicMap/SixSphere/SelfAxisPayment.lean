module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.SixSphere.CouplingScalar

/-!
# Paying for the degree-one term of the axis product

III.1.12, `main.tex` lines 7337–7360. Between (AX1) and (AX2), complete the
square using the lowering step from degree two, before summing over the target.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (𝔼 6))

private theorem axis_step_payment {b : 𝔼 6} (hb : ‖b‖ = 1) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 0) (ψ : 𝓛) :
    20 * ‖dirStep 6 1 b φ + ψ‖ ^ 2 ≤
      (20 / 7 + 3200 / (7 * 680)) * ‖φ‖ ^ 2 + 105 * ‖ψ‖ ^ 2 := by
  obtain ⟨he, hn⟩ := sphereMul_zero_dirStep b b hφ hφ
  rw [he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hb, one_pow, one_mul] at hn
  push_cast at hn
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (dirStep 6 1 b φ) ψ) 2
  linarith only [hn, ht, sq_nonneg (4 * ‖dirStep 6 1 b φ‖ - 17 * ‖ψ‖)]

private theorem axis_product_steps (b : 𝔼 6) {f : 𝔼 6 → ℝ}
    (hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => f ξ) 2 (sphereMeasure (𝔼 6))) :
    harmonicProj 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * f ξ) =
      dirStep 6 1 b (harmonicProj 6 0 (fun ξ => f ξ)) +
      dirStep 6 1 b (harmonicProj 6 2 (fun ξ => f ξ)) := by
  rw [harmonicProj_of_ae_eq (sphereMul_toLp (d := 6) b hm).symm,
    harmonicProj_of_ae_eq (j := 0) hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (j := 2) hm.coeFn_toLp.symm]
  exact dirStep_eq_neighbours 0 b (hm.toLp _)

/-- The degree-one term of (AX1) is bounded by the mean contribution and
the degree-two lowering term subtracted in (AX2). -/
theorem self_axis_payment {k : ℕ} {u : 𝔼 6 → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {b : 𝔼 6} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 6 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    20 * degreeMass g 1 ≤ (20 / 7 + 3200 / (7 * 680)) * ‖sphereAverage u‖ ^ 2 +
      105 * ∑ α, ‖dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α))‖ ^ 2 := by
  intro g
  rw [← (degreeMass_sums hu).2.2.1, degreeMass, degreeMass, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  have hm := memLp_sphere_of_continuousOn_homExt 6 (fun ξ => evenPart u ξ α)
    (contDiffOn_homExt_evenPart_coord hu α).continuousOn
  simp only [g, PiLp.smul_apply, smul_eq_mul, harmonicComponentSq_eq_normSq,
    axis_product_steps b (f := fun ξ => evenPart u ξ α) hm]
  have hc := contDiffOn_homExt_coord hu α
  simp only [evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    harmonicProj_evenPart hc, ite_eq_left (by decide : Even 0), ite_eq_left (by decide : Even 2)]
  exact axis_step_payment hb (harmonicProj_mem 6 0 (fun ξ => u ξ α)) _

end HarmonicMap
