module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.SixSphere.CouplingScalar
import HarmonicMap.SixSphere.MeanEnergy

/-!
# The degree-three term of the axis product

III.1.12, `main.tex` lines 7337–7354, last line of (AX1). Keep the exact
raising norm from degree two and estimate the lowering norm from degree four
by duality with the raising operator from degree three.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (𝔼 6))

private theorem axis_lower_four {b : 𝔼 6} (hb : ‖b‖ = 1) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 4) :
    ‖dirStep 6 3 b φ‖ ^ 2 ≤ 32 / 143 * ‖φ‖ ^ 2 := by
  have hq := dirStep_mem 3 b φ
  have hup := (sphere_harmonicLadder hb).up_six_2 hq (dirStep_mem 4 b _)
    (dirStep_mem 2 b _) (sphereMul_eq_dirStep_add (l := 2) b hq).1
  refine HarmonicLadder.sq_le_of_adjoint (by norm_num) ?_ hup
  rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
    real_inner_comm, ← inner_dirStep_left _ _ _ hφ, real_inner_comm]
  exact real_inner_le_norm _ _

private theorem axis_cubic_bound {b : 𝔼 6} (hb : ‖b‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 4) :
    (1 - δ) * ((‖φ‖ ^ 2 + 7 * ‖dirStep 6 1 b φ‖ ^ 2) / 11) -
      (1 / δ - 1) * (32 / 143) * ‖ψ‖ ^ 2 ≤ ‖dirStep 6 3 b φ + dirStep 6 3 b ψ‖ ^ 2 := by
  have hu := (sphere_harmonicLadder hb).identity6 (l := 1) hφ (dirStep_mem 3 b _)
    (dirStep_mem 1 b _) (sphereMul_eq_dirStep_add (l := 1) b hφ).1
  norm_num at hu
  have hw := weighted_pair_nonneg (dirStep 6 3 b φ) (dirStep 6 3 b ψ)
    (c := 1) hδ hδ (mul_one δ).symm.le 1
  have hl := mul_le_mul_of_nonneg_left (axis_lower_four hb hψ)
    (sub_nonneg.mpr ((one_le_div hδ).mpr hδ'.le))
  rw [← hu, norm_add_sq_real]
  linarith only [hl, hw]

private theorem axis_cubic_steps (b : 𝔼 6) {f : 𝔼 6 → ℝ}
    (hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => f ξ) 2 (sphereMeasure (𝔼 6))) :
    harmonicProj 6 3 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * f ξ) =
      dirStep 6 3 b (harmonicProj 6 2 (fun ξ => f ξ)) +
      dirStep 6 3 b (harmonicProj 6 4 (fun ξ => f ξ)) := by
  rw [harmonicProj_of_ae_eq (sphereMul_toLp (d := 6) b hm).symm,
    harmonicProj_of_ae_eq (j := 2) hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (j := 4) hm.coeFn_toLp.symm]
  exact dirStep_eq_neighbours 2 b (hm.toLp _)

/-- Last line of (AX1) before dividing by the defect. The squared lowering
norm `L` keeps the degree-two contribution defined even when its mass is zero. -/
theorem self_axis_cubic {k : ℕ} {u : 𝔼 6 → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {b : 𝔼 6} (hb : ‖b‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    let g := fun ξ : 𝔼 6 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    let L := ∑ α, ‖dirStep 6 1 b (harmonicProj 6 2 (fun ξ => u ξ α))‖ ^ 2
    (1 - δ) * ((degreeMass u 2 + 7 * L) / 11) -
      (1 / δ - 1) * (32 / 143) * degreeMass u 4 ≤ degreeMass g 3 := by
  intro g L
  unfold L degreeMass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  have hm := memLp_sphere_of_continuousOn_homExt 6 (fun ξ => evenPart u ξ α)
    (contDiffOn_homExt_evenPart_coord hu α).continuousOn
  simp only [g, PiLp.smul_apply, smul_eq_mul, harmonicComponentSq_eq_normSq,
    axis_cubic_steps b (f := fun ξ => evenPart u ξ α) hm]
  have hc := contDiffOn_homExt_coord hu α
  simp only [evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    harmonicProj_evenPart hc, ite_eq_left (by decide : Even 2), ite_eq_left (by decide : Even 4)]
  exact axis_cubic_bound hb hδ hδ' (harmonicProj_mem 6 2 (fun ξ => u ξ α))
    (harmonicProj_mem 6 4 (fun ξ => u ξ α))

end HarmonicMap
