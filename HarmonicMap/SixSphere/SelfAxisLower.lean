module

public import HarmonicMap.SixSphere.SelfAxisScalar
public import HarmonicMap.SixSphere.SelfAxisIntegral
public import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.Sphere.QuadraticMoment
import HarmonicMap.Sphere.FirstMoment
import HarmonicMap.Link.ArrayCurrent

/-!
# Directional energy of a harmonic link

III.1.12, (AX). Sum the scalar identity over the target, isolate the
degree-one contribution and keep the degree-two lowering term.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

private theorem axis_constant_mass (hu : IsSmoothLink 6 k u) {a : 𝔼 6} (ha : ‖a‖ = 1) :
    (∑ α, ‖dirStep 6 0 a (harmonicProj 6 1 fun ξ => u ξ α)‖ ^ 2) =
      ‖firstHarmonic u a‖ ^ 2 / 49 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  let w := fun ξ => u ξ α
  let m := fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ) * w ξ
  have hw := contDiffOn_homExt_coord hu α
  have hm : ContDiffOn ℝ ∞ (homExt m) {0}ᶜ :=
    (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn).mul hw
  have hw' := memLp_sphere_of_continuousOn_homExt 6 w hw.continuousOn
  have hmul : harmonicProj 6 0 (fun ξ => m ξ) = dirStep 6 0 a (hw'.toLp _) :=
    harmonicProj_of_ae_eq (sphereMul_toLp a hw').symm
  have h := sphere_integral_inner_mul_inner hu.contDiffOn a (EuclideanSpace.single α 1)
  have hc (v : 𝔼 k) : ⟪v, EuclideanSpace.single α 1⟫ = v α := by
    simp [EuclideanSpace.inner_single_right]
  simp only [hc] at h
  rw [harmonicProj_of_ae_eq hw'.coeFn_toLp.symm, ← self_axis_constant ha,
    ← hmul, ← harmonicComponentSq_eq_normSq, harmonicComponentSq_zero hm]
  dsimp only [m, w]
  rw [h]
  push_cast
  ring

/-- The full rotation series in (AX), indexed by positive degree `j + 1`. -/
theorem self_axis_identity (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {a : 𝔼 6} (ha : ‖a‖ = 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * degreeMass u (j + 1) +
      (2 * j + 5) * (2 * j + 7) *
        ∑ α, ‖dirStep 6 j a (harmonicProj 6 (j + 1) fun ξ => u ξ α)‖ ^ 2)
      ((linkEnergy u + 3 * (∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))) / 5) := by
  have h := hasSum_sum (s := Finset.univ) fun α _ =>
    self_axis_scalar (contDiffOn_homExt_coord hu α) ha
  have hi := self_axis_integral hu hharm ha
  dsimp only at hi
  rw [hi] at h
  simpa only [degreeMass, Finset.sum_add_distrib, Finset.mul_sum] using h

private theorem axis_lower_sum {N L : ℕ → ℝ} {A : ℝ}
    (h : HasSum (fun j : ℕ => ((j : ℝ) + 1) * N (j + 1) +
      (2 * j + 5) * (2 * j + 7) * L j) A)
    (hs : Summable fun j : ℕ => ((j : ℝ) + 2) * N (j + 2))
    (hL : ∀ j, 0 ≤ L j) :
    N 1 + 35 * L 0 + 63 * L 1 + (∑' j : ℕ, ((j : ℝ) + 2) * N (j + 2)) ≤ A := by
  have h' := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one] at h'
  have ht := h'.sub hs.hasSum
  have hr : HasSum (fun j : ℕ => (2 * (j : ℝ) + 7) * (2 * j + 9) * L (j + 1))
      (A - (((0 : ℕ) : ℝ) + 1) * N 1 - 35 * L 0 -
        ∑' j : ℕ, ((j : ℝ) + 2) * N (j + 2)) := by
    rw [sub_sub A, show (((0 : ℕ) : ℝ) + 1) * N 1 + 35 * L 0 =
      (((0 : ℕ) : ℝ) + 1) * N (0 + 1) + (2 * ((0 : ℕ) : ℝ) + 5) *
        (2 * ((0 : ℕ) : ℝ) + 7) * L 0 by norm_num]
    refine ht.congr_fun fun i => ?_
    push_cast
    ring
  have hb := le_hasSum hr 0 (fun j _ => by have := hL (j + 1); positivity)
  norm_num at hb
  linarith only [hb]

/-- The part of (AX) used for (AX2). Higher lowering squares are discarded. -/
theorem self_axis_lower (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {a : 𝔼 6} (ha : ‖a‖ = 1) :
    let L := ∑ α, ‖dirStep 6 1 a (harmonicProj 6 2 fun ξ => u ξ α)‖ ^ 2
    let S := ∑' j : ℕ, ((j : ℝ) + 2) * degreeMass u (j + 2)
    firstHarmonicMass u + 5 / 7 * ‖firstHarmonic u a‖ ^ 2 + 63 * L + S ≤
      (linkEnergy u + 3 * (∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))) / 5 := by
  intro L S
  have hs : Summable fun j : ℕ => ((j : ℝ) + 2) * degreeMass u (j + 2) := by
    have hj : Summable fun j : ℕ => (j : ℝ) * degreeMass u j := by
      simp only [degreeMass, Finset.mul_sum]
      exact summable_sum fun α _ => summable_mul_harmonicComponentSq (contDiffOn_homExt_coord hu α)
    simpa using (summable_nat_add_iff 2).mpr hj
  have h := axis_lower_sum (self_axis_identity hu hharm ha) hs
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [(degreeMass_sums hu).2.2.2.1, axis_constant_mass hu ha] at h
  unfold L S
  linarith only [h]

end HarmonicMap
