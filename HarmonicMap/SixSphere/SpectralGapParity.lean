module

public import HarmonicMap.SixSphere.DegreeParity

/-!
# The spectral gap for a map split into an even and an odd part

`main.tex` line 3303. For a smooth map `p + z` on `S⁶` with `p` even and `z` odd the eigenvalues
give `∫ |∇(p + z)|² - 6 ∫ |p + z|² ≥ 18 (∫ |z|² - ‖Π_1 z‖²) + 8 ∫ |p|² - 14 |∫ p|²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ}

/-- Coordinate split of an integral of a squared norm on `S⁶`. -/
private theorem sum_integral_coord_sq {w : 𝔼 6 → 𝔼 k}
    (hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6)) :
    (∑ α, ∫ ξ, ‖w (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ‖w (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hwint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖w (ξ : 𝔼 6) α‖ ^ 2)
      (sphereMeasure (𝔼 6)) := fun α => integrable_sphere_of_continuous 6 _
      (((EuclideanSpace.proj α).continuous.comp hw).norm.pow 2)
  rw [← integral_finsetSum _ (fun α _ => hwint α)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun ξ => (EuclideanSpace.norm_sq_eq (w (ξ : 𝔼 6))).symm)

/-- The degree-one mass of a smooth field is the sum over the target coordinates. -/
private theorem sum_harmonicComponentSq_one {z : 𝔼 6 → 𝔼 k}
    (hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ) :
    (∑ α, harmonicComponentSq 6 1 (fun ξ => z ξ α)) = firstHarmonicMass z := by
  have hadj := sum_normSq_adjoint_eq_sphere_integral (d := 6) (firstHarmonic z)
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
  simp only [EuclideanSpace.basisFun_apply] at hadj
  norm_num at hadj
  have hcoord : ∀ α, (fun ξ : 𝔼 6 => z ξ α) = fun ξ => ⟪z ξ, EuclideanSpace.single α 1⟫ := by
    intro α; funext ξ; rw [EuclideanSpace.inner_single_right]; simp
  have hfhm : firstHarmonicMass z = ∫ ξ, ‖firstHarmonic z (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    rfl
  have key : (∑ α, harmonicComponentSq 6 1 (fun ξ => z ξ α))
      = (∑ α, ‖(firstHarmonic z).adjoint (EuclideanSpace.single α 1)‖ ^ 2) / 7 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcoord α, (harmonicComponentSq_inner hz (EuclideanSpace.single α 1)).2]
    norm_num
  rw [key, hadj, hfhm]; ring

/-- The spectral gap for a smooth map `p + z` on `S⁶` whose first
summand is even and whose second summand is odd under the antipodal map. -/
theorem spectral_gap_parity {p z : 𝔼 6 → 𝔼 k} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    (hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ) (hpe : ∀ ξ, p (-ξ) = p ξ) (hzo : ∀ ξ, z (-ξ) = -z ξ) :
    18 * ((∫ ξ, ‖z ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - firstHarmonicMass z)
        + 8 * (∫ ξ, ‖p ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 14 * ‖∫ ξ, p ξ ∂(sphereMeasure (𝔼 6))‖ ^ 2
      ≤ (∫ ξ, gradNormSq (homExt fun ζ => p ζ + z ζ) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * ((∫ ξ, ‖p ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ‖z ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  set w : 𝔼 6 → 𝔼 k := fun ζ => p ζ + z ζ with hwdef
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := hp.add hz
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => p (ξ : 𝔼 6) :=
    continuous_sphere_restrict hp.continuousOn
  have hzc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => z (ξ : 𝔼 6) :=
    continuous_sphere_restrict hz.continuousOn
  have hwc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6) :=
    continuous_sphere_restrict hw.continuousOn
  have hgsmooth : ∀ α, ContDiffOn ℝ ∞ (homExt (fun ξ => w ξ α)) {0}ᶜ := fun α => by
    have heq : (fun ξ : 𝔼 6 => w ξ α) = fun ξ => ⟪w ξ, EuclideanSpace.single α 1⟫ := by
      funext ξ; rw [EuclideanSpace.inner_single_right]; simp
    rw [heq]; exact ContDiffOn.inner ℝ hw contDiffOn_const
  -- coordinate parity facts
  have hwα : ∀ α ξ, w ξ α = p ξ α + z ξ α := fun α ξ => rfl
  have hwnα : ∀ α ξ, w (-ξ) α = p ξ α - z ξ α := fun α ξ => by
    simp only [hwdef, PiLp.add_apply, hpe ξ, hzo ξ, PiLp.neg_apply]; ring
  have hodd_pt : ∀ α ξ, (1 / 2 * (w ξ α - w (-ξ) α) : ℝ) = z ξ α := fun α ξ => by
    rw [hwα α ξ, hwnα α ξ]; ring
  have heven_pt : ∀ α ξ, (1 / 2 * (w ξ α + w (-ξ) α) : ℝ) = p ξ α := fun α ξ => by
    rw [hwα α ξ, hwnα α ξ]; ring
  -- per-coordinate scalar bound, with integrands rewritten to `p α`, `z α`
  have hα : ∀ α,
      18 * ((∫ ξ, ‖z (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
            - harmonicComponentSq 6 1 (fun ξ => w ξ α))
          + 8 * (∫ ξ, ‖p (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 14 * harmonicComponentSq 6 0 (fun ξ => w ξ α)
        ≤ (∫ ξ, gradNormSq (homExt (fun ζ => w ζ α)) ξ ∂(sphereMeasure (𝔼 6)))
          - 6 * ∫ ξ, ‖w (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := fun α => by
    have h := spectral_gap_parity_scalar (fun ξ => w ξ α) (hgsmooth α)
    have e1 : (∫ ξ, ‖z (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ‖1 / 2 * (w (ξ : 𝔼 6) α - w (-(ξ : 𝔼 6)) α)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hodd_pt α])
    have e2 : (∫ ξ, ‖p (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ‖1 / 2 * (w (ξ : 𝔼 6) α + w (-(ξ : 𝔼 6)) α)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [heven_pt α])
    rw [e1, e2]; exact h
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin (k + 1)))) => hα α
  -- `∑_α harmonicComponentSq 6 1 (w α) = firstHarmonicMass z`
  have hpz : ∀ α, harmonicComponentSq 6 1 (fun ξ => w ξ α)
      = harmonicComponentSq 6 1 (fun ξ => z ξ α) := fun α => by
    have heq : (fun ξ : 𝔼 6 => z ξ α) = fun ξ => 1 / 2 * (w ξ α - w (-ξ) α) :=
      funext fun ξ => (hodd_pt α ξ).symm
    rw [heq, harmonicComponentSq_oddPart (hgsmooth α) 1]
    norm_num
  have hone : (∑ α, harmonicComponentSq 6 1 (fun ξ => w ξ α)) = firstHarmonicMass z := by
    simp only [hpz]; exact sum_harmonicComponentSq_one hz
  -- `∑_α harmonicComponentSq 6 0 (w α) = ‖∫ p‖²`
  have hwint_eq : (∫ ξ, w ξ ∂(sphereMeasure (𝔼 6))) = ∫ ξ, p ξ ∂(sphereMeasure (𝔼 6)) := by
    have hintz : ∫ ξ, z ξ ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd' (f := z) hzo
    have ipv : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => p (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ hpc
    have izv : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => z (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ hzc
    have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6))
        =ᵐ[sphereMeasure (𝔼 6)] (fun ξ : sphere (0 : 𝔼 6) 1 => p (ξ : 𝔼 6) + z (ξ : 𝔼 6)) :=
      Filter.Eventually.of_forall fun ξ => by rw [hwdef]
    rw [integral_congr_ae hae, integral_add ipv izv, hintz, add_zero]
  have hwα_int : ∀ α, (∫ ξ, w ξ α ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, p ξ ∂(sphereMeasure (𝔼 6))) α := fun α => by
    have iwv : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ hwc
    have h := (EuclideanSpace.proj α).integral_comp_comm iwv
    rw [hwint_eq] at h
    simpa using h
  have hzero : (∑ α, harmonicComponentSq 6 0 (fun ξ => w ξ α))
      = ‖∫ ξ, p ξ ∂(sphereMeasure (𝔼 6))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [harmonicComponentSq_zero (hgsmooth α), hwα_int α, Real.norm_eq_abs, sq_abs]
  -- energy coordinate sum
  have henergy : (∑ α, ∫ ξ, gradNormSq (homExt (fun ζ => w ζ α)) ξ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, gradNormSq (homExt w) ξ ∂(sphereMeasure (𝔼 6)) := by
    have hwcoord : ∀ α, (fun ξ : 𝔼 6 => w ξ α) = fun ξ => ⟪w ξ, EuclideanSpace.single α 1⟫ := by
      intro α; funext ξ; rw [EuclideanSpace.inner_single_right]; simp
    have henergyInt : ∀ α, Integrable
        (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt (fun ζ => w ζ α)) (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := fun α =>
      integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq (hgsmooth α))
    rw [← integral_finsetSum _ (fun α _ => henergyInt α)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (∑ α, gradNormSq (homExt (fun ζ => w ζ α)) (ξ : 𝔼 6)) = gradNormSq (homExt w) (ξ : 𝔼 6)
    rw [gradNormSq_homExt_eq_sum_conformalField w (ξ : 𝔼 6)]
    have hterm : ∀ α, gradNormSq (homExt (fun ζ => w ζ α)) (ξ : 𝔼 6)
        = ∑ i, ⟪conformalField w (EuclideanSpace.single i 1) (ξ : 𝔼 6),
            EuclideanSpace.single α 1⟫ ^ 2 := fun α => by
      rw [hwcoord α]; exact gradNormSq_homExt_inner hw (EuclideanSpace.single α 1) ξ.2
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).sum_sq_inner_right]
    simp only [EuclideanSpace.basisFun_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]
  -- squared-norm sums
  have hzz : (∑ α, ∫ ξ, ‖z (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ‖z ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := sum_integral_coord_sq hzc
  have hpp : (∑ α, ∫ ξ, ‖p (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ‖p ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := sum_integral_coord_sq hpc
  have hww : (∑ α, ∫ ξ, ‖w (ξ : 𝔼 6) α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ‖p ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) + ∫ ξ, ‖z ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [sum_integral_coord_sq hwc]
    have hcross : ∫ ξ, (⟪p ξ, z ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
      refine sphere_integral_eq_zero_of_odd' (f := fun ξ => (⟪p ξ, z ξ⟫ : ℝ)) (fun ξ => ?_)
      rw [hpe ξ, hzo ξ, inner_neg_right]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖w (ξ : 𝔼 6)‖ ^ 2
        = ‖p (ξ : 𝔼 6)‖ ^ 2 + 2 * (⟪p (ξ : 𝔼 6), z (ξ : 𝔼 6)⟫ : ℝ)
          + ‖z (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by rw [hwdef]; exact norm_add_sq_real _ _
    have ipp : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖p (ξ : 𝔼 6)‖ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (hpc.norm.pow 2)
    have izz : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖z (ξ : 𝔼 6)‖ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (hzc.norm.pow 2)
    have ipz : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * (⟪p (ξ : 𝔼 6), z (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ (hpc.inner hzc)).const_mul 2
    have iAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖p (ξ : 𝔼 6)‖ ^ 2 + 2 * (⟪p (ξ : 𝔼 6), z (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      ipp.add ipz
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iAB izz,
      integral_add ipp ipz, integral_const_mul, hcross]
    ring
  -- assemble
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [hzz, hone, hpp, hzero, henergy, hww] at hsum
  linarith [hsum]

end HarmonicMap
