module

public import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.DegreeSums

/-!
# Component estimates for the positive diagonal variations

III.1.13, `main.tex` lines 7598–7619. For (ZA) retain the exact mass of the
first harmonic on each axis. In the upper current bound retain degree two
separately and compare higher weights with the excess eigenvalues.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼}

private theorem z_axis_current (hu : IsSmoothLink 6 6 u) {g : 𝔼 → ℝ}
    (hg : ∀ j, harmonicComponentSq 6 j g ≤ degreeMass u j) :
    (∑' j : ℕ, ((j : ℝ) + 7) * harmonicComponentSq 6 (j + 2) g) ≤
      4 / 9 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) + 31 / 9 * degreeMass u 2 := by
  obtain ⟨h₁, hE, h₀, -, -⟩ := degreeMass_sums hu
  have h : HasSum (fun j => (sphericalEigenvalue 6 j - 6) * degreeMass u j)
      (linkEnergy u - 6) := by
    have h' := hE.sub (h₁.mul_left 6)
    rw [mul_one] at h'
    exact h'.congr_fun fun j => by ring
  have ht := (hasSum_nat_add_iff' 2).mpr h
  rw [Finset.sum_range_succ, Finset.sum_range_one, h₀,
    show sphericalEigenvalue 6 0 = 0 by norm_num [sphericalEigenvalue],
    show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue],
    show (0 - 6) * ‖sphereAverage u‖ ^ 2 + (6 - 6) * degreeMass u 1 =
      -(6 * ‖sphereAverage u‖ ^ 2) by ring, sub_neg_eq_add] at ht
  have hm := (ht.mul_left (4 / 9)).add (hasSum_ite_eq 0 (31 / 9 * degreeMass u 2))
  have hle (j : ℕ) : ((j : ℝ) + 7) * harmonicComponentSq 6 (j + 2) g ≤
      4 / 9 * ((sphericalEigenvalue 6 (j + 2) - 6) * degreeMass u (j + 2)) +
        (if j = 0 then 31 / 9 * degreeMass u 2 else 0) := by
    refine (mul_le_mul_of_nonneg_left (hg _) (by positivity : 0 ≤ (j : ℝ) + 7)).trans ?_
    by_cases hj : j = 0
    · subst j
      norm_num [sphericalEigenvalue]
      linarith
    · rw [ite_eq_right hj, add_zero, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (degreeMass_nonneg u _)
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      simp only [sphericalEigenvalue]
      push_cast
      nlinarith only [hj']
  have hs := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (harmonicComponentSq_nonneg _ _ _)) hle hm.summable
  exact hasSum_le hle hs.hasSum hm

/-- **III.1.13, (ZA).** Bounds for the component mass and current term in (DI). -/
theorem self_z_axis (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (i : Fin 7) :
    let D := sixHarmonics u x
    let l := D.s * x i
    (∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ) ≤ l / 7 + (1 - D.s) ∧
    -(α i ^ 2) / 7 + (∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)) ≤
      -l / 7 + D.t * (7 * D.q 2 + 4 * D.R₀ / 9 - 32 * D.q 2 / 9) := by
  intro D l
  let g := fun ξ => (⟪u ξ, f i⟫ : ℝ)
  have hl : α i ^ 2 = l := self_axis_sq hF hA i
  have hg (j : ℕ) : harmonicComponentSq 6 j g ≤ degreeMass u j := by
    rw [degreeMass, ← sum_harmonicComponentSq_basis j hu.contDiffOn f]
    exact Finset.single_le_sum (f := fun a => harmonicComponentSq 6 j (fun ξ => ⟪u ξ, f a⟫))
      (fun _ _ => harmonicComponentSq_nonneg _ _ _) (Finset.mem_univ i)
  constructor
  · have hgc : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
    have h1 : harmonicComponentSq 6 1 g = l / 7 := by
      rw [(harmonicComponentSq_inner hu.contDiffOn (f i)).2, ← e.sum_sq_inner_right,
        Finset.sum_eq_single i]
      · rw [ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_left, f.inner_eq_ite,
          ite_eq_left rfl, mul_one, hl]
        norm_num
      · intro j _ hj
        rw [ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_left, f.inner_eq_zero hj,
          mul_zero, zero_pow (by decide)]
      · exact fun h => absurd (Finset.mem_univ i) h
    obtain ⟨hfull, -, -, hfirst, -⟩ := degreeMass_sums hu
    have hpart := sphere_l2_parseval 6 g hgc
    simp only [Real.norm_eq_abs, sq_abs] at hpart
    have hres := hasSum_le (fun j => by
        by_cases hj : j = 1
        · subst j; simp
        · simpa only [ite_eq_right hj, sub_zero] using hg j)
      (hpart.sub (hasSum_ite_eq 1 (harmonicComponentSq 6 1 g)))
      (hfull.sub (hasSum_ite_eq 1 (degreeMass u 1)))
    rw [h1, hfirst] at hres
    exact (sub_le_iff_le_add'.mp hres)
  · rw [hl]
    refine add_le_add le_rfl ((z_axis_current hu hg).trans_eq ?_)
    have ht0 : 0 < D.t := sub_pos.mpr ht
    change 4 / 9 * (D.t + 6 * D.B) + 31 / 9 * degreeMass u 2 =
      D.t * (7 * (degreeMass u 2 / D.t) + 4 * (1 + 6 * (D.B / D.t)) / 9
        - 32 * (degreeMass u 2 / D.t) / 9)
    field_simp
    ring

end HarmonicMap
