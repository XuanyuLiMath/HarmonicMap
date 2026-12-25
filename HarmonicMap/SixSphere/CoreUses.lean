module

public import HarmonicMap.SixSphere.LinearHeight
public import HarmonicMap.Analysis.HarmonicLadder
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.Link.Stress
public import HarmonicMap.SixSphere.NormalizedFrame
public import HarmonicMap.Defs.ComparisonCore

/-!
# The linear bound and the diagonal square of a test

`main.tex` lines 1508–1519, 2007–2075 and 3728–3830.
The facts used by both the diagonal test of II.5 and the two tests of II.D: the axis energy lower
bound (E.AX), the linear bound `D_f`, and the bounds of the diagonal square `diagSquare`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- Only degrees zero and two of `U` reach degree one of `x U` on `S⁶` (`main.tex` line 1511). -/
theorem HarmonicLadder.normSq_proj_one_mul_le
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {H : ℕ → Submodule ℝ 𝓗}
    [∀ j, (H j).HasOrthogonalProjection] {m : 𝓗 →L[ℝ] 𝓗} (hm : HarmonicLadder 6 H m) (U : 𝓗) :
    ‖(H 1).starProjection (m U)‖ ^ 2
      ≤ 4 / 7 * ‖(H 0).starProjection U‖ ^ 2 + 16 / 63 * ‖(H 2).starProjection U‖ ^ 2 := by
  set n₀ := ‖(H 0).starProjection U‖ with hn0
  set n₂ := ‖(H 2).starProjection U‖ with hn2
  set q := (H 1).starProjection (m U) with hqdef
  have hq : q ∈ H 1 := (H 1).starProjection_apply_mem (m U)
  obtain ⟨p, hp, r, hr, hpr, hid⟩ := hm.succ 0 q hq
  push_cast at hid
  have hqU : ⟪q, m U⟫ = ‖q‖ ^ 2 := by
    have h := Submodule.starProjection_inner_eq_zero (K := H 1) (m U) q hq
    rw [inner_sub_left, sub_eq_zero, ← hqdef] at h
    rw [real_inner_comm (m U) q, h, real_inner_self_eq_norm_sq]
  have hsymm : ⟪q, m U⟫ = ⟪m q, U⟫ := (hm.symm q U).symm
  have hpU : ⟪p, U⟫ ≤ ‖p‖ * n₂ := by
    have h := Submodule.starProjection_inner_eq_zero (K := H 2) U p hp
    have h3 : ⟪p, U - (H 2).starProjection U⟫ = 0 := by rw [real_inner_comm]; exact h
    rw [inner_sub_right, sub_eq_zero] at h3
    rw [h3]; exact real_inner_le_norm p _
  have hrU : ⟪r, U⟫ ≤ ‖r‖ * n₀ := by
    have h := Submodule.starProjection_inner_eq_zero (K := H 0) U r hr
    have h3 : ⟪r, U - (H 0).starProjection U⟫ = 0 := by rw [real_inner_comm]; exact h
    rw [inner_sub_right, sub_eq_zero] at h3
    rw [h3]; exact real_inner_le_norm r _
  have key : ‖q‖ ^ 2 ≤ ‖p‖ * n₂ + ‖r‖ * n₀ := by
    rw [← hqU, hsymm, hpr, inner_add_left]
    linarith [hpU, hrU]
  have hr7 : ‖r‖ ^ 2 ≤ 1 / 7 * ‖q‖ ^ 2 := by
    refine HarmonicLadder.sq_le_of_adjoint (φ := q) (q := r) (n := ‖m r‖) (by norm_num) ?_ ?_
    · have hmqr : ⟪q, m r⟫ = ‖r‖ ^ 2 := by
        rw [← hm.symm q r, hpr, inner_add_left, hm.inner_eq_zero hp hr (by norm_num), zero_add,
          real_inner_self_eq_norm_sq]
      rw [← hmqr]
      exact real_inner_le_norm q (m r)
    · have := (hm.zero r hr).2
      push_cast at this
      linarith
  have hp4 : ‖p‖ ^ 2 ≤ 4 / 21 * ‖q‖ ^ 2 := by linarith [hid, hr7]
  have amgm1 : ‖p‖ * n₂ ≤ 63 / 32 * ‖p‖ ^ 2 + 8 / 63 * n₂ ^ 2 := by
    nlinarith [sq_nonneg (63 * ‖p‖ - 16 * n₂)]
  have amgm2 : ‖r‖ * n₀ ≤ 7 / 8 * ‖r‖ ^ 2 + 2 / 7 * n₀ ^ 2 := by
    nlinarith [sq_nonneg (7 * ‖r‖ - 4 * n₀)]
  linarith [key, amgm1, amgm2, hr7, hp4]

/-- Degree one of `⟨ξ, b⟩ g` is controlled by degrees zero and two of `g` (`main.tex` line 1511). -/
theorem harmonicComponentSq_one_inner_mul_le {g : (𝔼 6) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    harmonicComponentSq 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * g ξ)
      ≤ 4 / 7 * harmonicComponentSq 6 0 g + 16 / 63 * harmonicComponentSq 6 2 g := by
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  set Φ := hm.toLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) with hΦ
  have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ * g ξ : ℝ))
      =ᵐ[sphereMeasure (𝔼 6)] ⇑(sphereMul 6 b Φ) :=
    (sphereMul_toLp (d := 6) b hm).symm
  rw [harmonicComponentSq_eq_normSq 6 1 (fun ξ => ⟪(ξ : 𝔼 6), b⟫ * g ξ),
    harmonicComponentSq_eq_normSq 6 0 g, harmonicComponentSq_eq_normSq 6 2 g,
    harmonicProj_of_ae_eq hae, harmonicProj_of_ae_eq (j := 0) hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (j := 2) hm.coeFn_toLp.symm]
  exact (sphere_harmonicLadder (d := 6) hb).normSq_proj_one_mul_le Φ

/-- The energy of `g` on `S⁶` below the first two degrees (`main.tex` lines 1511–1512). -/
theorem energy_ge_two_degrees {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    14 * (∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6))) - 14 * harmonicComponentSq 6 0 g
        - 8 * harmonicComponentSq 6 1 g
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)) := by
  have h2 := integral_gradNormSq_ge_degrees hg
  have h3 := sum_harmonicComponentSq_le hg 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h3
  have h4 := harmonicComponentSq_nonneg 6 2 g
  have h5 := harmonicComponentSq_nonneg 6 3 g
  linarith

/-- **(E.AX)** The axis energy lower bound (`main.tex` lines 1508–1519). The subtracted term uses
`4 B + (16/9) n₂` in place of `(√B + √(4 n₂/3))²`, which it dominates. -/
theorem energy_linear_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    8 - 2 * ‖firstHarmonic u b‖ ^ 2 - 8 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2)
      ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  set μ := sphereMeasure (𝔼 6) with hμ
  set c : Fin (k + 1) → 𝔼 k := fun α => EuclideanSpace.single α 1 with hc
  -- continuity facts
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cuc : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, c α⟫ : ℝ) :=
    fun α => cu.inner continuous_const
  -- `∑ α ⟨u ξ, c α⟩² = 1` on the sphere
  have hnorm1 : ∀ ξ : sphere (0 : 𝔼 6) 1, ∑ α, (⟪u ξ, c α⟫ : ℝ) ^ 2 = 1 := by
    intro ξ
    have hval : ∀ α, (⟪u ξ, c α⟫ : ℝ) = u ξ α := by
      intro α; rw [hc]; rw [EuclideanSpace.inner_single_right]; simp
    simp_rw [hval]
    rw [← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
  -- the per-column lemma
  have L := fun α => integral_gradNormSq_linear_mul_height hu hharm b 0 (c α)
  -- integrand of the energy
  have iE : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, c α⟫ : ℝ) ^ 2 *
      ((0 + ⟪(ξ : 𝔼 6), b⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖b‖ ^ 2 - ⟪(ξ : 𝔼 6), b⟫ ^ 2))) μ :=
    fun α => integrable_sphere_of_continuous 6 _
      (((cuc α).pow 2).mul ((((continuous_const.add cf).pow 2).mul ce).add
        (continuous_const.sub (cf.pow 2))))
  have hbb : ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 ∂μ = 1 / 7 := by
    have h := sphere_inner_moment 6 b b
    simp_rw [← pow_two] at h
    rw [h, real_inner_self_eq_norm_sq, hb]; norm_num
  -- SE = E_grad + 6/7
  have hSE : (∑ α, ∫ ξ, gradNormSq (homExt fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ)) ξ ∂μ)
      = (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂μ) + 6 / 7 := by
    have ifg : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 * gradNormSq (homExt u) ξ) μ :=
      integrable_sphere_of_continuous 6 _ ((cf.pow 2).mul ce)
    have ig : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (1 - (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2)) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.sub (cf.pow 2))
    have ibsq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (cf.pow 2)
    have h1 : (∑ α, ∫ ξ, gradNormSq (homExt fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ)) ξ ∂μ)
        = ∫ ξ, ((⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 * gradNormSq (homExt u) ξ
            + (1 - ⟪(ξ : 𝔼 6), b⟫ ^ 2)) ∂μ := by
      rw [Finset.sum_congr rfl fun α _ => (L α).2, ← integral_finsetSum _ fun α _ => iE α]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.sum_mul, hnorm1 ξ, one_mul, zero_add, hb]
      norm_num
    rw [h1, integral_add ifg ig, integral_sub (integrable_const _) ibsq, hbb]
    simp only [integral_const, probReal_univ, one_smul]
    have hcomm : ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 * gradNormSq (homExt u) ξ ∂μ
        = ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
    rw [hcomm]; ring
  -- S1 = 2
  have iS1 : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ((0 + ⟪(ξ : 𝔼 6), b⟫) * (⟪u ξ, c α⟫ : ℝ)) ^ 2) μ :=
    fun α => integrable_sphere_of_continuous 6 _ (((continuous_const.add cf).mul (cuc α)).pow 2)
  have hS1 : (∑ α, 14 * ∫ ξ, ((0 + ⟪(ξ : 𝔼 6), b⟫) * (⟪u ξ, c α⟫ : ℝ)) ^ 2 ∂μ) = 2 := by
    have key : (∑ α, ∫ ξ, ((0 + ⟪(ξ : 𝔼 6), b⟫) * (⟪u ξ, c α⟫ : ℝ)) ^ 2 ∂μ)
        = ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 ∂μ := by
      rw [← integral_finsetSum _ fun α _ => iS1 α]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [mul_pow, zero_add]
      rw [← Finset.mul_sum, hnorm1 ξ, mul_one]
    rw [← Finset.mul_sum, key, hbb]; norm_num
  -- S0 = 2/7 ‖A b‖²
  have hint0 : ∀ α, ∫ ξ, (fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ)) ξ ∂μ
      = ⟪firstHarmonic u b, c α⟫ / 7 := by
    intro α
    have : ∫ ξ, ((0 + ⟪(ξ : 𝔼 6), b⟫) * (⟪u ξ, c α⟫ : ℝ)) ∂μ
        = ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ * (⟪u ξ, c α⟫ : ℝ)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [zero_add])
    rw [this, sphere_integral_inner_mul_inner hu.contDiffOn b (c α)]
    norm_num
  have hS0 : (∑ α, 14 * harmonicComponentSq 6 0 (fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ)))
      = 2 / 7 * ‖firstHarmonic u b‖ ^ 2 := by
    have hz : ∀ α, (14 : ℝ) * harmonicComponentSq 6 0 (fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ))
        = 2 / 7 * (firstHarmonic u b α) ^ 2 := by
      intro α
      have hval : (⟪firstHarmonic u b, c α⟫ : ℝ) = firstHarmonic u b α := by
        rw [hc]; rw [EuclideanSpace.inner_single_right]; simp
      rw [harmonicComponentSq_zero (L α).1, hint0 α, hval]; ring
    rw [Finset.sum_congr rfl fun α _ => hz α, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  -- SN ≤ 8 (4/7 B + 16/63 n₂)
  have hcd_u : ∀ α, ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, c α⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    fun α => hu.contDiffOn.inner ℝ contDiffOn_const
  have hN1le : ∀ α, 8 * harmonicComponentSq 6 1 (fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ))
      ≤ 8 * (4 / 7 * harmonicComponentSq 6 0 (fun ζ => (⟪u ζ, c α⟫ : ℝ))
        + 16 / 63 * harmonicComponentSq 6 2 (fun ζ => (⟪u ζ, c α⟫ : ℝ))) := by
    intro α
    have hlam : (fun ζ : 𝔼 6 => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ))
        = fun ζ => ⟪(ζ : 𝔼 6), b⟫ * (⟪u ζ, c α⟫ : ℝ) := by funext ζ; rw [zero_add]
    rw [hlam]
    have := harmonicComponentSq_one_inner_mul_le (hcd_u α) hb
    linarith
  have hSN : (∑ α, 8 * harmonicComponentSq 6 1 (fun ζ => (0 + ⟪ζ, b⟫) * (⟪u ζ, c α⟫ : ℝ)))
      ≤ 8 * (4 / 7 * ‖sphereAverage u‖ ^ 2 + 16 / 63 * degreeMass u 2) := by
    refine (Finset.sum_le_sum fun α _ => hN1le α).trans ?_
    have hN0 : ∀ α, harmonicComponentSq 6 0 (fun ζ => (⟪u ζ, c α⟫ : ℝ))
        = ⟪sphereAverage u, c α⟫ ^ 2 := fun α => (harmonicComponentSq_inner hu.contDiffOn (c α)).1
    have hN2eq : ∀ α, harmonicComponentSq 6 2 (fun ζ => (⟪u ζ, c α⟫ : ℝ))
        = harmonicComponentSq 6 2 (fun ζ => u ζ α) := by
      intro α
      congr 1; funext ζ; rw [hc]; rw [EuclideanSpace.inner_single_right]; simp
    simp_rw [hN0, hN2eq, mul_add]
    rw [Finset.sum_add_distrib]
    have e1 : (∑ α, 8 * (4 / 7 * (⟪sphereAverage u, c α⟫ : ℝ) ^ 2))
        = 8 * (4 / 7 * ‖sphereAverage u‖ ^ 2) := by
      have : ∀ α, (⟪sphereAverage u, c α⟫ : ℝ) = sphereAverage u α := by
        intro α; rw [hc]; rw [EuclideanSpace.inner_single_right]; simp
      simp_rw [this, show ∀ α, (8 : ℝ) * (4 / 7 * (sphereAverage u α) ^ 2)
        = 32 / 7 * (sphereAverage u α) ^ 2 from fun α => by ring, ← Finset.mul_sum,
        ← EuclideanSpace.real_norm_sq_eq]
      ring
    have e2 : (∑ α, 8 * (16 / 63 * harmonicComponentSq 6 2 (fun ζ => u ζ α)))
        = 8 * (16 / 63 * degreeMass u 2) := by
      rw [degreeMass]
      simp_rw [show ∀ α, (8 : ℝ) * (16 / 63 * harmonicComponentSq 6 2 (fun ζ => u ζ α))
        = 128 / 63 * harmonicComponentSq 6 2 (fun ζ => u ζ α) from fun α => by ring,
        ← Finset.mul_sum]
      ring
    rw [e1, e2]
  -- combine
  have hcomb := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
    energy_ge_two_degrees (L α).1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hcomb
  rw [hS1, hS0, hSE] at hcomb
  linarith [hSN, hcomb]

/-- The scaling step from unit vectors to a linear bound `H^{[r]}(f P) ≤ D_f ‖f‖²` (`main.tex`
line 1518). -/
theorem isLinearBound_of_unit {r c₀ Df : ℝ} (hr : 2 ≤ r)
    (h : ∀ b : 𝔼 6, ‖b‖ = 1 → c₀ ≤ 7 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)))
    (hD : 12.25 * r - (r - 2) * c₀ ≤ Df) : IsLinearBound u r Df := by
  intro b
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  set b' := ‖b‖⁻¹ • b with hb'
  have hb'1 : ‖b'‖ = 1 := by
    rw [hb', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn]
  have hval : ∀ ξ : 𝔼 6, (⟪ξ, b⟫ : ℝ) = ‖b‖ * ⟪ξ, b'⟫ := fun ξ => by
    rw [hb', real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hbn, one_mul]
  have hI1 : ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖b‖ ^ 2 * ∫ ξ, (⟪(ξ : 𝔼 6), b'⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hval (ξ : 𝔼 6)]; ring
  have hI2 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖b‖ ^ 2 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b'⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hval (ξ : 𝔼 6)]; ring
  have hbb : ∫ ξ, (⟪(ξ : 𝔼 6), b'⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := by
    have hm := sphere_inner_moment 6 b' b'
    simp_rw [← pow_two] at hm
    rw [hm, real_inner_self_eq_norm_sq, hb'1]; norm_num
  change 12.25 * r * (∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)))
      - (r - 2) * (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    ≤ Df * ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6))
  rw [hI1, hI2, hbb]
  set M := ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), b'⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) with hMdef
  have hr2 : (0 : ℝ) ≤ r - 2 := by linarith
  have hunit : 12.25 * r * (1 / 7) - (r - 2) * M ≤ Df * (1 / 7) := by
    have h1 : (r - 2) * c₀ ≤ (r - 2) * (7 * M) := mul_le_mul_of_nonneg_left (h b' hb'1) hr2
    nlinarith [h1, hD]
  nlinarith [mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖b‖)]

/-- `‖Aᵗ (V e_i)‖² = s x_i²`. -/
theorem normSq_adjoint_normalizedHarmonic (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ‖(firstHarmonic u).adjoint (normalizedHarmonic u (e i))‖ ^ 2
      = firstHarmonicMass u * x i ^ 2 := by
  obtain ⟨hVij, _, _⟩ := normalized_frame hF hs
  have hAV : ∀ v, firstHarmonic u v = √(firstHarmonicMass u) • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne',
      one_smul]
  have hterm : ∀ l, (⟪e l, (firstHarmonic u).adjoint (normalizedHarmonic u (e i))⟫ : ℝ)
      = if l = i then √(firstHarmonicMass u) * x i else 0 := by
    intro l
    rw [ContinuousLinearMap.adjoint_inner_right, hAV (e l), real_inner_smul_left, hVij l i,
      mul_ite, mul_zero]
    split_ifs with h
    · rw [h]
    · rfl
  have hsq : ∀ l, (if l = i then √(firstHarmonicMass u) * x i else (0 : ℝ)) ^ 2
      = if l = i then firstHarmonicMass u * x i ^ 2 else 0 := by
    intro l; split_ifs
    · rw [mul_pow, Real.sq_sqrt hs.le]
    · ring
  rw [← e.sum_sq_inner_right ((firstHarmonic u).adjoint (normalizedHarmonic u (e i)))]
  simp_rw [hterm, hsq]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

/-- Each target direction `w` carries at most its share of the mean and the residual (`main.tex`
line 464, inner step of (E.A5)). -/
theorem integral_component_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (w : 𝔼 k) :
    ∫ ξ, ⟪u ξ, w⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ‖(firstHarmonic u).adjoint w‖ ^ 2 / 7
        + ‖w‖ ^ 2 * (‖sphereAverage u‖ ^ 2
            + (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) / 8) := by
  obtain ⟨h1, -⟩ := integral_component_eq hu hharm w
  have hcs : ⟪sphereAverage u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖sphereAverage u‖ ^ 2 := by
    have h2 : ⟪sphereAverage u, w⟫ ^ 2 ≤ (‖sphereAverage u‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ w) 2
    nlinarith [h2]
  have hle := residual_le_total hu hharm w
  have hR : 0 ≤ residualMass u w := residualMass_nonneg w
  have hle2 : 8 * residualMass u w ≤ ‖w‖ ^ 2 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) := by
    have heq : ‖w‖ ^ 2 * ((∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * (1 - ‖sphereAverage u‖ ^ 2))
        = ‖w‖ ^ 2 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) := by
      rw [linkEnergy]; ring
    have hX : 0 ≤ residualExcess u w := residualExcess_nonneg hu.contDiffOn w
    linarith [hle.2, heq]
  have hR8 : residualMass u w
      ≤ ‖w‖ ^ 2 * ((linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) / 8) := by
    rw [← mul_div_assoc]; linarith [hle2]
  rw [h1]
  have h7 : ‖(firstHarmonic u).adjoint w‖ ^ 2 / (((6 : ℕ) : ℝ) + 1)
      = ‖(firstHarmonic u).adjoint w‖ ^ 2 / 7 := by norm_num
  rw [h7, show ⟪sphereAverage u, w⟫ ^ 2 + ‖(firstHarmonic u).adjoint w‖ ^ 2 / 7 + residualMass u w
      = ‖(firstHarmonic u).adjoint w‖ ^ 2 / 7 + (⟪sphereAverage u, w⟫ ^ 2 + residualMass u w)
      from by ring]
  exact add_le_add (le_refl _) (by rw [mul_add]; exact add_le_add hcs hR8)

/-- The energy of the conformal field along axis `e_i` (`main.tex` line 1518, used for the diagonal
square). -/
theorem integral_normSq_conformalField_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x) (i : Fin 7) :
    ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ 1 / 7 + (linkEnergy u - 6) / 2 + 5 / 7 * (firstHarmonicMass u * x i)
        + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2) := by
  have hstress := conformalField_stress hu hharm (e i)
  have hAx : ‖firstHarmonic u (e i)‖ ^ 2 = firstHarmonicMass u * x i := by
    rw [← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic i i]; simp
  have hM := energy_linear_ge hu hharm (e.norm_eq_one i)
  rw [hAx] at hM
  have hEeq : (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6))) = linkEnergy u := rfl
  have h6 : ((6 : ℕ) : ℝ) - 1 = 5 := by norm_num
  rw [e.norm_eq_one i, one_pow, one_mul, hEeq, h6] at hstress
  linarith [hstress, hM]

/-- The degrees `j ≥ 2` of `u · b` on `S⁶`, weighted by `j + 7`, are bounded by `(7/8) ‖b‖²
(t + 6 B)` (`main.tex` line 975). -/
theorem tsum_seven_degree_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) :
    ∑' j : ℕ, ((j : ℝ) + 6 + 1) * harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, b⟫)
      ≤ 7 / 8 * (‖b‖ ^ 2 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)) := by
  have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ :=
    ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
  have hsumN : Summable fun j : ℕ =>
      harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)) :=
    (hasSum_degree_tail (d := 6) hg).1.summable
  have hsum2 : Summable fun j : ℕ =>
      ((j : ℝ) + 2) * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)) := by
    have h := (summable_nat_add_iff 2).mpr (summable_mul_harmonicComponentSq (d := 6) hg)
    simpa using h
  have hReq : (∑' j, harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)))
        = residualMass u b := by
    have h1 := (hasSum_degree_tail (d := 6) hg).1.tsum_eq
    obtain ⟨h3, h4⟩ := harmonicComponentSq_inner (d := 6) hu.contDiffOn b
    obtain ⟨h5, -⟩ := integral_component_eq (d := 6) hu hharm b
    rw [h1, h3, h4, h5]; ring
  have hsplit : (∑' j : ℕ, ((j : ℝ) + 6 + 1)
          * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)))
      = (∑' j : ℕ, ((j : ℝ) + 2) * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)))
        + 5 * ∑' j : ℕ, harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)) := by
    rw [← tsum_mul_left, ← Summable.tsum_add hsum2 (Summable.mul_left 5 hsumN)]
    refine tsum_congr fun j => ?_; ring
  rw [hsplit, hReq]
  have hdeg := tsum_degree_mul_le hu hharm b
  have hX : 0 ≤ residualExcess u b := residualExcess_nonneg hu.contDiffOn b
  have htot' : 8 * residualMass u b + residualExcess u b
      ≤ ‖b‖ ^ 2 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) := by
    have hEeq : (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6))) = linkEnergy u := rfl
    have hrw : ‖b‖ ^ 2 * ((∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * (1 - ‖sphereAverage u‖ ^ 2))
        = ‖b‖ ^ 2 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) := by rw [hEeq]; ring
    linarith [(residual_le_total hu hharm b).2, hrw]
  linarith [hdeg, hX, htot']

/-- The current of the diagonal correction with itself is bounded below by its trace and above by
the residual (`main.tex` lines 2663–2668; II.5.2, II.D.1). -/
theorem integral_currentPairing_corrMap_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {T : TestCoeffs} (h0 : ∑ i, x i * T.p i = 0) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ
        ∂(sphereMeasure (𝔼 6))
      ≤ -(firstHarmonicMass u / 7) * ∑ i, (x i * T.p i) ^ 2
        + 7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) * T.correction x := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hcm : ∀ j, corrMap u e T (e j) = T.p j • normalizedHarmonic u (e j) := fun j => by
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  have hAV : ∀ v, firstHarmonic u v = √(firstHarmonicMass u) • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne',
      one_smul]
  have hss : √(firstHarmonicMass u) * √(firstHarmonicMass u) = firstHarmonicMass u :=
    Real.mul_self_sqrt hs.le
  have hinner : ∀ i j, ⟪firstHarmonic u (e i), corrMap u e T (e j)⟫
      = if i = j then √(firstHarmonicMass u) * x i * T.p i else 0 := by
    intro i j
    rw [hcm j, real_inner_smul_right, hAV (e i), real_inner_smul_left, hVij i j]
    split_ifs with h
    · subst h; ring
    · ring
  have hnb : ∀ i, ‖corrMap u e T (e i)‖ ^ 2 = x i * T.p i ^ 2 := by
    intro i
    rw [hcm i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      hVij i i, ite_eq_left rfl]; ring
  have hbound := (integral_currentPairing_clm_bounds (d := 6) hu.contDiffOn (corrMap u e T) e).2
  refine hbound.trans ?_
  -- trace vanishes
  have htrace : (∑ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫) = 0 := by
    have h : ∀ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫
        = √(firstHarmonicMass u) * (x i * T.p i) := fun i => by
      rw [hinner i i, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, h0, mul_zero]
  -- double sum is s ∑ (x_i p_i)²
  have hdouble : (∑ i, ∑ j, ⟪firstHarmonic u (e i), corrMap u e T (e j)⟫
      * ⟪firstHarmonic u (e j), corrMap u e T (e i)⟫)
      = firstHarmonicMass u * ∑ i, (x i * T.p i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hinner i i, ite_eq_left rfl,
        show √(firstHarmonicMass u) * x i * T.p i * (√(firstHarmonicMass u) * x i * T.p i)
          = (√(firstHarmonicMass u) * √(firstHarmonicMass u)) * (x i * T.p i) ^ 2 from by ring, hss]
    · intro j _ hj
      rw [hinner i j]
      split_ifs with h
      · exact absurd h.symm hj
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  -- the series part
  have hseries : (∑' j : ℕ, ((j : ℝ) + (6 : ℕ) + 1)
        * ∑ i, harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, corrMap u e T (e i)⟫))
      ≤ 7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) * T.correction x := by
    have q1 : ∀ i, Summable fun j : ℕ => ((j : ℝ) + (6 : ℕ) + 1)
        * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) := by
      intro i
      have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) {0}ᶜ :=
        ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
      have s1 : Summable fun j : ℕ => ((j : ℝ) + 2)
          * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) := by
        have h := (summable_nat_add_iff 2).mpr (summable_mul_harmonicComponentSq (d := 6) hg)
        simpa using h
      have s2 : Summable fun j : ℕ =>
          harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) :=
        (hasSum_degree_tail (d := 6) hg).1.summable
      refine (s1.add (Summable.mul_left 5 s2)).congr fun j => ?_
      push_cast; ring
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun i _ => q1 i)]
    simp only [Nat.cast_ofNat]
    refine (Finset.sum_le_sum fun i _ =>
      tsum_seven_degree_le hu hharm (corrMap u e T (e i))).trans ?_
    rw [TestCoeffs.correction, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [hnb i]; ring
  rw [htrace, hdouble]
  have h7 : ((6 : ℕ) : ℝ) + 1 = 7 := by norm_num
  rw [h7, show ((0 : ℝ) ^ 2 - firstHarmonicMass u * ∑ i, (x i * T.p i) ^ 2) / 7
      = -(firstHarmonicMass u / 7) * ∑ i, (x i * T.p i) ^ 2 from by ring]
  linarith [hseries]

/-- `∫ ⟨u, V e_i⟩² ≤ s x_i²/7 + x_i (1 - s)`: the component of `u` on axis `e_i` carries at most its
share of the first harmonic and of the length defect (inner step of (E.A5)). -/
theorem integral_component_normalized_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u * x i ^ 2 / 7 + x i * (1 - firstHarmonicMass u) := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  set w := normalizedHarmonic u (e i) with hw
  have hVn : ‖w‖ ^ 2 = x i := by
    rw [hw, ← real_inner_self_eq_norm_sq, hVij i i]; simp
  have clr : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => linkResidual u (ξ : 𝔼 6) := by
    simp only [linkResidual]
    exact ((continuous_sphere_restrict hu.contDiffOn.continuousOn).sub continuous_const).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val)
  have hres2 : residualMass u w
      ≤ ‖w‖ ^ 2 * ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [residualMass, ← integral_const_mul]
    refine integral_mono
      (integrable_sphere_of_continuous 6 _ ((continuous_const.inner clr).pow 2))
      (integrable_sphere_of_continuous 6 _ (continuous_const.mul (clr.norm.pow 2)))
      (fun ξ => ?_)
    have h2 : ⟪w, linkResidual u (ξ : 𝔼 6)⟫ ^ 2 ≤ (‖w‖ * ‖linkResidual u (ξ : 𝔼 6)‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w _) 2
    nlinarith [h2]
  have hBR : ‖sphereAverage u‖ ^ 2 + ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = 1 - firstHarmonicMass u := by
    have h := sphere_pythagoras 6 u hu.contDiffOn
    have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
        rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
      simp only [h5]; simp
    have h7 : (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = firstHarmonicMass u := rfl
    have h8 : (∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
    rw [h4, h7, h8] at h
    linarith [h]
  have hcs2 : ⟪sphereAverage u, w⟫ ^ 2 ≤ ‖sphereAverage u‖ ^ 2 * x i := by
    have h2 : ⟪sphereAverage u, w⟫ ^ 2 ≤ (‖sphereAverage u‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ w) 2
    nlinarith [h2, hVn]
  rw [hVn] at hres2
  have hBRx : x i * ‖sphereAverage u‖ ^ 2 + x i * ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = x i * (1 - firstHarmonicMass u) := by rw [← mul_add, hBR]
  obtain ⟨heq, -⟩ := integral_component_eq hu hharm w
  rw [heq, normSq_adjoint_normalizedHarmonic hF hs i,
    show (((6 : ℕ) : ℝ) + 1) = 7 from by norm_num]
  nlinarith [hcs2, hres2, hBRx]

/-- **Bounds of the diagonal square** (`main.tex` lines 2007–2075, 3728–3830). The part of the trace
quadratic in the diagonal correction is bounded by the correction mass and the squares `(x_i p_i)²`,
for any test with `∑ x_i p_i = 0`. -/
theorem diagSquare_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {T : TestCoeffs} (hr : 1 ≤ T.r) (hk : T.r - 1 ≤ 4.5 * T.kZ)
    (h0 : ∑ i, x i * T.p i = 0) :
    diagSquare u e x T
      ≤ T.correction x * ((1 + 0.75 * T.r) + (T.r - 1) * (1 - firstHarmonicMass u)
          + 2.25 * T.kZ ^ 2 * (1 / 7 + (linkEnergy u - 6) / 2
              + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2))
          + (4.5 * T.kZ - (T.r - 1)) * (7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)))
        + firstHarmonicMass u / 7 * ((T.r - 1) + 11.25 * T.kZ ^ 2 - (4.5 * T.kZ - (T.r - 1)))
          * ∑ i, (x i * T.p i) ^ 2 := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hS1 : (∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
          ∂(sphereMeasure (𝔼 6)))
      ≤ firstHarmonicMass u / 7 * ∑ i, (x i * T.p i) ^ 2
        + (1 - firstHarmonicMass u) * T.correction x := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (integral_component_normalized_le hu hharm hF hs i) (sq_nonneg (T.p i))).trans (le_of_eq ?_)
    rw [TestCoeffs.correction, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS2 : (∑ i, x i * T.p i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ (1 / 7 + (linkEnergy u - 6) / 2
            + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2)) * T.correction x
        + 5 * firstHarmonicMass u / 7 * ∑ i, (x i * T.p i) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (integral_normSq_conformalField_le hu hharm hF i)
      (mul_nonneg (hxnn i) (sq_nonneg (T.p i)))).trans (le_of_eq ?_)
    rw [TestCoeffs.correction, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS3 := integral_currentPairing_corrMap_le hu hharm hF hs h0
  have hr1 : (0 : ℝ) ≤ T.r - 1 := by linarith
  have hkz : (0 : ℝ) ≤ 2.25 * T.kZ ^ 2 := by positivity
  have hk' : (0 : ℝ) ≤ 4.5 * T.kZ - (T.r - 1) := by linarith
  rw [diagSquare]
  refine (add_le_add (add_le_add (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hS1 hr1)) (mul_le_mul_of_nonneg_left hS2 hkz))
      (mul_le_mul_of_nonneg_left hS3 hk')).trans (le_of_eq ?_)
  ring

end HarmonicMap
