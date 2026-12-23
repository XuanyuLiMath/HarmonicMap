module

public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Link.SingularValues
public import HarmonicMap.SixSphere.ProjectionScalar
public import HarmonicMap.SixSphere.Strain

/-!
# The trace of `Q` on a target projection: (E.A6)

`main.tex` lines 978–1019. **Shared with Part III** (equation (12), lines 4545–4575). For a target
projection `P_p` of rank `p = 1, 2` with orthonormal basis `b_a` of its range,
`x = ∑_a (u · b_a)²` is `|P_p u|²` and `∑_a |d(u · b_a)|²` is `tr(P_p Q)`, `Q = F Fᵗ`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `|S'|² ≥ 0`. -/
theorem stressNormSq_nonneg (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) : 0 ≤ stressNormSq u ξ := by
  obtain ⟨Z, -, -, h1, h2, -⟩ := exists_singular_values hu hξ
  have h := sum_sub_mean_le (fun i => ‖Z i‖ ^ 2) ∅
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1 : ℝ))
    fun i => ‖Z i‖ ^ 2
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, h1, h2] at h3
  change 0 ≤ gramNormSq u ξ - gradNormSq (homExt u) ξ ^ 2 / 6
  push_cast at h3
  linarith

/-- **The trace bound for a target projection of rank `p = 1, 2`** (`main.tex` lines 985–1001):
`tr(P_p Q) - |∇u|² (p - x)/6 ≤ |S'| √(A_p - B_p x)`, `x = |P_p u|²`, `A_p = p - p²/6`,
`B_p = (7 - 2p)/6`. The trace is `∑_a |d(u · b_a)|²` for an orthonormal basis `b_a` of the range. -/
theorem projection_trace_le {p : ℕ} (hp : p = 1 ∨ p = 2) (hu : IsSmoothLink 6 k u)
    {b : Fin p → 𝔼 k} (hb : Orthonormal ℝ b) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ a, gradNormSq (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) ξ
        - gradNormSq (homExt u) ξ * (p - ∑ a, ⟪u ξ, b a⟫ ^ 2) / 6
      ≤ √(stressNormSq u ξ)
        * √((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * ∑ a, ⟪u ξ, b a⟫ ^ 2) := by
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  obtain ⟨Z, hZ, hZu, h1, h2, h3⟩ := exists_singular_values hu hξ
  have hbessel : ∀ w : 𝔼 k, ∑ a, ⟪w, b a⟫ ^ 2 ≤ ‖w‖ ^ 2 := fun w => by
    have h := hb.sum_inner_products_le w (s := Finset.univ)
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using h
  -- the weights
  set m : Fin 6 → ℝ := fun i => ∑ a, ⟪Z i, b a⟫ ^ 2 / ‖Z i‖ ^ 2 with hm
  have hlm : ∀ i, ‖Z i‖ ^ 2 * m i = ∑ a, ⟪Z i, b a⟫ ^ 2 := fun i => by
    rcases eq_or_ne (Z i) 0 with h | h
    · simp [h]
    · have : ‖Z i‖ ^ 2 ≠ 0 := by positivity
      rw [hm]; simp only [← Finset.sum_div]; field_simp
  have hm1 : ∀ i, m i ≤ 1 := fun i => by
    simp only [hm, ← Finset.sum_div]
    exact div_le_one_of_le₀ (hbessel _) (by positivity)
  have hmsum : ∑ i, m i ≤ p - ∑ a, ⟪u ξ, b a⟫ ^ 2 := by
    simp only [hm]
    rw [Finset.sum_comm]
    have h4 : ∀ a, ∑ i, ⟪Z i, b a⟫ ^ 2 / ‖Z i‖ ^ 2 ≤ 1 - ⟪u ξ, b a⟫ ^ 2 := fun a => by
      have h5 := sum_sq_inner_div_normSq_le hZ (b a - ⟪u ξ, b a⟫ • u ξ)
      have h6 : ‖b a - ⟪u ξ, b a⟫ • u ξ‖ ^ 2 = 1 - ⟪u ξ, b a⟫ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hb.norm_eq_one, hx,
          real_inner_comm, Real.norm_eq_abs, mul_one, sq_abs]; ring
      have h7 : ∀ i, ⟪Z i, b a - ⟪u ξ, b a⟫ • u ξ⟫ = ⟪Z i, b a⟫ := fun i => by
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm (u ξ), hZu]; ring
      simpa only [h6, h7] using h5
    refine (Finset.sum_le_sum fun a _ => h4 a).trans (le_of_eq ?_)
    simp
  have h := sum_mul_weight_sub_le hp (l := fun i => ‖Z i‖ ^ 2) (m := m) (fun i => by positivity)
    (fun i => by simp only [hm]; positivity) hm1 (x := ∑ a, ⟪u ξ, b a⟫ ^ 2) (by positivity)
    ((hbessel _).trans (by rw [hx]; norm_num)) hmsum
  have h8 : ∑ i, ‖Z i‖ ^ 2 * m i = ∑ a, gradNormSq (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) ξ := by
    simp only [hlm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      rw [h3, gradNormSq_homExt_inner hu.contDiffOn (b a) hξ]
  rw [h8, h1, h2] at h
  exact h

/-- A function continuous off the origin is continuous on the sphere. -/
theorem continuous_sphere_of_continuousOn {d : ℕ} {φ : (𝔼 d) → ℝ} (h : ContinuousOn φ {0}ᶜ) :
    Continuous fun ξ : sphere (0 : 𝔼 d) 1 => φ ξ :=
  h.comp_continuous continuous_subtype_val fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ

/-- `|S'|²` is continuous on the sphere. -/
theorem continuous_stressNormSq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => stressNormSq u ξ :=
  continuous_sphere_of_continuousOn (φ := stressNormSq u)
    ((continuousOn_gramNormSq (d := 6) hu).sub
      (((continuousOn_gradNormSq (d := 6) hu).pow 2).div_const 6))

/-- `u · b` is continuous on the sphere. -/
theorem continuous_inner_const (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (b : 𝔼 k) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) :=
  continuous_sphere_restrict (u := fun ζ => (⟪u ζ, b⟫ : ℝ))
    (hu.continuousOn.inner continuousOn_const)

/-- `x = ∑_a (u · b_a)²` is continuous on the sphere. -/
theorem continuous_sum_sq_inner (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {p : ℕ}
    (b : Fin p → 𝔼 k) : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ∑ a, ⟪u ξ, b a⟫ ^ 2 :=
  continuous_finsetSum _ fun a _ => (continuous_inner_const hu (b a)).pow 2

/-- `E² ≤ ∫ |∇u|⁴`. -/
theorem sq_linkEnergy_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    linkEnergy u ^ 2 ≤ energySq u := by
  have he := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu)
  have h := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
    (h := fun ξ => gradNormSq (homExt u) ξ) (f := fun ξ => gradNormSq (homExt u) ξ ^ 2)
    (g := fun _ => 1) (integrable_sphere_of_continuous 6 _ he)
    (integrable_sphere_of_continuous 6 _ (he.pow 2)) (integrable_const _) (fun _ => by positivity)
    (fun _ => zero_le_one) fun _ => by rw [mul_one]
  simpa [linkEnergy, energySq] using h

/-- For a unit vector `b`: `∫ |∇u|² (u · b)² ≤ E / 2`. -/
theorem two_mul_projection_energy_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 k} (hb : ‖b‖ = 1) :
    2 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ linkEnergy u := by
  have he := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hy : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hc := continuous_inner_const hu.contDiffOn b
  have hec : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 :=
    he.mul (hc.pow 2)
  have h1 := rellich_inner_link (d := 6) u hu hharm b
  simp only [real_inner_comm _ b] at h1
  have h2 : ∫ ξ, gradNormSq (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6))
      ≤ ∫ ξ, gradNormSq (homExt u) ξ * (1 - ⟪u ξ, b⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) :=
    integral_mono (integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hy))
      (integrable_sphere_of_continuous 6 _ (he.mul (continuous_const.sub (hc.pow 2))))
      fun ξ => gradNormSq_homExt_inner_le (d := 6) hu hb ξ.2
  have h3 : ∫ ξ, gradNormSq (homExt u) ξ * (1 - ⟪u ξ, b⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
      = linkEnergy u - ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [linkEnergy, ← integral_sub (integrable_sphere_of_continuous 6 _ he)
      (integrable_sphere_of_continuous 6 _ hec)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  linarith

/-- The integrated trace bound against `Z` and `U` (`main.tex` lines 1002–1004), with
`C = ∫ x`, `w = ∫ |∇u|² x`, `x = ∑_a (u · b_a)²`. -/
theorem projection_mass_bounds {p : ℕ} (hp : p = 1 ∨ p = 2) (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : Fin p → 𝔼 k} (hb : Orthonormal ℝ b)
    {C w : ℝ} (hC : C = ∫ ξ, ∑ a, ⟪u ξ, b a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hw : w = ∫ ξ, gradNormSq (homExt u) ξ * ∑ a, ⟪u ξ, b a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hpos : 0 ≤ 7 * w - p * linkEnergy u) :
    ((7 * w - p * linkEnergy u) / 6) ^ 2
        ≤ stressMass u * ((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * C) ∧
      ((7 * w - p * linkEnergy u) / 6) ^ 2
        ≤ stressRatio u * (((p : ℝ) - p ^ 2 / 6) * linkEnergy u - (7 - 2 * p) / 6 * w) := by
  have he := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hS := continuous_stressNormSq hu.contDiffOn
  have hx := continuous_sum_sq_inner hu.contDiffOn b
  have hx1 : ∀ ξ : sphere (0 : 𝔼 6) 1, ∑ a, ⟪u ξ, b a⟫ ^ 2 ≤ 1 := fun ξ => by
    have h := hb.sum_inner_products_le (u ξ) (s := Finset.univ)
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)] at h
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm, one_pow] using h
  have hx0 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ a, ⟪u ξ, b a⟫ ^ 2 := fun ξ => by positivity
  -- `A - B x ≥ 0`
  set φ : sphere (0 : 𝔼 6) 1 → ℝ :=
    fun ξ => (p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * ∑ a, ⟪u ξ, b a⟫ ^ 2 with hφ
  have hφc : Continuous φ := continuous_const.sub (continuous_const.mul hx)
  have hφ0 : ∀ ξ, 0 ≤ φ ξ := fun ξ => by
    have h1 := hx1 ξ
    rcases hp with rfl | rfl <;> simp only [hφ] <;> push_cast <;> linarith
  set h : sphere (0 : 𝔼 6) 1 → ℝ := fun ξ => √(stressNormSq u ξ) * √(φ ξ) with hh
  have hhc : Continuous h := (Real.continuous_sqrt.comp hS).mul (Real.continuous_sqrt.comp hφc)
  have ih := integrable_sphere_of_continuous 6 _ hhc
  have hhsq : ∀ ξ, h ξ ^ 2 = stressNormSq u ξ * φ ξ := fun ξ => by
    rw [hh, mul_pow, Real.sq_sqrt (stressNormSq_nonneg hu ξ.2), Real.sq_sqrt (hφ0 ξ)]
  -- the trace
  have hy : ∀ a, ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) {0}ᶜ := fun a =>
    hu.contDiffOn.inner ℝ contDiffOn_const
  have it : ∀ a, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) ξ) (sphereMeasure (𝔼 6)) := fun a =>
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq (hy a))
  have iey : ∀ a, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) ξ * ⟪u ξ, b a⟫ ^ 2) (sphereMeasure (𝔼 6)) := fun a =>
    integrable_sphere_of_continuous 6 _
      (he.mul ((continuous_inner_const hu.contDiffOn (b a)).pow 2))
  have iexx : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) ξ * ∑ a, ⟪u ξ, b a⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (he.mul hx)
  have ie := integrable_sphere_of_continuous 6 _ he
  have htr : ∫ ξ, ∑ a, gradNormSq (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6))
      = w := by
    rw [integral_finsetSum _ fun a _ => it a, hw]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => iey a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := rellich_inner_link (d := 6) u hu hharm (b a)
    simpa only [real_inner_comm _ (b a)] using h1
  have iex : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) ξ * (p - ∑ a, ⟪u ξ, b a⟫ ^ 2)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (he.mul (continuous_const.sub hx))
  have hint : (7 * w - p * linkEnergy u) / 6 ≤ ∫ ξ, h ξ ∂(sphereMeasure (𝔼 6)) := by
    have h1 : ∫ ξ, (∑ a, gradNormSq (homExt fun ζ => (⟪u ζ, b a⟫ : ℝ)) ξ
        - gradNormSq (homExt u) ξ * (p - ∑ a, ⟪u ξ, b a⟫ ^ 2) / 6) ∂(sphereMeasure (𝔼 6))
        = (7 * w - p * linkEnergy u) / 6 := by
      rw [integral_sub (integrable_finsetSum _ fun a _ => it a) (iex.div_const 6), htr,
        integral_div]
      have h2 : ∫ ξ, gradNormSq (homExt u) ξ * (p - ∑ a, ⟪u ξ, b a⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
          = p * linkEnergy u - w := by
        rw [hw, linkEnergy, ← integral_const_mul,
          ← integral_sub (ie.const_mul _) iexx]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
      rw [h2]; ring
    rw [← h1]
    exact integral_mono ((integrable_finsetSum _ fun a _ => it a).sub (iex.div_const 6)) ih
      fun ξ => projection_trace_le hp hu hb ξ.2
  have hsq : ((7 * w - p * linkEnergy u) / 6) ^ 2 ≤ (∫ ξ, h ξ ∂(sphereMeasure (𝔼 6))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hint 2
  have iS := integrable_sphere_of_continuous 6 _ hS
  constructor
  · refine hsq.trans ((sq_integral_le_of_sq_le ih iS (integrable_sphere_of_continuous 6 _ hφc)
      (fun ξ => stressNormSq_nonneg hu ξ.2) hφ0 fun ξ => (hhsq ξ).le).trans (le_of_eq ?_))
    rw [stressMass, hC]
    congr 1
    simp only [hφ]
    rw [integral_sub (integrable_const _)
      ((integrable_sphere_of_continuous 6 _ hx).const_mul _), integral_const_mul]
    simp
  · have he0 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ gradNormSq (homExt u) ξ := fun ξ =>
      gradNormSq_nonneg _ _
    have ir : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        stressNormSq u ξ / gradNormSq (homExt u) ξ) (sphereMeasure (𝔼 6)) := by
      refine ((integrable_gramNormSq_div (d := 6) hu.contDiffOn).sub
        ((integrable_sphere_of_continuous 6 _ he).div_const 6)).congr
        (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [Pi.sub_apply, stressNormSq, gramNormSq]
      rcases eq_or_ne (gradNormSq (homExt u) (ξ : 𝔼 6)) 0 with h0 | h0
      · simp [h0]
      · field_simp
    refine hsq.trans ((sq_integral_le_of_sq_le ih ir
      (integrable_sphere_of_continuous 6 _ (he.mul hφc))
      (fun ξ => div_nonneg (stressNormSq_nonneg hu ξ.2) (he0 ξ))
      (fun ξ => mul_nonneg (he0 ξ) (hφ0 ξ)) fun ξ => ?_).trans (le_of_eq ?_))
    · rw [hhsq]
      rcases eq_or_ne (gradNormSq (homExt u) (ξ : 𝔼 6)) 0 with h0 | h0
      · -- at a critical point `S' = 0`
        have h1 : stressNormSq u ξ ≤ 0 := by
          have h2 := gramNormSq_le (d := 6) u ξ
          rw [h0] at h2
          change gramNormSq u (ξ : 𝔼 6) - gradNormSq (homExt u) ξ ^ 2 / 6 ≤ 0
          rw [h0]; linarith
        rw [le_antisymm h1 (stressNormSq_nonneg hu ξ.2)]; simp
      · refine le_of_eq ?_
        simp only [Pi.mul_apply]
        field_simp
    · rw [stressRatio]
      congr 1
      rw [hw, linkEnergy, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (ie.const_mul _) (iexx.const_mul _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        simp only [hφ, Pi.mul_apply]; ring)

/-- **(E.A6)** for a target projection of rank `p = 1, 2` with `7 T > p`, for every `k ≥ 6`. Here
`C = ∫ x`, `T = ∫ |∇u|² x / E`, `x = ∑_a (u · b_a)²`; for `k = 6` this is equation (12) of
Part III. -/
theorem projection_inequality (hk : 6 ≤ k) (hu : IsStableLink 6 k u) (hE : 6 ≤ linkEnergy u)
    {p : ℕ} (hp : p = 1 ∨ p = 2) {b : Fin p → 𝔼 k} (hb : Orthonormal ℝ b) {C T : ℝ}
    (hC : C = ∫ ξ, ∑ a, ⟪u ξ, b a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hT : T = (∫ ξ, gradNormSq (homExt u) ξ * ∑ a, ⟪u ξ, b a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      / linkEnergy u) (hpT : p < 7 * T) :
    0 < (p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * C ∧
      ((7 * T - p) / 6) ^ 2
        * (0.794 * linkEnergy u / ((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * C)
          + 3.08 / ((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * T)) ≤ 1 := by
  have hs := hu.toIsSmoothLink
  set E := linkEnergy u with hEdef
  have hE0 : 0 < E := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = ∫ ξ, gradNormSq (homExt u) ξ * ∑ a, ⟪u ξ, b a⟫ ^ 2
    ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  have hwT : w = T * E := by rw [hT, ← hw]; field_simp
  have hC0 : 0 ≤ C := by rw [hC]; exact integral_nonneg fun ξ => by positivity
  -- `T ≤ p / 2`
  have hT2 : T ≤ p / 2 := by
    have he := continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hs.contDiffOn)
    have h1 : w = ∑ a, ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b a⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      rw [hw]; simp only [Finset.mul_sum]
      exact integral_finsetSum _ fun a _ =>
        integrable_sphere_of_continuous 6 _
          (he.mul ((continuous_inner_const hs.contDiffOn (b a)).pow 2))
    have h2 : w ≤ p * (E / 2) := by
      rw [h1]
      refine (Finset.sum_le_card_nsmul Finset.univ _ (E / 2) fun a _ => ?_).trans (by simp)
      have := two_mul_projection_energy_le hs hu.harmonic (hb.norm_eq_one a)
      linarith
    rw [hwT] at h2
    have h3 : T * E ≤ p / 2 * E := by linarith
    exact le_of_mul_le_mul_right h3 hE0
  have hpos : 0 < (7 * T - p) / 6 := by linarith
  obtain ⟨hZ, hU⟩ := projection_mass_bounds hp hs hu.harmonic hb hC hw
    (by rw [hwT]; nlinarith)
  have hN : (7 * w - p * linkEnergy u) / 6 = E * ((7 * T - p) / 6) := by rw [hwT]; ring
  rw [hN, mul_pow] at hZ hU
  have hU2 : ((p : ℝ) - p ^ 2 / 6) * linkEnergy u - (7 - 2 * p) / 6 * w
      = E * ((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * T) := by rw [hwT]; ring
  rw [hU2] at hU
  have hZ0 : 0 ≤ stressMass u := integral_nonneg fun ξ => stressNormSq_nonneg hs ξ.2
  have hrow := (strain_inequality hk hu).2
  have hj : (0 : ℝ) ≤ (k : ℝ) - 6 := by
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine projection_scalar hj hE (by positivity) ?_ ?_ hZ0 (sq_linkEnergy_le hs.contDiffOn) hZ hU
    hrow
  · rcases hp with rfl | rfl <;> push_cast at hT2 ⊢ <;> linarith
  · rcases hp with rfl | rfl <;> push_cast at hT2 ⊢ <;> linarith

end HarmonicMap
