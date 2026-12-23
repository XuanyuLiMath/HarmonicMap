module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Link.TensorField
public import HarmonicMap.SixSphere.StrainScalar

/-!
# II.A.2: the strain inequality

`main.tex` lines 2714–2829 and II.1.1, equation (E.2). **Shared with Part III:** `k ≥ 6` is allowed.
Part III (chapter 1, lines 4482–4511) uses three statements of this file:

* `derivative_estimate`: (E.A5), `b |∇u|² N + 2 Q : C ≥ A(q) |∇|∇u|²|²`, for constants `a, b` that
  satisfy the scalar inequality `D₀ A ≤ 1`;
* `strain_trace_inequality`: equation (8), for any `a, b ≥ 0` with (E.A5), and with the `k - 6`
  extra target dimensions;
* `strain_inequality_six`: equation (7), the case `k = 6` of `strain_inequality`.

The test fields are `(a √(e + ε) P - Q / √(e + ε)) b` with `e = |∇u|²` and `ε > 0`: the field of the
paper (`ε = 0`) is not smooth where `∇u = 0`. The density is at most its limit plus `ε` times an
integrable function, so `ε → 0` needs no limit theorem.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- **(E.A5)** (`main.tex` lines 2769–2818): `A(q) |∇e|² ≤ b e N + 2 Q : C` on `S⁶`, with
`e = |∇u|²`, `N = |∇du|²`, `q = tr Q² / e²` and `A(q) = 3a²/2 - a/2 + q/4`. `hab` is the inequality
`D₀ A ≤ 1` for six numbers; it holds for the two pairs of the paper by `strain_scalar_row₁` and
`strain_scalar_row₂`. -/
theorem derivative_estimate {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {a b : ℝ}
    (hb : 0 < b)
    (hab : ∀ s : Fin 6 → ℝ, (∀ i, 0 ≤ s i) → ∑ i, s i = 1 → ∀ x, (∀ i, s i ≤ x) →
      (∃ i, s i = x) → 4 * (1 / 2 * ∑ i, s i / (b + 2 * s i) + 1 / 3 * (x / (b + 2 * x)))
        * (3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4) ≤ 1)
    (hA : 0 ≤ 3 * a ^ 2 / 2 - a / 2)
    {ξ : EuclideanSpace ℝ (Fin 7)} (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :
    (3 * a ^ 2 / 2 - a / 2 + gramNormSq u ξ / (4 * gradNormSq (homExt u) ξ ^ 2))
        * gradNormSq (homExt (gradNormSq (homExt u))) ξ
      ≤ b * gradNormSq (homExt u) ξ * hessianNormSq u ξ + 2 * hessianGram u ξ := by
  obtain ⟨Z, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_hessian_frame hu hharm hξ
  set e := gradNormSq (homExt u) ξ with he
  have he0 : 0 ≤ e := by rw [← h4]; positivity
  rcases he0.eq_or_lt with h0 | hpos
  · have hZ0 : ∀ i, Z i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 (h4.trans h0.symm) i
        (Finset.mem_univ i)
      simpa using this
    rw [← h8, ← h7, ← h6, ← h0]
    simp [hZ0]
  · set s : Fin 6 → ℝ := fun i => ‖Z i‖ ^ 2 / e with hs
    have hZs : ∀ i, ‖Z i‖ ^ 2 = e * s i := fun i => by simp only [hs]; field_simp
    have hs0 : ∀ i, 0 ≤ s i := fun i => by simp only [hs]; positivity
    have hs1 : ∑ i, s i = 1 := by
      simp only [hs]; rw [← Finset.sum_div, h4]; exact div_self hpos.ne'
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ s ⟨0, Finset.mem_univ _⟩
    have hmax : ∀ i, s i ≤ s i₀ := fun i => hi₀ i (Finset.mem_univ i)
    have hscal := hab s hs0 hs1 (s i₀) hmax ⟨i₀, rfl⟩
    have hfrac : ∀ i, ‖Z i‖ ^ 2 / (b * e + 2 * ‖Z i‖ ^ 2) = s i / (b + 2 * s i) := by
      intro i
      have hne : b + 2 * s i ≠ 0 := by have := hs0 i; positivity
      rw [hZs i, show b * e + 2 * (e * s i) = e * (b + 2 * s i) by ring]
      exact mul_div_mul_left _ _ hpos.ne'
    have hmono : ∀ i, ‖Z i‖ ^ 2 / (b * e + 2 * ‖Z i‖ ^ 2) ≤ s i₀ / (b + 2 * s i₀) := by
      intro i
      have h1 := hs0 i; have h2 := hs0 i₀; have h3 := hmax i
      rw [hfrac, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcs := sum_sq_inner_traceFree_le (by norm_num : 2 ≤ 6) h1 h2 h3
      (p := b * e) (r := 2) (by positivity) (by norm_num) hmono
    simp only [hfrac] at hcs
    rw [h6, h7] at hcs
    have hq : gramNormSq u ξ / (4 * e ^ 2) = (∑ i, s i ^ 2) / 4 := by
      rw [← h5]
      have : ∑ i, (‖Z i‖ ^ 2) ^ 2 = e ^ 2 * ∑ i, s i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hZs i]; ring
      rw [this]; field_simp
    rw [hq, ← h8]
    set S := ∑ j, (∑ i, ⟪Z i, B i j⟫) ^ 2 with hS
    set R := b * e * hessianNormSq u ξ + 2 * hessianGram u ξ with hR
    set D := 1 / 2 * ∑ i, s i / (b + 2 * s i) + 1 / 3 * (s i₀ / (b + 2 * s i₀)) with hD
    have hR0 : 0 ≤ R := by
      have := hessianNormSq_nonneg hu hharm hξ
      have := hessianGram_nonneg hu hharm hξ
      positivity
    have hAq : 0 ≤ 3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4 := by positivity
    have hcs' : S ≤ D * R := by
      refine hcs.trans (le_of_eq ?_)
      rw [hD]; norm_num
    calc (3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4) * (4 * S)
        ≤ (3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4) * (4 * (D * R)) := by gcongr
      _ = 4 * D * (3 * a ^ 2 / 2 - a / 2 + (∑ i, s i ^ 2) / 4) * R := by ring
      _ ≤ 1 * R := by gcongr
      _ = R := one_mul R

/-- The chain rule for two functions of the same scalar function. -/
theorem gradInner_comp_comp {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {φ χ : ℝ → ℝ} {G : E' → ℝ} {x : E'} (hG : DifferentiableAt ℝ G x)
    (hφ : DifferentiableAt ℝ φ (G x)) (hχ : DifferentiableAt ℝ χ (G x)) :
    gradInner (fun y => φ (G y)) (fun y => χ (G y)) x
      = deriv φ (G x) * deriv χ (G x) * gradNormSq G x := by
  have h1 : fderiv ℝ (fun y => φ (G y)) x = deriv φ (G x) • fderiv ℝ G x :=
    (hφ.hasDerivAt.comp_hasFDerivAt x hG.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => χ (G y)) x = deriv χ (G x) • fderiv ℝ G x :=
    (hχ.hasDerivAt.comp_hasFDerivAt x hG.hasFDerivAt).fderiv
  simp only [gradInner, gradNormSq, h1, h2, smul_apply, smul_eq_mul, Finset.mul_sum,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `tr Q² / |∇u|²` is integrable: it is measurable and at most `|∇u|²`. -/
theorem integrable_gramNormSq_div {u : (𝔼 d) → 𝔼 k} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gramNormSq u ξ / gradNormSq (homExt u) ξ)
      (sphereMeasure (𝔼 d)) := by
  have hc : ∀ {φ : (𝔼 d) → ℝ}, ContinuousOn φ {0}ᶜ →
      Continuous fun ξ : sphere (0 : 𝔼 d) 1 => φ ξ := fun hφ =>
    hφ.comp_continuous continuous_subtype_val fun ξ => by
      simpa using ne_zero_of_mem_unit_sphere ξ
  have h1 := hc (continuousOn_gramNormSq hu)
  have h2 := hc (continuousOn_gradNormSq hu)
  refine (integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hu)).mono'
    (h1.measurable.div h2.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have he := gradNormSq_nonneg (homExt u) (ξ : 𝔼 d)
  rw [Real.norm_of_nonneg (div_nonneg (gramNormSq_nonneg u ξ) he)]
  rcases he.eq_or_lt with h | h
  · rw [← h, div_zero]
  · rw [div_le_iff₀ h, ← sq]
    exact gramNormSq_le u ξ

/-- The regularized weights `a √(e + ε)` and `1 / √(e + ε)`: they are smooth, and their gradients on
the sphere are multiples of `∇e`. -/
theorem strainWeight_spec {u : (𝔼 d) → 𝔼 k} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (a : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (homExt fun ζ => a * √(gradNormSq (homExt u) ζ + ε)) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (homExt fun ζ => (√(gradNormSq (homExt u) ζ + ε))⁻¹) {0}ᶜ ∧
    ∀ ξ ∈ sphere (0 : 𝔼 d) 1,
      gradNormSq (homExt fun ζ => a * √(gradNormSq (homExt u) ζ + ε)) ξ
        = a ^ 2 * gradNormSq (homExt (gradNormSq (homExt u))) ξ
          / (4 * (gradNormSq (homExt u) ξ + ε)) ∧
      gradNormSq (homExt fun ζ => (√(gradNormSq (homExt u) ζ + ε))⁻¹) ξ
        = gradNormSq (homExt (gradNormSq (homExt u))) ξ
          / (4 * (gradNormSq (homExt u) ξ + ε) ^ 3) ∧
      gradInner (homExt fun ζ => a * √(gradNormSq (homExt u) ζ + ε))
          (homExt fun ζ => (√(gradNormSq (homExt u) ζ + ε))⁻¹) ξ
        = -(a * gradNormSq (homExt (gradNormSq (homExt u))) ξ
          / (4 * (gradNormSq (homExt u) ξ + ε) ^ 2)) ∧
      gradInner (homExt fun ζ => a * √(gradNormSq (homExt u) ζ + ε))
          (homExt (gradNormSq (homExt u))) ξ
        = a * gradNormSq (homExt (gradNormSq (homExt u))) ξ
          / (2 * √(gradNormSq (homExt u) ξ + ε)) := by
  have hee : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu isOpen_compl_singleton)
  have hpos : ∀ x, 0 < homExt (gradNormSq (homExt u)) x + ε := fun x => by
    have : 0 ≤ homExt (gradNormSq (homExt u)) x := by simp only [homExt, gradNormSq]; positivity
    linarith
  have h1 : ContDiffOn ℝ ∞ (fun x => √(homExt (gradNormSq (homExt u)) x + ε)) {0}ᶜ :=
    (hee.add contDiffOn_const).sqrt fun x _ => (hpos x).ne'
  have hsq : ∀ x, √(homExt (gradNormSq (homExt u)) x + ε) ≠ 0 := fun x =>
    (Real.sqrt_pos.2 (hpos x)).ne'
  refine ⟨contDiffOn_const.mul h1, h1.inv fun x _ => hsq x, fun ξ hξ => ?_⟩
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hval : homExt (gradNormSq (homExt u)) ξ = gradNormSq (homExt u) ξ := by simp [homExt, hξn]
  have hG : DifferentiableAt ℝ (homExt (gradNormSq (homExt u))) ξ :=
    (hee.contDiffAt (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
  set e := gradNormSq (homExt u) ξ with he
  have hw : 0 < e + ε := hval ▸ hpos ξ
  have hs : 0 < √(e + ε) := Real.sqrt_pos.2 hw
  have hss : √(e + ε) ^ 2 = e + ε := Real.sq_sqrt hw.le
  have d1 : HasDerivAt (fun t => a * √(t + ε)) (a * (1 / (2 * √(e + ε)))) e :=
    (((hasDerivAt_id e).add_const ε).sqrt hw.ne').const_mul a
  have d2 : HasDerivAt (fun t => (√(t + ε))⁻¹) (-(1 / (2 * √(e + ε))) / √(e + ε) ^ 2) e :=
    (((hasDerivAt_id e).add_const ε).sqrt hw.ne').inv hs.ne'
  have d1' := d1; have d2' := d2
  rw [← hval] at d1' d2'
  have r1 := gradInner_comp_comp hG d1'.differentiableAt d1'.differentiableAt
  have r2 := gradInner_comp_comp hG d2'.differentiableAt d2'.differentiableAt
  have r3 := gradInner_comp_comp hG d1'.differentiableAt d2'.differentiableAt
  have r4 := gradInner_comp_comp hG d1'.differentiableAt (differentiableAt_id (𝕜 := ℝ))
  simp only [hval, d1.deriv, d2.deriv, deriv_id, id] at r1 r2 r3 r4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← gradInner_self]; refine r1.trans ?_
    rw [show 4 * (e + ε) = 4 * √(e + ε) ^ 2 by rw [hss]]; field_simp; ring
  · rw [← gradInner_self]; refine r2.trans ?_
    rw [show 4 * (e + ε) ^ 3 = 4 * (√(e + ε) ^ 2) ^ 3 by rw [hss]]; field_simp; ring
  · refine r3.trans ?_
    rw [show 4 * (e + ε) ^ 2 = 4 * (√(e + ε) ^ 2) ^ 2 by rw [hss]]; field_simp; ring
  · refine r4.trans ?_
    field_simp

/-- Bookkeeping: integrability and integral of the bound for a fixed `ε`. -/
private theorem integral_linearCombination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x
        + c₆ * (c₇ * f₄ x + c₈ + c₉)) μ ∧
      ∫ x, (c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x
        + c₆ * (c₇ * f₄ x + c₈ + c₉)) ∂μ
      = c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) - c₃ * (∫ x, f₃ x ∂μ) + c₄ * (∫ x, f₄ x ∂μ)
        + c₅ * (∫ x, f₅ x ∂μ) + c₆ * (c₇ * (∫ x, f₄ x ∂μ) + (c₈ + c₉)) := by
  have i1 : Integrable (fun x => c₁ * f₁ x) μ := h₁.const_mul c₁
  have i2 : Integrable (fun x => c₂ * f₂ x) μ := h₂.const_mul c₂
  have i3 : Integrable (fun x => c₃ * f₃ x) μ := h₃.const_mul c₃
  have i4 : Integrable (fun x => c₄ * f₄ x) μ := h₄.const_mul c₄
  have i5 : Integrable (fun x => c₅ * f₅ x) μ := h₅.const_mul c₅
  have i7 : Integrable (fun x => c₇ * f₄ x) μ := h₄.const_mul c₇
  have i8 : Integrable (fun x => c₇ * f₄ x + c₈) μ := i7.add (integrable_const c₈)
  have i9 : Integrable (fun x => c₇ * f₄ x + c₈ + c₉) μ := i8.add (integrable_const c₉)
  have i6 : Integrable (fun x => c₆ * (c₇ * f₄ x + c₈ + c₉)) μ := i9.const_mul c₆
  have j2 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ := i1.add i2
  have j3 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x) μ := j2.sub i3
  have j4 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x + c₄ * f₄ x) μ := j3.add i4
  have j5 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) μ :=
    j4.add i5
  refine ⟨j5.add i6, ?_⟩
  rw [integral_add j5 i6, integral_add j4 i5, integral_add j3 i4, integral_sub j2 i3,
    integral_add i1 i2, integral_const_mul c₆, integral_add i8 (integrable_const c₉),
    integral_add i7 (integrable_const c₈)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- **Equation (8) of Part III, for every `k ≥ 6`** (`main.tex` lines 2820–2829 and 932–943).
Stability for the test `T P`, `T = a |∇u| I - Q / |∇u|`, for constants `a, b ≥ 0` for which (E.A5)
holds along `u`. -/
theorem strain_trace_inequality (hk : 6 ≤ k) {u : (𝔼 6) → 𝔼 k} (hu : IsStableLink 6 k u) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      (3 * a ^ 2 / 2 - a / 2 + gramNormSq u ξ / (4 * gradNormSq (homExt u) ξ ^ 2))
          * gradNormSq (homExt (gradNormSq (homExt u))) ξ
        ≤ b * gradNormSq (homExt u) ξ * hessianNormSq u ξ + 2 * hessianGram u ξ) :
    0 ≤ ((6 * a ^ 2 - 2 * a) * (25 / 4) - 5 * b - 5 / 8 + (k - 6) * a ^ 2 * (25 / 12))
          * linkEnergy u
        + (2 * a - 4 * a ^ 2 + (1 - 4 * a) / 6 + 5 * b / 6 - (k - 6) * a ^ 2 * (11 / 36))
          * energySq u
        + (1 - 4 * a - b - (k - 6) * a ^ 2 * (5 / 6)) * stressMass u - 15 / 4 * stressRatio u := by
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hsm := hu.toIsSmoothLink
  have hc := hsm.contDiffOn
  -- integrals
  have ie : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hc)
  have ie2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _ ((continuousOn_gradNormSq hc).pow 2)
  have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gramNormSq u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gramNormSq hc)
  have iN : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => hessianNormSq u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_hessianNormSq hc)
  have ir := integrable_gramNormSq_div hc
  have hS : ∀ ξ, stressNormSq u ξ = gramNormSq u ξ - gradNormSq (homExt u) ξ ^ 2 / 6 := fun ξ => rfl
  have hZ : stressMass u = (∫ ξ, gramNormSq u ξ ∂(sphereMeasure (𝔼 6))) - energySq u / 6 := by
    simp only [stressMass, hS, energySq]
    rw [integral_sub iq (ie2.div_const 6), integral_div]
  have hU : stressRatio u
      = (∫ ξ, gramNormSq u ξ / gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - linkEnergy u / 6 := by
    simp only [stressRatio, hS, linkEnergy]
    rw [← integral_div, ← integral_sub ir (ie.div_const 6)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rcases eq_or_ne (gradNormSq (homExt u) ξ) 0 with h | h
    · simp [h]
    · field_simp
  have hN := integral_hessianNormSq hsm hu.harmonic
  -- the bound for each ε
  set P : ℝ := (2 * a ^ 2 + 2 * a - a ^ 2 * k) * energySq u
      + (1 - 4 * a) * (∫ ξ, gramNormSq u ξ ∂(sphereMeasure (𝔼 6)))
      - 15 / 4 * (∫ ξ, gramNormSq u ξ / gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
      + (a ^ 2 * k - 2 * a) * (25 / 4) * linkEnergy u
      + (b + 5 / 6 * a ^ 2 * (k - 6)) * (∫ ξ, hessianNormSq u ξ ∂(sphereMeasure (𝔼 6))) with hP
  set K : ℝ := 2 * a ^ 2 * linkEnergy u + (25 / 4 * a ^ 2 * k + 15 / 4) with hK
  have hbound : ∀ ε : ℝ, 0 < ε → 0 ≤ P + ε * K := by
    intro ε hε
    obtain ⟨hf, hψ, hgr⟩ := strainWeight_spec hc a hε
    set b' : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k) := EuclideanSpace.basisFun _ ℝ with hb'
    have hpos : 0 ≤ ∑ α, shiftedJacobiForm (hShift 6) u (tensorField u
        (fun ζ => a * √(gradNormSq (homExt u) ζ + ε))
        (fun ζ => (√(gradNormSq (homExt u) ζ + ε))⁻¹) (b' α)) :=
      Finset.sum_nonneg fun α _ => hu.stable _ (tensorField_isLinkVariation hsm hf hψ _)
    have hsh : hShift 6 = 25 / 4 := by norm_num [hShift]
    rw [hsh, sum_shiftedJacobiForm_tensorField hsm hu.harmonic (25 / 4) hf hψ b'] at hpos
    refine hpos.trans ?_
    obtain ⟨hint, hval⟩ := integral_linearCombination ie2 iq ir ie iN
      (2 * a ^ 2 + 2 * a - a ^ 2 * k) (1 - 4 * a) (15 / 4) ((a ^ 2 * k - 2 * a) * (25 / 4))
      (b + 5 / 6 * a ^ 2 * (k - 6)) ε (2 * a ^ 2) (25 / 4 * a ^ 2 * k) (15 / 4)
    have hrhs : P + ε * K = _ := hval.symm
    rw [hrhs]
    refine integral_mono (integrable_tensorDensity _ hc hf hψ) hint fun ξ => ?_
    obtain ⟨g1, g2, g3, g4⟩ := hgr ξ ξ.2
    have hkato := gradNormSq_energyDensity_le (by norm_num) hsm hu.harmonic ξ.2
    have h := strain_density_le (k := (k : ℝ)) ha hb hk' (e := gradNormSq (homExt u) ξ)
      (by unfold gradNormSq; positivity) hε (gramNormSq_nonneg u ξ) (gramNormSq_le u ξ)
      (by unfold gradNormSq; positivity) (hessianNormSq_nonneg hsm hu.harmonic ξ.2)
      (hessianGram_nonneg hsm hu.harmonic ξ.2) (hkato.trans (le_of_eq (by norm_num)))
      (hab ξ ξ.2)
    refine le_trans (le_of_eq ?_) h
    simp only [tensorDensity]
    rw [g1, g2, g3, g4]
    push_cast; ring
  have hP0 : 0 ≤ P := by
    by_contra hneg
    push Not at hneg
    have hK0 : 0 ≤ K := by
      have : 0 ≤ linkEnergy u := by
        simp only [linkEnergy]
        exact integral_nonneg fun ξ => by simp only [gradNormSq, Pi.zero_apply]; positivity
      simp only [hK]; positivity
    have h := hbound (-P / (2 * (K + 1))) (div_pos (by linarith) (by positivity))
    have h2 : -P / (2 * (K + 1)) * K ≤ -P / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hE : (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6))) = linkEnergy u := rfl
  have hE2 : (∫ ξ, gradNormSq (homExt u) ξ ^ 2 ∂(sphereMeasure (𝔼 6))) = energySq u := rfl
  rw [hE, hE2] at hN
  push_cast at hN
  have hq : (∫ ξ, gramNormSq u ξ ∂(sphereMeasure (𝔼 6))) = stressMass u + energySq u / 6 := by
    linarith
  have hqe : (∫ ξ, gramNormSq u ξ / gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
      = stressRatio u + linkEnergy u / 6 := by linarith
  rw [hP, hN, hq, hqe] at hP0
  linarith

/-- **(E.2).** Stability of a link `u : S⁶ → S^k`, `k ≥ 6`, for the tensor test `T P` with
`T = a |∇u| I - Q / |∇u|`, `a = 2/3` and `a = 7/15`. Here `j = k - 6`, `I₂ = ∫ |∇u|⁴`, `Z = ∫ |S'|²`
and `U = ∫ |S'|² / |∇u|²`. The proof contains the derivative estimate (E.A5), with two polynomial
inequalities on `[0, 1]`. -/
theorem strain_inequality {k : ℕ} (hk : 6 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u) :
    (7 / 27 + 11 / 81 * ((k : ℝ) - 6)) * energySq u
        + (20 / 9 + 10 / 27 * ((k : ℝ) - 6)) * stressMass u + 15 / 4 * stressRatio u
      ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u ∧
    362 / 375 * stressMass u + 15 / 4 * stressRatio u
        + ((k : ℝ) - 6) * (7 / 15) ^ 2 * (11 / 36 * energySq u + 5 / 6 * stressMass u)
      ≤ (243 / 200 + 25 / 12 * ((k : ℝ) - 6) * (7 / 15) ^ 2) * linkEnergy u := by
  have h1 := strain_trace_inequality hk hu (a := 2 / 3) (b := 5 / 9) (by norm_num) (by norm_num)
    fun ξ hξ => derivative_estimate hu.toIsSmoothLink hu.harmonic (by norm_num)
      strain_scalar_row₁ (by norm_num) hξ
  have h2 := strain_trace_inequality hk hu (a := 7 / 15) (b := 37 / 375) (by norm_num) (by norm_num)
    fun ξ hξ => derivative_estimate hu.toIsSmoothLink hu.harmonic (by norm_num)
      strain_scalar_row₂ (by norm_num) hξ
  constructor
  · linarith
  · linarith

/-- **Equation (7) of Part III**: the case `k = 6`, with the first row multiplied by `9/4`. -/
theorem strain_inequality_six
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)} (hu : IsStableLink 6 6 u) :
    7 / 12 * energySq u + 5 * stressMass u + 135 / 16 * stressRatio u
      ≤ 355 / 32 * linkEnergy u ∧
    362 / 375 * stressMass u + 15 / 4 * stressRatio u ≤ 243 / 200 * linkEnergy u := by
  obtain ⟨h1, h2⟩ := strain_inequality le_rfl hu
  norm_num at h1 h2
  constructor <;> linarith

end HarmonicMap
