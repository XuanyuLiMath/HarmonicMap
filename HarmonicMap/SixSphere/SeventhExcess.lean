module

public import HarmonicMap.SixSphere.ColumnFormula
public import HarmonicMap.SixSphere.LinearHeight

/-!
# The excess of an omitted column with a retained square

`main.tex` lines 2424–2435. The column formula (E.8)–(E.9) for a unit target vector `b`
perpendicular to the range of the first harmonic, with `λ = 4/3`, where the square containing `u ·
N ξ` is bounded below with an arbitrary weight `z`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The lower bound for an omitted column with `λ = 4/3`, valid for any continuous
weight `z` on the sphere. -/
theorem seventh_excess_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6)
    (χ₀ : ℝ) {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0) {S : ℝ}
    (hS : S = ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2)
    (hNa : ∀ v : 𝔼 6, ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 → 4 * ‖N v‖ ^ 2 ≤ 0.13 ^ 2) {z : (𝔼 6) → ℝ}
    (hz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => z ξ) :
    5 / 3 * (∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
          ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2) ∂(sphereMeasure (𝔼 6)))
      + 12 * (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ) ∂(sphereMeasure (𝔼 6)))
      + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13)
          * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      - 12.5 * ⟪w₀, b⟫
          * (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂(sphereMeasure (𝔼 6)))
    ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
        - scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) := by
  have h1 := column_excess_ge hu hharm N w₀ a χ₀ hb hNb (lam := 4 / 3) (r' := 23 / 4)
    (b' := 5 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS
  obtain ⟨hg, h2⟩ := integral_gradNormSq_linear_mul_height hu hharm a χ₀ b
  -- continuity
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) :=
    cu.inner continuous_const
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cχ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ + ⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_const.add cf
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have cNw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪N ξ, w₀⟫ : ℝ) := cN.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cC : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => columnField u N w₀ a χ₀ (ξ : 𝔼 6) := by
    simp only [columnField]
    exact (cN.add continuous_const).sub (cχ.smul cu)
  have ccol : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ : ℝ) :=
    cu.inner cC
  -- the pointwise core inequality
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      5 / 3 * (⟪u ξ, b⟫ ^ 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
            + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
        + ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)
        + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2)
        + 12 * (⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ))
        + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * ⟪u ξ, b⟫ ^ 2
      ≤ ⟪u ξ, b⟫ ^ 2 * (5 / 3 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ)
            + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫
            - (6.25 + 36 / (6.25 + 23 / 4)) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - 23 / 4 * S
            + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
            + (6.25 + 23 / 4)
              * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2) := by
    intro ξ
    have hξ : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have huξ : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    have huu : (⟪u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, huξ]; norm_num
    have e1 : ‖a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)‖ ^ 2 = ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, hξ, real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) a,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    -- `2 ⟨u, N(a - f ξ)⟩ ≤ 0.13`
    have hNaξ : 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫ ≤ 0.13 := by
      have h5 := real_inner_le_norm (u ξ) (N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)))
      rw [huξ, one_mul] at h5
      have h6 := hNa (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))
        (by rw [e1]; nlinarith [sq_nonneg (⟪(ξ : 𝔼 6), a⟫ : ℝ)])
      have hNn : ‖N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))‖ ≤ 0.065 := by
        nlinarith [h6, sq_nonneg (‖N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))‖ - 0.065)]
      linarith [h5, hNn]
    -- the expansion of the retained square
    have sm : ∀ (c : ℝ) (x : 𝔼 k), ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := fun c x => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hwu : (⟪N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ, u ξ⟫ : ℝ)
        = ⟪u ξ, N ξ⟫ + 6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4) := by
      rw [inner_add_left, real_inner_smul_left, huu, mul_one, real_inner_comm (N ξ) (u ξ)]
    have hexp : ‖(2 * ⟪u ξ, b⟫) • (N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ)
          - z ξ • u ξ‖ ^ 2
        = 4 * ⟪u ξ, b⟫ ^ 2 * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2
          - 4 * ⟪u ξ, b⟫ * z ξ * (⟪u ξ, N ξ⟫ + 6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4))
          + z ξ ^ 2 := by
      rw [norm_sub_sq_real, sm (2 * ⟪u ξ, b⟫), sm (z ξ), huξ, real_inner_smul_left,
        real_inner_smul_right, hwu]
      ring
    have hpos3 : 0 ≤ 4 * ⟪u ξ, b⟫ ^ 2
          * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2
        - 4 * ⟪u ξ, b⟫ * z ξ * (⟪u ξ, N ξ⟫ + 6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4))
        + z ξ ^ 2 := by rw [← hexp]; positivity
    have hfy : (0 : ℝ) ≤ 2 / 3 * ⟪(ξ : 𝔼 6), a⟫ ^ 2 * ⟪u ξ, b⟫ ^ 2 := by positivity
    have hNay : (0 : ℝ)
        ≤ (0.13 - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫) * ⟪u ξ, b⟫ ^ 2 :=
      mul_nonneg (by linarith [hNaξ]) (sq_nonneg _)
    nlinarith [hfy, hNay, hpos3]
  -- turn the pointwise inequality into the integral bound against the column term
  have hcol : ∀ ξ : sphere (0 : 𝔼 6) 1,
      5 / 3 * (⟪u ξ, b⟫ ^ 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
            + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
        + ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)
        + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2)
        + 12 * (⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ))
        + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * ⟪u ξ, b⟫ ^ 2
        - 12.5 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ ⟪u ξ, b⟫ ^ 2 * (5 / 3 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ)
            + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫
            - (6.25 + 36 / (6.25 + 23 / 4)) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - 23 / 4 * S
            + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
            + (6.25 + 23 / 4)
              * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2)
        - 2 * 6.25 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) := fun ξ => by
    have := hpt ξ; nlinarith [this]
  -- integrability of the common pieces
  have igrad : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq
      (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ) (sphereMeasure (𝔼 6)) := by
    have := integrable_sphere_of_continuous 6 (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ)
      ((continuousOn_gradNormSq hg).comp_continuous continuous_subtype_val fun ξ =>
        ne_of_mem_sphere ξ.2 one_ne_zero)
    exact this
  have iY2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.pow 2)
  have it0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 5 / 3 * (⟪u (ξ : 𝔼 6), b⟫ ^ 2
      * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
        + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))) (sphereMeasure (𝔼 6)) :=
    (integrable_sphere_of_continuous 6 _
      ((cy.pow 2).mul (((cχ.pow 2).mul ce).add (continuous_const.sub (cf.pow 2))))).const_mul _
  have it2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) ^ 2
      * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cy.pow 2).mul
      (((continuous_const.mul cNw).sub ((continuous_const.mul cχ).mul cf)).sub
        (continuous_const.mul (cχ.pow 2))))
  have it3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u (ξ : 𝔼 6), b⟫ * z ξ) - 3 * z ξ ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (((continuous_const.mul cχ).mul (cy.mul hz)).sub (continuous_const.mul (hz.pow 2)))
  have it4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      12 * ((⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) * (⟪u (ξ : 𝔼 6), b⟫ * z ξ))) (sphereMeasure (𝔼 6)) :=
    (integrable_sphere_of_continuous 6 _ (cp.mul (cy.mul hz))).const_mul _
  have it5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * ⟪u (ξ : 𝔼 6), b⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := iY2.const_mul _
  have itcol : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      12.5 * ⟪w₀, b⟫ * (⟪u (ξ : 𝔼 6), b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫))
      (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ (cy.mul ccol)).const_mul _
  -- `∫ Icomb = F7_LHS`
  have i0_2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (5 / 3 * (⟪u (ξ : 𝔼 6), b⟫ ^ 2
      * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      + ⟪u (ξ : 𝔼 6), b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)) (sphereMeasure (𝔼 6)) := it0.add it2
  have i0_23 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ((5 / 3 * (⟪u (ξ : 𝔼 6), b⟫ ^ 2
      * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      + ⟪u (ξ : 𝔼 6), b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2))
      + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u (ξ : 𝔼 6), b⟫ * z ξ) - 3 * z ξ ^ 2))
      (sphereMeasure (𝔼 6)) := i0_2.add it3
  have i0_234 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (((5 / 3 * (⟪u (ξ : 𝔼 6), b⟫ ^ 2
      * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      + ⟪u (ξ : 𝔼 6), b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2))
      + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u (ξ : 𝔼 6), b⟫ * z ξ) - 3 * z ξ ^ 2))
      + 12 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (⟪u (ξ : 𝔼 6), b⟫ * z ξ)))
      (sphereMeasure (𝔼 6)) := i0_23.add it4
  have iM : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ((((5 / 3 * (⟪u (ξ : 𝔼 6), b⟫ ^ 2
      * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      + ⟪u (ξ : 𝔼 6), b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2))
      + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u (ξ : 𝔼 6), b⟫ * z ξ) - 3 * z ξ ^ 2))
      + 12 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (⟪u (ξ : 𝔼 6), b⟫ * z ξ)))
      + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * ⟪u (ξ : 𝔼 6), b⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := i0_234.add it5
  have hcombine : (∫ ξ, (((((5 / 3 * (⟪u ξ, b⟫ ^ 2
          * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
            + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
        + ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2))
        + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2))
        + 12 * (⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ)))
        + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * ⟪u ξ, b⟫ ^ 2)
        - 12.5 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
        ∂(sphereMeasure (𝔼 6)))
      = 5 / 3 * (∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
            ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2) ∂(sphereMeasure (𝔼 6)))
        + 12 * (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ) ∂(sphereMeasure (𝔼 6)))
        + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13)
            * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 12.5 * ⟪w₀, b⟫
            * (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂(sphereMeasure (𝔼 6))) := by
    rw [integral_sub iM itcol, integral_add i0_234 it5, integral_add i0_23 it4,
      integral_add i0_2 it3, integral_add it0 it2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, ← h2]
  rw [← hcombine]
  have cNa : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫ : ℝ) :=
    cu.inner (N.continuous.comp (continuous_const.sub (cf.smul continuous_subtype_val)))
  have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2 :=
    (cN.add (((continuous_const.mul cχ).div_const _).smul cu)).norm.pow 2
  have cBracket : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (5 / 3 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ)
        + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
        - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫
        - (6.25 + 36 / (6.25 + 23 / 4)) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - 23 / 4 * S
        + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
        + (6.25 + 23 / 4) * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2) :=
    (((((((continuous_const.mul ((cχ.pow 2).mul ce)).add
      (continuous_const.sub (cf.pow 2))).sub ((continuous_const.mul cχ).mul cf)).sub
      (continuous_const.mul cNa)).sub (continuous_const.mul (cχ.pow 2))).sub continuous_const).add
      (continuous_const.mul cNw)).add continuous_const |>.add (continuous_const.mul cW)
  have cCE : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪u ξ, b⟫ ^ 2 * (5 / 3 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ)
          + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫
          - (6.25 + 36 / (6.25 + 23 / 4)) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - 23 / 4 * S
          + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
          + (6.25 + 23 / 4) * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + 23 / 4)) • u ξ‖ ^ 2)
        - 2 * 6.25 * ⟪w₀, b⟫ * (⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫) :=
    ((cy.pow 2).mul cBracket).sub (continuous_const.mul (cy.mul ccol))
  exact le_trans
    (integral_mono (iM.sub itcol) (integrable_sphere_of_continuous 6 _ cCE) hcol) h1

end

end HarmonicMap
