module

public import HarmonicMap.SixSphere.LinearHeight
public import HarmonicMap.SixSphere.EightScalar
public import HarmonicMap.SixSphere.InitialBounds

/-!
# One omitted column of the test (E.10)

`main.tex` lines 1289–1336: an orthonormal basis of the target adapted to a subspace, the test
function as a column field, and the lower bound for the energy of an omitted column.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- An orthonormal basis with `m` vectors perpendicular to a subspace `K` with
`m + dim K ≤ k + 1`. -/
theorem exists_basis_perp {m : ℕ} (K : Submodule ℝ (𝔼 k))
    (hm : m + Module.finrank ℝ K ≤ k + 1) :
    ∃ (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) (J : Finset (Fin (k + 1))), J.card = m ∧
      ∀ α ∈ J, b α ∈ Kᗮ := by
  classical
  have h1 : m ≤ Module.finrank ℝ Kᗮ := by
    have h := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    omega
  have hmk : m ≤ k + 1 := by omega
  let w : Fin m → 𝔼 k := fun i => (stdOrthonormalBasis ℝ Kᗮ (Fin.castLE h1 i) : 𝔼 k)
  have hw : Orthonormal ℝ w :=
    ((stdOrthonormalBasis ℝ Kᗮ).orthonormal.comp_linearIsometry Kᗮ.subtypeₗᵢ).comp _
      (Fin.castLE_injective h1)
  let v : Fin (k + 1) → 𝔼 k := fun α => if h : (α : ℕ) < m then w ⟨α, h⟩ else 0
  have hv : Orthonormal ℝ (({α | (α : ℕ) < m} : Set (Fin (k + 1))).domRestrict v) := by
    have h2 : ({α | (α : ℕ) < m} : Set (Fin (k + 1))).domRestrict v
        = w ∘ fun α : ({α | (α : ℕ) < m} : Set (Fin (k + 1))) =>
          ⟨((α : Fin (k + 1)) : ℕ), α.property⟩ := by
      funext ⟨α, hα⟩
      simp only [Set.domRestrict_apply, v, Function.comp_apply]
      exact dite_eq_left hα
    rw [h2]
    refine hw.comp _ fun α β hαβ => ?_
    simp only [Fin.mk.injEq] at hαβ
    exact Subtype.ext (Fin.ext hαβ)
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  refine ⟨b, Finset.univ.filter fun α => (α : ℕ) < m, ?_, fun α hα => ?_⟩
  · rw [Fin.card_filter_val_lt, min_eq_right hmk]
  · have hα' : (α : ℕ) < m := by simpa using hα
    rw [hb α hα']
    simp only [v, dite_eq_left hα']
    exact (stdOrthonormalBasis ℝ Kᗮ _).2

/-- The test function of the array is the column field with `N = V ∘ diag (a + p_i)`,
`w₀ = c ū / √s` and the linear function `ℓ V · ū`. -/
theorem testField_eq_columnField (u : (𝔼 6) → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6))
    (x : Fin 7 → ℝ) (T : TestCoeffs) :
    testField u e x T = columnField u
      ((normalizedHarmonic u).comp (sourceDiag e fun i => T.a + T.p i))
      ((T.c / √(firstHarmonicMass u)) • sphereAverage u)
      (T.ℓ • (normalizedHarmonic u).adjoint (sphereAverage u)) (T.χ₀ (sixScalars u x)) := by
  funext ξ
  rw [testField, columnField, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- One omitted column of the test (E.10) has at least the energy of its scalar part
(`main.tex` lines 1312–1336), in terms of `N = V / 2`, `w₀ = 1.55 ū / √s`, `a = Vᵗū`. Here `m`
bounds `|a|² / 2.16` and equals `B / s`. -/
theorem first_column_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6)
    {χ₀ X m σ : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0) (hwb : ⟪w₀, b⟫ = 0)
    (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hS : ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 = 1.75)
    (hNX : ∀ v, ‖N v‖ ^ 2 ≤ 0.25 * X * ‖v‖ ^ 2) (hX1 : X ≤ 2.6)
    (hNw : ∀ v, ⟪N v, w₀⟫ = 0.775 * ⟪v, a⟫ * σ) (hw : ‖w₀‖ ^ 2 = 1.55 ^ 2 * m)
    (ha : ‖a‖ ^ 2 ≤ 2.16 * m) (hm : 0 ≤ m) (hm1 : m < 0.117) (hχ : 0.99 + 5.6 * m ≤ χ₀)
    (hσ : 0 ≤ σ) (hσ1 : σ ^ 2 ≤ 1.3176) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ) := by
  have h1 := column_excess_ge hu hharm N w₀ a χ₀ hb hNb (lam := 1.1) (r' := 9 / 1.1 - 1)
    (b' := 1.9) (S := 1.75) (by norm_num) rfl (by norm_num) (by norm_num) hS.symm
  obtain ⟨hg, h2⟩ := integral_gradNormSq_linear_mul_height hu hharm a χ₀ b
  have h3 := linear_mul_height_gap hu a χ₀ hb0 hb1 hg
  rw [h2] at h3
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cχ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ + ⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_const.add cf
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N ξ := N.continuous.comp continuous_subtype_val
  have cNa : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)) :=
    N.continuous.comp (continuous_const.sub (cf.smul continuous_subtype_val))
  -- the integrand without the energy of `χ y`
  let R : sphere (0 : 𝔼 6) 1 → ℝ := fun ξ => ⟪u ξ, b⟫ ^ 2 *
    (-0.9 * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
      - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • ξ)⟫
      - (6.25 + 36 / (6.25 + (9 / 1.1 - 1))) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 - (9 / 1.1 - 1) * 1.75
      + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
      + (6.25 + (9 / 1.1 - 1)) * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)))
          • u ξ‖ ^ 2)
  have cR : Continuous R := by
    refine (cy.pow 2).mul ?_
    have k1 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 :=
      ((cN.add (((continuous_const.mul cχ).div_const _).smul cu)).norm.pow 2)
    exact ((((((continuous_const.mul (continuous_const.sub (cf.pow 2))).sub
      ((continuous_const.mul cχ).mul cf)).sub (continuous_const.mul (cu.inner cNa))).sub
      (continuous_const.mul (cχ.pow 2))).sub continuous_const).add
      (continuous_const.mul (cN.inner continuous_const))).add continuous_const |>.add
      (continuous_const.mul k1)
  have iR : Integrable R (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cR
  have iT : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    ((cy.pow 2).mul (((cχ.pow 2).mul ce).add (continuous_const.sub (cf.pow 2))))
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cχ.mul cy).pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cy.pow 2)
  have h4 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ 1.9 * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2
      - 32 / 21 * ‖a‖ ^ 2 * ⟪u ξ, b⟫ ^ 2) + R ξ := fun ξ => by
    have hξ : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have huξ : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    have e1 : ‖a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)‖ ^ 2 = ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, hξ, real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) a,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hG : 0 ≤ ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2 := e1 ▸ sq_nonneg _
    have hg1 : ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫ ^ 2
        ≤ 0.25 * X * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) := by
      have h5 := abs_real_inner_le_norm (u ξ) (N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)))
      rw [huξ, one_mul] at h5
      have h6 := hNX (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))
      rw [e1] at h6
      exact ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h5 2)).trans h6
    have h7 := first_column_scalar
      (K := 14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1)))) (f := ⟪(ξ : 𝔼 6), a⟫)
      (by norm_num) (by norm_num) hm hm1 hχ hG (by linarith) hX1 hg1 hσ hσ1
    have h8 : 0 ≤ (6.25 + (9 / 1.1 - 1)) * ‖N ξ
        + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have h9 := mul_nonneg (sq_nonneg (⟪u ξ, b⟫ : ℝ)) (add_nonneg h7 h8)
    simp only [R, hNw, hw]
    refine h9.trans_eq ?_
    generalize ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 = Z
    generalize (36 / (6.25 + (9 / 1.1 - 1)) : ℝ) = c
    ring
  have h5 : 0 ≤ ∫ ξ, (1.9 * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2
      - 32 / 21 * ‖a‖ ^ 2 * ⟪u ξ, b⟫ ^ 2) + R ξ) ∂(sphereMeasure (𝔼 6)) := integral_nonneg h4
  have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2) (sphereMeasure (𝔼 6)) := i1.const_mul _
  have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      32 / 21 * ‖a‖ ^ 2 * (⟪u ξ, b⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) := i2.const_mul _
  have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1.9 : ℝ) * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2
        - 32 / 21 * ‖a‖ ^ 2 * (⟪u ξ, b⟫ : ℝ) ^ 2)) (sphereMeasure (𝔼 6)) :=
    (j1.sub j2).const_mul _
  have j4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (1.9 : ℝ) * ((⟪u ξ, b⟫ : ℝ) ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      (sphereMeasure (𝔼 6)) := iT.const_mul _
  rw [integral_add j3 iR, integral_const_mul, integral_sub j1 j2, integral_const_mul,
    integral_const_mul] at h5
  have h6 : 0 ≤ ∫ ξ, (1.9 * (⟪u ξ, b⟫ ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
        + R ξ) ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_add j4 iR, integral_const_mul]
    linarith
  refine sub_nonneg.mp (h6.trans (le_trans (le_of_eq ?_) h1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [R, hwb]
  generalize ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 = Z
  generalize (36 / (6.25 + (9 / 1.1 - 1)) : ℝ) = c
  ring

end HarmonicMap
