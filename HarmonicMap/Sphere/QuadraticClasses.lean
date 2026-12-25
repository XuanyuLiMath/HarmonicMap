module

public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Sphere.SphereMul
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Analysis.BandOperator

/-!
# The centred quadratic spherical harmonics

A family of degree-two spherical harmonics `β i j` on `S⁶`, each a.e. equal to `ξ_i ξ_j - δ_ij/7`,
built from the raising map `sphereMul` applied to the first-degree classes. These are the test
functions of the cubic estimate (`main.tex` lines 3066–3094); their off-diagonal squared norm is
`1/63` and the diagonal classes have Gram matrix `(2/63) I - (2/441) J`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace BigOperators

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- There is a family of quadratic spherical harmonics `β i j ∈ H₂` with `β i j =ᵐ ξ_i ξ_j -
δ_ij/7`, with off-diagonal norm `1/63`, and whose diagonal Gram matrix is `2/63 I - (2/441) J`. -/
theorem exists_quadratic_classes (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) :
    ∃ β : Fin 7 → Fin 7 → 𝓛 6, (∀ i j, β i j ∈ sphericalHarmonic 6 2) ∧
      (∀ i j, β i j =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ - if i = j then 1 / 7 else 0) ∧
      (∀ i j, i ≠ j → ‖β i j‖ ^ 2 = 1 / 63) ∧
      ∀ c : Fin 7 → ℝ, ‖∑ j, c j • β j j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2 := by
  have hc : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) := fun i =>
    continuous_subtype_val.inner continuous_const
  have m1 : ∀ i, ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := fun i => by
    have h := sphere_inner_moment 6 (e i) (e i)
    rw [e.inner_eq_one] at h
    simp only [← pow_two] at h
    rw [h]; norm_num
  have m2 : ∀ i j, ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (1 + if i = j then 2 else 0) / 63 := fun i j => by
    have h := sphere_inner_sq_mul_inner_sq (d := 6) (e.norm_eq_one i) (e j)
    rw [e.norm_eq_one, e.inner_eq_ite] at h
    push_cast at h
    by_cases hij : i = j
    · rw [ite_eq_left hij]; rw [ite_eq_left hij.symm] at h; linarith
    · rw [ite_eq_right hij]; rw [ite_eq_right (Ne.symm hij)] at h; linarith
  -- The Gram integral of the centred quadratics.
  have gram : ∀ i j : Fin 7,
      ∫ ξ, (⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 1 / 7) * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7)
          ∂(sphereMeasure (𝔼 6))
        = (if i = j then 2 / 63 else 0) - 2 / 441 := by
    intro i j
    have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 := (hc i).pow 2
    have cB : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e j⟫ : ℝ) ^ 2 := (hc j).pow 2
    have hAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cA.mul cB)
    have hcA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 7 * (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cA)
    have hcB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 7 * (⟪(ξ : 𝔼 6), e j⟫ : ℝ) ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cB)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((cA.mul cB).sub (continuous_const.mul cA))
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
          - 1 / 7 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        (((cA.mul cB).sub (continuous_const.mul cA)).sub (continuous_const.mul cB))
    have hconst : ∫ _ξ : sphere (0 : 𝔼 6) 1, (1 / 49 : ℝ) ∂(sphereMeasure (𝔼 6)) = 1 / 49 := by
      rw [integral_const]; simp
    have hexp : (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 1 / 7) * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7))
        = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
          - 1 / 7 * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 1 / 7 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 + 1 / 49 := by
      funext ξ; ring
    rw [hexp, integral_add i1 (integrable_const _), integral_sub i2 hcB,
      integral_sub hAB hcA, integral_const_mul, integral_const_mul, hconst, m2 i j, m1 i, m1 j]
    split_ifs with hij <;> norm_num
  -- The constant class `𝟙 ∈ H₀`.
  obtain ⟨one, hone, honeae0⟩ :=
    exists_mem_of_harmonicPoly (d := 6) (MvPolynomial.isHomogeneous_one (Fin 7) ℝ) (by simp)
  have honeae : ⇑one =ᵐ[sphereMeasure (𝔼 6)] fun _ => (1 : ℝ) :=
    honeae0.trans (ae_of_all _ fun ξ => map_one (MvPolynomial.eval fun i => (ξ : 𝔼 6) i))
  -- Construction of each `β i j`.
  have hex : ∀ i j : Fin 7, ∃ p : 𝓛 6, p ∈ sphericalHarmonic 6 2 ∧
      ⇑p =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ - if i = j then 1 / 7 else 0 := by
    intro i j
    obtain ⟨ℓ, hℓmem, hℓae, -⟩ := exists_linear_mem (d := 6) (e j)
    obtain ⟨p, hp, q, hq, hpq, -⟩ := sphereMul_mem_of_succ (d := 6) (e.norm_eq_one i) 0 hℓmem
    obtain ⟨Q, hQhom, -, hQae⟩ := exists_harmonicPoly_of_mem hq
    obtain ⟨cc, hcc⟩ := evalPoly_homogeneous_zero_const 6 Q hQhom
    have hqc : ⇑q =ᵐ[sphereMeasure (𝔼 6)] fun _ => cc := hQae.trans (ae_of_all _ fun ξ => hcc ξ)
    have hsm : ⇑(sphereMul 6 (e i) ℓ) =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ := by
      filter_upwards [coeFn_sphereMul 6 (e i) ℓ, hℓae] with ξ h1 h2
      rw [h1, h2]
    have hones : ⟪one, sphereMul 6 (e i) ℓ⟫ = (if i = j then (1 : ℝ) / 7 else 0) := by
      rw [inner_eq_integral_of_aeeq _ _ honeae hsm]
      simp only [one_mul]
      rw [sphere_inner_moment 6 (e i) (e j), e.inner_eq_ite]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij]; norm_num
      · rw [ite_eq_right hij, ite_eq_right hij]; norm_num
    have honeq : ⟪one, q⟫ = cc := by
      rw [inner_eq_integral_of_aeeq _ _ honeae hqc]
      simp only [one_mul]
      rw [integral_const]; simp
    have honep : ⟪one, p⟫ = 0 :=
      (sphere_harmonicLadder (e.norm_eq_one i)).orthogonal 0 2 (by norm_num) one hone p hp
    have hcc_eq : cc = if i = j then (1 : ℝ) / 7 else 0 := by
      have hadd : ⟪one, sphereMul 6 (e i) ℓ⟫ = ⟪one, p⟫ + ⟪one, q⟫ := by
        rw [hpq, inner_add_right]
      rw [hones, honep, honeq] at hadd
      linarith [hadd]
    refine ⟨p, hp, ?_⟩
    have hpeq : (p : 𝓛 6) = sphereMul 6 (e i) ℓ - q := by rw [hpq]; abel
    rw [hpeq]
    filter_upwards [Lp.coeFn_sub (sphereMul 6 (e i) ℓ) q, hsm, hqc] with ξ h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2, hcc_eq]
  choose β hβmem hβae using hex
  -- Cleaned a.e. descriptions.
  have hdiag : ∀ i, ⇑(β i i) =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 - 1 / 7 := by
    intro i
    filter_upwards [hβae i i] with ξ h
    rw [h, ite_eq_left rfl]; ring
  have hoff : ∀ i j, i ≠ j → ⇑(β i j) =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) * ⟪(ξ : 𝔼 6), e j⟫ := by
    intro i j hij
    filter_upwards [hβae i j] with ξ h
    rw [h, ite_eq_right hij, sub_zero]
  refine ⟨β, hβmem, hβae, ?_, ?_⟩
  · intro i j hij
    calc ‖β i j‖ ^ 2 = ⟪β i j, β i j⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ ξ, (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫) * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)
          ∂(sphereMeasure (𝔼 6)) :=
        inner_eq_integral_of_aeeq _ _ (hoff i j hij) (hoff i j hij)
      _ = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      _ = 1 / 63 := by rw [m2 i j, ite_eq_right hij]; norm_num
  · intro c
    refine normSq_sum_gram_le (fun i j => ?_) c
    calc ⟪β i i, β j j⟫
        = ∫ ξ, (⟪(ξ : 𝔼 6), e i⟫ ^ 2 - 1 / 7) * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7)
          ∂(sphereMeasure (𝔼 6)) := inner_eq_integral_of_aeeq _ _ (hdiag i) (hdiag j)
      _ = (if i = j then 2 / 63 else 0) - 2 / 441 := gram i j

end HarmonicMap
