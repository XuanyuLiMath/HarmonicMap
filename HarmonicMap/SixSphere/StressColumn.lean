module

public import HarmonicMap.SixSphere.StressFrame
public import HarmonicMap.SixSphere.OddGap

/-!
# II.5.1: the stress test with eight retained columns

`main.tex` lines 1930–2000. The stress test (E.10) has a diagonal correction `p_i`. The constant
`χ₀` of the test satisfies `χ₀ ≥ 0.99` (`stress_chi_ge`); the column multiplier has constant part at
least `1.3` (`stress_multiplier_ge`) and its even/odd quadratic form is nonnegative
(`stress_quadratic_nonneg`); hence each omitted column has at least the energy of its scalar part
(`stress_column_ge`), and the reduced trace `H^{[7]}` is nonnegative (`stressTest_trace_nonneg`).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The constant `χ₀` of the stress test is at least `0.99` (`main.tex` lines 2318–2321). Here
`ρ = √s`. -/
theorem stress_chi_ge {s B t ρ : ℝ} (hs : 0.9557 ≤ s) (hs1 : s + B ≤ 1) (hB : 0 ≤ B)
    (ht : 0 < t) (ht1 : t < 0.33) (hgap : 8 * (1 - B - s) ≤ t + 6 * B) (hρ : 0 < ρ)
    (hρs : ρ ^ 2 = s) :
    0.99 ≤ (13.64 * s + 67.8125 * B) / ((13.75 - 5 * t) * ρ) := by
  have hs0 : 0 < s := by linarith
  have hD : 0 < 13.75 - 5 * t := by linarith
  have h1 : ρ ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (ρ - 1), hρs]
  rw [le_div_iff₀ (mul_pos hD hρ)]
  have h2 : 0.99 * ((13.75 - 5 * t) * ρ) ≤ 0.99 * (13.75 - 5 * t) * ((1 + s) / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hD.le) (by norm_num)
  refine h2.trans ?_
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - s := ⟨_, rfl⟩
  obtain rfl : s = 1 - a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a ≤ 0.0443 := by linarith
  have ha3 : a ≤ t / 8 + 1.75 * B := by linarith
  nlinarith [mul_nonneg ht.le (by linarith : (0:ℝ) ≤ 0.0443 - a), ha3, hB, ht, ha0]

/-- The part of the column multiplier that is even in `ξ` is at least `1.3` (`main.tex` lines
1960–1986). -/
theorem stress_multiplier_ge {K χ f G A2 g S m : ℝ} (hK : 17.669 ≤ K) (hχ : 0.99 ≤ χ)
    (hG : 0 ≤ G) (hA : f ^ 2 + G = A2) (hA2 : A2 ≤ 1.95 * m) (hm1 : m ≤ 0.0036)
    (hg : g ^ 2 ≤ 0.6116 * G) (hS : S ≤ 2.19664) :
    1.3 ≤ K * χ ^ 2 + (K - 12) * f ^ 2 - 0.9 * G - 1.9 * (24 / 7) * A2 - 2 * g
      - (9 / 1.1 - 1) * S + 6.25 * (1.55 ^ 2 * m) := by
  have hmnn : 0 ≤ m := by nlinarith [hA, hG, sq_nonneg f, hA2]
  have hGle : G ≤ 0.00702 := by nlinarith [hA, sq_nonneg f, hA2, hm1]
  have hKχ : (17.669 : ℝ) * 0.99 ^ 2 ≤ K * χ ^ 2 :=
    mul_le_mul hK (by nlinarith [hχ]) (by norm_num) (by linarith)
  have hgsq : g ^ 2 ≤ (0.066 : ℝ) ^ 2 := by nlinarith [hg, hGle]
  have hgle : g ≤ 0.066 := le_trans (le_abs_self g) (abs_le_of_sq_le_sq hgsq (by norm_num))
  have hKf : 0 ≤ (K - 12) * f ^ 2 := mul_nonneg (by linarith) (sq_nonneg f)
  have hGA : G ≤ A2 := by nlinarith [hA, sq_nonneg f]
  nlinarith [hKχ, hgle, hKf, hGA, hA2, hmnn, hS, hm1, hG]

/-- The quadratic form in the even part `p` and odd part `q` of the omitted height stays nonnegative
(`main.tex` lines 1980–1986). -/
theorem stress_quadratic_nonneg {K χ f n p q : ℝ} (hK : 17.669 ≤ K) (hK1 : K ≤ 17.67)
    (hχ : 0.99 ≤ χ) (hf : f ^ 2 ≤ 0.00702) (hn : n ^ 2 ≤ 0.0053) :
    0 ≤ 1.3 * (p ^ 2 + q ^ 2) + 2 * p * q * ((2 * K - 12) * χ * f + 12.5 * n)
      + 19 * (χ * q + f * p) ^ 2 := by
  set Bf := (2 * K + 7) * χ * f + 12.5 * n with hBf
  have hχ0 : (0 : ℝ) ≤ χ := by linarith
  have hfab : |f| ≤ 0.0838 := abs_le_of_sq_le_sq (by nlinarith [hf]) (by norm_num)
  have hnab : |n| ≤ 0.0729 := abs_le_of_sq_le_sq (by nlinarith [hn]) (by norm_num)
  have h2Kχ : 0 ≤ (2 * K + 7) * χ := mul_nonneg (by linarith) hχ0
  have hBfab : |Bf| ≤ 4.47 * χ := by
    rw [hBf]
    calc |(2 * K + 7) * χ * f + 12.5 * n|
        ≤ |(2 * K + 7) * χ * f| + |12.5 * n| := abs_add_le _ _
      _ = (2 * K + 7) * χ * |f| + 12.5 * |n| := by
          simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 * K + 7 by linarith),
            abs_of_nonneg hχ0, abs_of_nonneg (show (0:ℝ) ≤ (12.5:ℝ) by norm_num)]
      _ ≤ (2 * K + 7) * χ * 0.0838 + 12.5 * 0.0729 := by gcongr
      _ ≤ 4.47 * χ := by
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 42.34 - (2 * K + 7)) hχ0, hχ]
  have hBfsq : Bf ^ 2 ≤ 24.7 * χ ^ 2 := by
    nlinarith [hBfab, abs_nonneg Bf, sq_abs Bf, hχ0, sq_nonneg χ]
  have key : 1.3 * (1.3 * (p ^ 2 + q ^ 2) + 2 * p * q * ((2 * K - 12) * χ * f + 12.5 * n)
        + 19 * (χ * q + f * p) ^ 2)
      = (1.3 * p + Bf * q) ^ 2 + (24.7 * χ ^ 2 - Bf ^ 2) * q ^ 2 + 1.69 * q ^ 2
        + 24.7 * f ^ 2 * p ^ 2 := by rw [hBf]; ring
  nlinarith [key, sq_nonneg (1.3 * p + Bf * q),
    mul_nonneg (by linarith : (0:ℝ) ≤ 24.7 * χ ^ 2 - Bf ^ 2) (sq_nonneg q), sq_nonneg q,
    mul_nonneg (sq_nonneg f) (sq_nonneg p)]

/-- One omitted column of the stress test (E.10) has at least the energy of its scalar part
(`main.tex` lines 1960–1986), with `N = V ∘ diag(0.56 + p)`, `w₀ = 1.55 ū / √s`, `a = Vᵗ ū` and
`m = B / s`. -/
theorem stress_column_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6)
    {χ₀ m : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0) (hwb : ⟪w₀, b⟫ = 0)
    (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hS : ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 ≤ 2.19664)
    (hN : ∀ v, ‖N v‖ ^ 2 ≤ 0.6116 * ‖v‖ ^ 2) (hw : ‖w₀‖ ^ 2 = 1.55 ^ 2 * m)
    (ha : ‖a‖ ^ 2 ≤ 1.95 * m) (hm : 0 ≤ m) (hm1 : m ≤ 0.0036) (hχ : 0.99 ≤ χ₀) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ) := by
  have h1 := column_excess_ge hu hharm N w₀ a χ₀ hb hNb (lam := 1.1) (r' := 9 / 1.1 - 1)
    (b' := 1.9) (S := ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) (by norm_num) rfl (by norm_num)
    (by norm_num) rfl
  obtain ⟨hg, h2⟩ := integral_gradNormSq_linear_mul_height hu hharm a χ₀ b
  have h3 := linear_mul_height_gap_odd hu a χ₀ hb0 hb1 hg
  rw [h2] at h3
  -- continuity
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cun : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    continuous_sphere_restrict (contDiffOn_homExt_comp_neg hu.contDiffOn).continuousOn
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
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), b⟫ : ℝ) := by
    simp only [evenPart]
    exact (((cu.add cun).const_smul (1 / 2 : ℝ)).inner continuous_const)
  have cq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪oddPart u (ξ : 𝔼 6), b⟫ : ℝ) := by
    simp only [oddPart]
    exact (((cu.sub cun).const_smul (1 / 2 : ℝ)).inner continuous_const)
  have cNw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪N (ξ : 𝔼 6), w₀⟫ : ℝ) :=
    cN.inner continuous_const
  have cgo : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫ : ℝ) :=
    (continuous_const.mul cq).add (cf.mul cp)
  -- the integrand without the energy of `χ y`
  let R : sphere (0 : 𝔼 6) 1 → ℝ := fun ξ => ⟪u ξ, b⟫ ^ 2 *
    (-0.9 * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
      - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • ξ)⟫
      - (6.25 + 36 / (6.25 + (9 / 1.1 - 1))) * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2
      - (9 / 1.1 - 1) * ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2
      + 2 * 6.25 * ⟪N ξ, w₀⟫ + 6.25 * ‖w₀‖ ^ 2
      + (6.25 + (9 / 1.1 - 1)) * ‖N ξ + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)))
          • u ξ‖ ^ 2)
  let O : sphere (0 : 𝔼 6) 1 → ℝ := fun ξ =>
    2 * 1.3 * (⟪evenPart u (ξ : 𝔼 6), b⟫ * ⟪oddPart u (ξ : 𝔼 6), b⟫)
      + (⟪evenPart u (ξ : 𝔼 6), b⟫ ^ 2 + ⟪oddPart u (ξ : 𝔼 6), b⟫ ^ 2)
        * ((2 * (14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1)))) - 12) * χ₀ * ⟪(ξ : 𝔼 6), a⟫
          + 12.5 * ⟪N ξ, w₀⟫)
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
  have cO : Continuous O :=
    ((continuous_const.mul (cp.mul cq)).add
      (((cp.pow 2).add (cq.pow 2)).mul ((continuous_const.mul cf).add (continuous_const.mul cNw))))
  have iR : Integrable R (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cR
  have iO : Integrable O (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cO
  have iT : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    ((cy.pow 2).mul (((cχ.pow 2).mul ce).add (continuous_const.sub (cf.pow 2))))
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cχ.mul cy).pow 2)
  have io : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cgo.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cy.pow 2)
  -- pointwise nonnegativity
  have h4 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ 1.9 * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2
      + 10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫) ^ 2
      - 24 / 7 * ‖a‖ ^ 2 * ⟪u ξ, b⟫ ^ 2) + R ξ - O ξ := fun ξ => by
    have hξ : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have huξ : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    have e1 : ‖a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)‖ ^ 2 = ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, hξ, real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) a,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hG : 0 ≤ ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2 := e1 ▸ sq_nonneg _
    have hg1 : ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫ ^ 2
        ≤ 0.6116 * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) := by
      have h5 := abs_real_inner_le_norm (u ξ) (N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6)))
      rw [huξ, one_mul] at h5
      have h6 := hN (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))
      rw [e1] at h6
      exact ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h5 2)).trans h6
    have hpq : (⟪u ξ, b⟫ : ℝ) = ⟪evenPart u (ξ : 𝔼 6), b⟫ + ⟪oddPart u (ξ : 𝔼 6), b⟫ := by
      simp only [evenPart, oddPart, real_inner_smul_left, inner_add_left, inner_sub_left]; ring
    have hf2 : (⟪(ξ : 𝔼 6), a⟫ : ℝ) ^ 2 ≤ 0.00702 := by nlinarith [hG, ha, hm1]
    have hn2 : (⟪N (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 ≤ 0.0053 := by
      have hcs := abs_real_inner_le_norm (N (ξ : 𝔼 6)) w₀
      have hcs2 : (⟪N (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 ≤ ‖N (ξ : 𝔼 6)‖ ^ 2 * ‖w₀‖ ^ 2 := by
        nlinarith [hcs, abs_nonneg (⟪N (ξ : 𝔼 6), w₀⟫ : ℝ), sq_abs (⟪N (ξ : 𝔼 6), w₀⟫ : ℝ),
          mul_nonneg (norm_nonneg (N (ξ : 𝔼 6))) (norm_nonneg w₀)]
      have hNξ : ‖N (ξ : 𝔼 6)‖ ^ 2 ≤ 0.6116 := by have := hN (ξ : 𝔼 6); rw [hξ] at this; linarith
      have hw0 : 0 ≤ ‖w₀‖ ^ 2 := by rw [hw]; exact mul_nonneg (by norm_num) hm
      nlinarith [hcs2, hNξ, hw, hm1, hw0, mul_le_mul_of_nonneg_right hNξ hw0]
    have hC := stress_multiplier_ge (K := 14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1))))
      (χ := χ₀) (f := ⟪(ξ : 𝔼 6), a⟫) (G := ‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) (A2 := ‖a‖ ^ 2)
      (g := ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫)
      (S := ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) (m := m) (by norm_num) hχ hG (by ring) ha
      hm1 hg1 hS
    have hQ := stress_quadratic_nonneg (K := 14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1))))
      (χ := χ₀) (f := ⟪(ξ : 𝔼 6), a⟫) (n := ⟪N (ξ : 𝔼 6), w₀⟫)
      (p := ⟪evenPart u (ξ : 𝔼 6), b⟫) (q := ⟪oddPart u (ξ : 𝔼 6), b⟫) (by norm_num) (by norm_num)
      hχ hf2 hn2
    have hCnn : 0 ≤ (⟪u ξ, b⟫ : ℝ) ^ 2 *
        ((14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1)))) * χ₀ ^ 2
          + ((14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1)))) - 12) * ⟪(ξ : 𝔼 6), a⟫ ^ 2
          - 0.9 * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) - 1.9 * (24 / 7) * ‖a‖ ^ 2
          - 2 * ⟪u ξ, N (a - ⟪(ξ : 𝔼 6), a⟫ • (ξ : 𝔼 6))⟫
          - (9 / 1.1 - 1) * ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2
          + 6.25 * (1.55 ^ 2 * m) - 1.3) := mul_nonneg (sq_nonneg _) (by linarith [hC])
    have hSqnn : 0 ≤ (6.25 + (9 / 1.1 - 1))
        * ‖N (ξ : 𝔼 6) + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2
        * ⟪u ξ, b⟫ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    simp only [R, O]
    refine (add_nonneg (add_nonneg hCnn hQ) hSqnn).trans_eq ?_
    rw [hpq, hw]
    generalize (36 / (6.25 + (9 / 1.1 - 1)) : ℝ) = c
    generalize ‖N (ξ : 𝔼 6)
        + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 = Z
    ring
  -- integrate
  have h5 : 0 ≤ ∫ ξ, (1.9 * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2
      + 10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫) ^ 2
      - 24 / 7 * ‖a‖ ^ 2 * ⟪u ξ, b⟫ ^ 2) + R ξ - O ξ) ∂(sphereMeasure (𝔼 6)) := integral_nonneg h4
  have hOint : ∫ ξ, O ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    refine sphere_integral_eq_zero_of_odd (f := fun x =>
      2 * 1.3 * (⟪evenPart u x, b⟫ * ⟪oddPart u x, b⟫)
        + (⟪evenPart u x, b⟫ ^ 2 + ⟪oddPart u x, b⟫ ^ 2)
          * ((2 * (14 * 1.9 - (6.25 + 36 / (6.25 + (9 / 1.1 - 1)))) - 12) * χ₀ * ⟪x, a⟫
            + 12.5 * ⟪N x, w₀⟫)) fun x => ?_
    have hev : evenPart u (-x) = evenPart u x := by
      change (1 / 2 : ℝ) • (u (-x) + u (-(-x))) = (1 / 2 : ℝ) • (u x + u (-x))
      rw [neg_neg, add_comm (u (-x)) (u x)]
    have hod : oddPart u (-x) = -oddPart u x := by
      change (1 / 2 : ℝ) • (u (-x) - u (-(-x))) = -((1 / 2 : ℝ) • (u x - u (-x)))
      rw [neg_neg]; module
    rw [hev, hod, map_neg, inner_neg_left, inner_neg_left, inner_neg_left]
    ring
  have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2) (sphereMeasure (𝔼 6)) := i1.const_mul _
  have jo : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := io.const_mul _
  have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      24 / 7 * ‖a‖ ^ 2 * (⟪u ξ, b⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) := i2.const_mul _
  have ij1jo : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2
        + 10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := j1.add jo
  have jA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1.9 : ℝ) * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2
        + 10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫) ^ 2
        - 24 / 7 * ‖a‖ ^ 2 * (⟪u ξ, b⟫ : ℝ) ^ 2)) (sphereMeasure (𝔼 6)) :=
    ij1jo.sub j2 |>.const_mul _
  have iAR : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1.9 : ℝ) * (14 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) ^ 2
        + 10 * (χ₀ * ⟪oddPart u (ξ : 𝔼 6), b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u (ξ : 𝔼 6), b⟫) ^ 2
        - 24 / 7 * ‖a‖ ^ 2 * (⟪u ξ, b⟫ : ℝ) ^ 2) + R ξ) (sphereMeasure (𝔼 6)) := jA.add iR
  rw [integral_sub iAR iO, integral_add jA iR, integral_const_mul,
    integral_sub ij1jo j2, integral_add j1 jo, integral_const_mul, integral_const_mul,
    integral_const_mul, hOint, sub_zero] at h5
  have j4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (1.9 : ℝ) * ((⟪u ξ, b⟫ : ℝ) ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2))))
      (sphereMeasure (𝔼 6)) := iT.const_mul _
  have h6 : 0 ≤ ∫ ξ, (1.9 * (⟪u ξ, b⟫ ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
        + R ξ) ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_add j4 iR, integral_const_mul]
    linarith
  refine sub_nonneg.mp (h6.trans (le_trans (le_of_eq ?_) h1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [R, hwb]
  generalize ‖N (ξ : 𝔼 6) + (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) / (6.25 + (9 / 1.1 - 1)) : ℝ) • u ξ‖ ^ 2 = Z
  generalize (36 / (6.25 + (9 / 1.1 - 1)) : ℝ) = c
  ring

/-- **Chapter II.5.** Under (E.1) and (E.13), `H^{[7]}(W) ≥ 0` for the stress test (E.10) with eight
retained columns (`main.tex` lines 1930–2000). -/
theorem stressTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) :
    0 ≤ testTrace u e x (stressTest x) := by
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := h1.B_nonneg
  have hsB : firstHarmonicMass u + ‖sphereAverage u‖ ^ 2 ≤ 1 := h1.s_add_B_le
  have ht : 0 < linkEnergy u - 6 := h1.t_pos
  have hs1 : 0.759 < firstHarmonicMass u := h1.s_gt
  have hz : (linkEnergy u - 6) / firstHarmonicMass u < 0.32 := h13.z_lt
  have hmean : ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u < 0.0036 := h13.mean_lt
  have hw : (1 - firstHarmonicMass u) / firstHarmonicMass u < 0.0463 := h13.w_lt
  have hXlt : x 0 < 1.95 := h13.X_lt
  have hs : 0 < firstHarmonicMass u := by linarith
  obtain ⟨-, hgap, -⟩ := energy_splitting hu.toIsSmoothLink
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(firstHarmonicMass u) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
  have hρ2 : ρ ^ 2 = firstHarmonicMass u := by rw [hρ, Real.sq_sqrt hs.le]
  have hσρ : √(firstHarmonicMass u) = ρ := hρ.symm
  -- scalar bounds for `A3`
  have hs9557 : 0.9557 ≤ firstHarmonicMass u := by
    have := (div_lt_iff₀ hs).mp hw; linarith
  have htz : linkEnergy u - 6 < 0.33 := by
    have := (div_lt_iff₀ hs).mp hz; linarith
  have hgap' : 8 * (1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u)
      ≤ (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2 := by linarith
  have hχ := stress_chi_ge hs9557 hsB hB ht htz hgap' hρ0 hρ2
  have hm1 : ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u ≤ 0.0036 := hmean.le
  -- the omitted columns
  obtain ⟨b, J, hJ, hbJ⟩ := exists_basis_perp (m := k - 7)
    ((firstHarmonic u).range ⊔ Submodule.span ℝ {sphereAverage u})
    (by have := finrank_harmonic_range_le u; omega)
  have hh : hShift 6 = 6.25 := by norm_num [hShift]
  have hT := testField_eq_columnField u e x (stressTest x)
  have hsm := contDiffOn_columnField hu.toIsSmoothLink
    ((normalizedHarmonic u).comp (sourceDiag e fun i => (stressTest x).a + (stressTest x).p i))
    (((stressTest x).c / √(firstHarmonicMass u)) • sphereAverage u)
    ((stressTest x).ℓ • (normalizedHarmonic u).adjoint (sphereAverage u))
    ((stressTest x).χ₀ (sixScalars u x))
  rw [testTrace]
  refine reducedTrace_nonneg_of_omitted hu (hT ▸ hsm) _ b J
    (by rw [hJ, Nat.cast_sub hk]; norm_num [stressTest]) fun α hα => ?_
  have hperp := (Submodule.mem_orthogonal _ _).mp (hbJ α hα)
  have hb0 : ⟪sphereAverage u, b α⟫ = 0 :=
    hperp _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hb1 : ∀ v, ⟪firstHarmonic u v, b α⟫ = 0 := fun v =>
    hperp _ (Submodule.mem_sup_left ⟨v, rfl⟩)
  have hb2 : ∀ v, ⟪normalizedHarmonic u v, b α⟫ = 0 := fun v => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_left, hb1, mul_zero]
  have hL : (testMatrix u e (stressTest x)).adjoint (b α) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, testMatrix, ContinuousLinearMap.comp_apply,
      hb2, inner_zero_right]
  have hcol : arrayColumn u (testField u e x (stressTest x)) (testMatrix u e (stressTest x)) (b α)
      = fun ξ => ⟪u ξ, testField u e x (stressTest x) ξ⟫ • b α
          - ⟪u ξ, b α⟫ • testField u e x (stressTest x) ξ := by
    funext ξ
    rw [arrayColumn, hL, conformalField, map_zero, add_zero]
  rw [hcol, hT, hh]
  have hxB : ‖(normalizedHarmonic u).adjoint (sphereAverage u)‖ ^ 2
      ≤ 1.95 * (‖sphereAverage u‖ ^ 2 / firstHarmonicMass u) := by
    refine (normSq_normalizedHarmonic_adjoint_le hF hs (h1.x_nonneg 0) _).trans ?_
    have h : x 0 * ‖sphereAverage u‖ ^ 2
        = (firstHarmonicMass u * x 0) * (‖sphereAverage u‖ ^ 2 / firstHarmonicMass u) := by
      field_simp
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [hsB, hB, hXlt, h1.x_nonneg 0]
  refine stress_column_ge (m := ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u)
    hu.toIsSmoothLink hu.harmonic _ _ _ (b.orthonormal.1 α) (fun v => ?_) ?_ hb0 hb1 ?_
    (fun v => ?_) ?_ ?_ (by positivity) hm1 ?_
  · rw [ContinuousLinearMap.comp_apply]; exact hb2 _
  · rw [real_inner_smul_left, hb0, mul_zero]
  · exact (stress_matrix_bounds hF hs h1.x_nonneg hF.antitone h1.sum_x hXlt rfl
      h13.spread_lt.le).2.1
  · exact (stress_matrix_bounds hF hs h1.x_nonneg hF.antitone h1.sum_x hXlt rfl
      h13.spread_lt.le).1 v
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [stressTest]
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp
  · simpa only [stressTest, one_smul] using hxB
  · refine hχ.trans (le_of_eq ?_)
    simp only [TestCoeffs.χ₀, TestCoeffs.C₁, TestCoeffs.Pc, TestCoeffs.Dp, TestCoeffs.Dc,
      stressTest, sixScalars, hσρ]
    congr 1
    · ring
    · ring

end HarmonicMap
