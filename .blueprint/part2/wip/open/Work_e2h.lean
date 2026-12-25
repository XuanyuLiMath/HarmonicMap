module

public import P2.Work_parity
public import P2.Stub_Isometry
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Analysis.IntegralCauchySchwarz

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "μS" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- Elementary: if `c² ≤ α β` and `α, β ≥ 0` then `(x y + c)² ≤ (x² + α)(y² + β)`. -/
theorem pm_elementary {x y c α β : ℝ} (hc : c ^ 2 ≤ α * β) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (x * y + c) ^ 2 ≤ (x ^ 2 + α) * (y ^ 2 + β) := by
  rcases eq_or_lt_of_le hβ with hβ0 | hβpos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst hc0; rw [← hβ0]; nlinarith [mul_nonneg hα (sq_nonneg y), sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_nonneg (β * x - c * y),
      mul_nonneg (sub_nonneg.2 hc) (by positivity : (0 : ℝ) ≤ y ^ 2 + β), hβpos]

/-- Squared Cauchy–Schwarz in a real inner product space. -/
theorem cs_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm x y
  nlinarith [h, sq_abs (⟪x, y⟫ : ℝ), abs_nonneg (⟪x, y⟫ : ℝ), norm_nonneg x, norm_nonneg y,
    mul_nonneg (norm_nonneg x) (norm_nonneg y),
    mul_self_le_mul_self (abs_nonneg (⟪x, y⟫ : ℝ)) h]

/-- `∫ (F - r G + s H + t) = ∫F - r ∫G + s ∫H + t` on the probability sphere measure. -/
theorem integral_lin4 {F G H : sphere (0 : 𝔼 6) 1 → ℝ} (hF : Integrable F μS)
    (hG : Integrable G μS) (hH : Integrable H μS) (r s t : ℝ) :
    ∫ ξ, (F ξ - r * G ξ + s * H ξ + t) ∂μS
      = (∫ ξ, F ξ ∂μS) - r * (∫ ξ, G ξ ∂μS) + s * (∫ ξ, H ξ ∂μS) + t := by
  have hμ1 : (sphereMeasure (EuclideanSpace ℝ (Fin 7))).real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have hrG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * G ξ) μS := hG.const_mul r
  have hsH : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => s * H ξ) μS := hH.const_mul s
  have s1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => F ξ - r * G ξ) μS := hF.sub hrG
  have s2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => F ξ - r * G ξ + s * H ξ) μS := s1.add hsH
  rw [integral_add s2 (integrable_const _), integral_add s1 hsH, integral_sub hF hrG,
    integral_const_mul, integral_const_mul, integral_const]
  simp only [smul_eq_mul, hμ1, one_mul]

/-- `∫ (r P + s Q + X + Y + t) = r ∫P + s ∫Q + ∫X + ∫Y + t`. -/
theorem integral_Dshape {P Q X Y : sphere (0 : 𝔼 6) 1 → ℝ} (hP : Integrable P μS)
    (hQ : Integrable Q μS) (hX : Integrable X μS) (hY : Integrable Y μS) (r s t : ℝ) :
    ∫ ξ, (r * P ξ + s * Q ξ + X ξ + Y ξ + t) ∂μS
      = r * (∫ ξ, P ξ ∂μS) + s * (∫ ξ, Q ξ ∂μS) + (∫ ξ, X ξ ∂μS) + (∫ ξ, Y ξ ∂μS) + t := by
  have hμ1 : (sphereMeasure (EuclideanSpace ℝ (Fin 7))).real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have hrP : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * P ξ) μS := hP.const_mul r
  have hsQ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => s * Q ξ) μS := hQ.const_mul s
  have t1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * P ξ + s * Q ξ) μS := hrP.add hsQ
  have t2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * P ξ + s * Q ξ + X ξ) μS := t1.add hX
  have t3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * P ξ + s * Q ξ + X ξ + Y ξ) μS := t2.add hY
  rw [integral_add t3 (integrable_const _), integral_add t2 hY, integral_add t1 hX,
    integral_add hrP hsQ, integral_const_mul, integral_const_mul, integral_const]
  simp only [smul_eq_mul, hμ1, one_mul]

variable {k : ℕ} {u : 𝔼 6 → EuclideanSpace ℝ (Fin (k + 1))}

/-- `∫ ⟪p, e₀⟫ = ⟪ū, e₀⟫`, where `p` is the even part of `u`. -/
theorem pm_intPf (hu : IsSmoothLink 6 k u) (e₀ : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ∂μS = ⟪sphereAverage u, e₀⟫ := by
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have ieven := integrable_sphere_of_continuous 6 _ hcp
  have iodd := integrable_sphere_of_continuous 6 _ hcz
  have iu := integrable_sphere_of_continuous 6 _ hcu
  have he : ∫ ξ, evenPart u (ξ : 𝔼 6) ∂μS = ∫ ξ, u (ξ : 𝔼 6) ∂μS := by
    have h1 : ∫ ξ, evenPart u (ξ : 𝔼 6) ∂μS
        = ∫ ξ, (u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6)) ∂μS :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        eq_sub_of_add_eq (evenPart_add_oddPart (ξ : 𝔼 6)))
    rw [h1, integral_sub iu iodd,
      sphere_integral_eq_zero_of_odd' (fun x => oddPart_neg x), sub_zero]
  rw [show (⟪sphereAverage u, e₀⟫ : ℝ) = ⟪∫ ξ, u (ξ : 𝔼 6) ∂μS, e₀⟫ from rfl]
  calc ∫ ξ, ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ∂μS
      = ∫ ξ, ⟪e₀, evenPart u (ξ : 𝔼 6)⟫ ∂μS :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm e₀ _)
    _ = ⟪e₀, ∫ ξ, evenPart u (ξ : 𝔼 6) ∂μS⟫ := integral_inner ieven e₀
    _ = ⟪e₀, ∫ ξ, u (ξ : 𝔼 6) ∂μS⟫ := by rw [he]
    _ = ⟪∫ ξ, u (ξ : 𝔼 6) ∂μS, e₀⟫ := real_inner_comm _ _

/-- The value of the first Cauchy–Schwarz integrand. -/
theorem pm_Fint (hu : IsSmoothLink 6 k u) (e₀ : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
        + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2)) ∂μS
      = (∫ ξ, ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 ∂μS) - ⟪sphereAverage u, e₀⟫ ^ 2 := by
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcPf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcp.inner continuous_const
  set c : ℝ := ⟪sphereAverage u, e₀⟫ with hc
  have hIPc := pm_intPf hu e₀
  rw [← hc] at hIPc
  have hμ1 : (sphereMeasure (EuclideanSpace ℝ (Fin 7))).real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c) ^ 2 + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2
          - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2))
      = fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u (ξ : 𝔼 6)‖ ^ 2
          - 2 * c * ⟪evenPart u (ξ : 𝔼 6), e₀⟫ + c ^ 2 := by
    funext ξ; ring
  have hfn : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u (ξ : 𝔼 6)‖ ^ 2) μS :=
    integrable_sphere_of_continuous 6 _ (hcp.norm.pow 2)
  have hfm : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * c * ⟪evenPart u (ξ : 𝔼 6), e₀⟫) μS :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul hcPf)
  have hf1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - 2 * c * ⟪evenPart u (ξ : 𝔼 6), e₀⟫) μS := hfn.sub hfm
  rw [hpt, integral_add hf1 (integrable_const _), integral_sub hfn hfm,
    integral_const_mul, integral_const, hIPc]
  simp only [smul_eq_mul, hμ1]; ring

/-- Pointwise expansion of `‖a·v - ‖v‖·w‖²`. -/
theorem pm_normexp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (a : ℝ) (v w : K) :
    ‖a • v - ‖v‖ • w‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 - 2 * a * ‖v‖ * ⟪v, w⟫ + ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq w, real_inner_comm w v]
  ring

/-- The value of the second Cauchy–Schwarz integrand. -/
theorem pm_Gint (hu : IsSmoothLink 6 k u)
    (L : 𝔼 6 →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (a : ℝ) {κ' : ℝ}
    (hκ'eq : κ' = (∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS) - a * ∫ ξ, ‖L (ξ : 𝔼 6)‖ ∂μS) :
    ∫ ξ, ((⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
        + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
          - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2)) ∂μS
      = (∫ ξ, ‖a • L (ξ : 𝔼 6) - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6)‖ ^ 2 ∂μS) - κ' ^ 2 := by
  have hcL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6) :=
    L.continuous.comp continuous_subtype_val
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcz
  have hcφ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ := hcL.norm
  have hcsub : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      a • L (ξ : 𝔼 6) - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6) := (hcL.const_smul a).sub (hcφ.smul hcz)
  have hNint : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ‖a • L (ξ : 𝔼 6) - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6)‖ ^ 2)
      μS := integrable_sphere_of_continuous 6 _ (hcsub.norm.pow 2)
  have hgint : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ)) μS :=
    integrable_sphere_of_continuous 6 _ hcg
  have hφint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖) μS :=
    integrable_sphere_of_continuous 6 _ hcφ
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
          + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
            - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2))
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
          ‖a • L (ξ : 𝔼 6) - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6)‖ ^ 2
          - (2 * κ') * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ)
          + (2 * (a * κ')) * ‖L (ξ : 𝔼 6)‖ + κ' ^ 2 := by
    funext ξ; rw [pm_normexp a (L (ξ : 𝔼 6)) (oddPart u (ξ : 𝔼 6))]; ring
  rw [hpt, integral_lin4
    (F := fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖a • L (ξ : 𝔼 6) - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6)‖ ^ 2)
    (G := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ))
    (H := fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖) hNint hgint hφint (2 * κ') (2 * (a * κ'))
    (κ' ^ 2)]
  rw [hκ'eq]; ring

/-- The scalar identity underlying (E.PM): `⟪e₀, _⟫` of the mean vector equals the integral of
the paired scalar field. -/
theorem pm_bigid (hu : IsSmoothLink 6 k u)
    (L : 𝔼 6 →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (e₀ : EuclideanSpace ℝ (Fin (k + 1))) (a : ℝ) :
    ⟪e₀, (∫ ξ, ⟪L (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ • u (ξ : 𝔼 6) ∂μS)
        - (∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS) • sphereAverage u
        - a • ∫ ξ, ‖L (ξ : 𝔼 6)‖ • (evenPart u (ξ : 𝔼 6) - sphereAverage u) ∂μS⟫
      = ∫ ξ, ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖
            - ((∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS) - a * ∫ ξ, ‖L (ξ : 𝔼 6)‖ ∂μS))
          + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ∂μS := by
  set ub := sphereAverage u with hub
  set c : ℝ := ⟪ub, e₀⟫ with hc
  set κ : ℝ := ∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS with hκ
  set μ : ℝ := ∫ ξ, ‖L (ξ : 𝔼 6)‖ ∂μS with hμ
  set κ' : ℝ := κ - a * μ with hκ'
  -- continuity of the scalar atoms
  have hcL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6) :=
    L.continuous.comp continuous_subtype_val
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcPf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcp.inner continuous_const
  have hcZf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪oddPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcz.inner continuous_const
  have hcbf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcp
  have hcgf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcz
  have hcφf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ := hcL.norm
  have intOf : ∀ f : sphere (0 : 𝔼 6) 1 → ℝ, Continuous f → Integrable f μS :=
    fun f hf => integrable_sphere_of_continuous 6 f hf
  -- vector integrability
  have hcLu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcu
  have iF1 : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) • u (ξ : 𝔼 6)) μS :=
    integrable_sphere_of_continuous 6 _ (hcLu.smul hcu)
  have iF3 : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ • (evenPart u (ξ : 𝔼 6) - ub)) μS :=
    integrable_sphere_of_continuous 6 _ (hcφf.smul (hcp.sub continuous_const))
  -- odd vanishings
  have hbP0 : ∫ ξ, (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ∂μS = 0 := by
    refine sphere_integral_eq_zero_of_odd
      (f := fun x => ⟪L x, evenPart u x⟫ * ⟪evenPart u x, e₀⟫) fun x => ?_
    simp only [map_neg, evenPart_neg, inner_neg_left]; ring
  have hgZ0 : ∫ ξ, (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪oddPart u (ξ : 𝔼 6), e₀⟫ ∂μS = 0 := by
    refine sphere_integral_eq_zero_of_odd
      (f := fun x => ⟪L x, oddPart u x⟫ * ⟪oddPart u x, e₀⟫) fun x => ?_
    simp only [map_neg, oddPart_neg, inner_neg_left, inner_neg_right]; ring
  have hIPc : ∫ ξ, (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ) ∂μS = c := by rw [hc, hub]; exact pm_intPf hu e₀
  -- ⟪e₀, ∫ F1⟫ and ⟪e₀, ∫ F3⟫
  have hF1inner : ⟪e₀, ∫ ξ, (⟪L (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) • u (ξ : 𝔼 6) ∂μS⟫
      = ∫ ξ, (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
          * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ∂μS := by
    rw [← integral_inner iF1 e₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm (u (ξ : 𝔼 6)) e₀]
    rw [← evenPart_add_oddPart (u := u) (ξ : 𝔼 6)]
    simp only [inner_add_left, inner_add_right]
  have hF3inner : ⟪e₀, ∫ ξ, ‖L (ξ : 𝔼 6)‖ • (evenPart u (ξ : 𝔼 6) - ub) ∂μS⟫
      = ∫ ξ, ‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c) ∂μS := by
    rw [← integral_inner iF3 e₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, inner_sub_right, hc,
      real_inner_comm (evenPart u (ξ : 𝔼 6)) e₀, real_inner_comm ub e₀]
  -- hI : ⟪e₀, BigVector⟫ = ∫ raw - κ c
  have hI : ⟪e₀, (∫ ξ, ⟪L (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ • u (ξ : 𝔼 6) ∂μS)
        - κ • ub - a • ∫ ξ, ‖L (ξ : 𝔼 6)‖ • (evenPart u (ξ : 𝔼 6) - ub) ∂μS⟫
      = (∫ ξ, (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
            * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ∂μS)
          - a * ∫ ξ, ‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c) ∂μS - κ * c := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hF1inner, hF3inner, real_inner_comm ub e₀, ← hc]
    ring
  -- the paired integrand equals the "raw" integrand plus vanishing terms
  have iA : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
          * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫)) μS :=
    intOf _ ((hcbf.add hcgf).mul (hcPf.add hcZf))
  have iB : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)) μS :=
    intOf _ (hcφf.mul (hcPf.sub continuous_const))
  have iaB : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => a * (‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c))) μS :=
    iB.const_mul a
  have iC : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
          + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) μS :=
    intOf _ (((hcPf.sub continuous_const).mul ((hcgf.sub (continuous_const.mul hcφf)).sub
      continuous_const)).add (hcbf.mul hcZf))
  have iAaB : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
            * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫)
          - a * (‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c))) μS := iA.sub iaB
  have hcomb :
      (∫ ξ, (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
          * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ∂μS)
        - a * (∫ ξ, ‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c) ∂μS)
        - (∫ ξ, ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)
            * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
            + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ∂μS)
      = ∫ ξ, ((⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
            * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫)
          - a * (‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c))
          - ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)
            * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
            + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫)) ∂μS := by
    rw [integral_sub iAaB iC, integral_sub iA iaB, integral_const_mul]
  have hD :
      (∫ ξ, ((⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
            * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫)
          - a * (‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c))
          - ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)
            * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
            + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫)) ∂μS) = κ * c := by
    have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ + ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫)
              * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ + ⟪oddPart u (ξ : 𝔼 6), e₀⟫)
            - a * (‖L (ξ : 𝔼 6)‖ * (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c))
            - ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - c)
              * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
              + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫))
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
            κ' * ⟪evenPart u (ξ : 𝔼 6), e₀⟫ + c * ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫
            + (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪evenPart u (ξ : 𝔼 6), e₀⟫
            + (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪oddPart u (ξ : 𝔼 6), e₀⟫ + -(c * κ') := by
      funext ξ; ring
    rw [hpt, integral_Dshape (P := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ))
      (Q := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ))
      (X := fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪evenPart u (ξ : 𝔼 6), e₀⟫)
      (Y := fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) * ⟪oddPart u (ξ : 𝔼 6), e₀⟫)
      (intOf _ hcPf) (intOf _ hcgf) (intOf _ (hcbf.mul hcPf)) (intOf _ (hcgf.mul hcZf)) κ' c
      (-(c * κ'))]
    rw [hIPc, ← hκ, hbP0, hgZ0]; ring
  rw [hI]
  linarith [hcomb.trans hD]

end HarmonicMap
