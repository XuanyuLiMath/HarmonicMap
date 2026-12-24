module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Defs.SixSphereMoments
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import P2.Stub_Isometry

/-!
# II.B.5, block E: the product-mean estimate (E.PM)

`main.tex` lines 3414–3422.  For a smooth link `u : S⁶ → S^k`, a continuous linear map `L` and a
real shift `a`, the paired first-moment vector `∫ ⟪Lξ, uξ⟫ uξ - (∫⟪Lξ, z⟫) ū - a ∫ |Lξ| (pξ - ū)`
obeys a Cauchy–Schwarz bound (`productMean_general`).  The proof pairs the even and odd parts of
`u` and uses two pointwise Cauchy–Schwarz gaps (`productMean_cauchy`).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S⁶)` of the normalized measure. -/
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


section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Product of two Cauchy–Schwarz gaps.  For `p ⟂ z` and a unit vector `e`,
`(⟪V, p⟫ ⟪z, e⟫)² ≤ (‖p‖² - ⟪p, e⟫²)(‖z‖² ‖V‖² - ⟪V, z⟫²)`. -/
theorem productMean_cauchy {p z e V : H} (hpz : ⟪p, z⟫ = 0) (he : ‖e‖ = 1) :
    (⟪V, p⟫ * ⟪z, e⟫) ^ 2
      ≤ (‖p‖ ^ 2 - ⟪p, e⟫ ^ 2) * (‖z‖ ^ 2 * ‖V‖ ^ 2 - ⟪V, z⟫ ^ 2) := by
  set a : H := ‖z‖ ^ 2 • V - ⟪V, z⟫ • z with ha
  set b : H := ‖p‖ ^ 2 • e - ⟪p, e⟫ • p with hb
  have hzp : ⟪z, p⟫ = 0 := by rwa [real_inner_comm] at hpz
  have hap : ⟪a, p⟫ = ‖z‖ ^ 2 * ⟪V, p⟫ := by
    rw [ha, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hzp, mul_zero, sub_zero]
  have haa : ⟪a, a⟫ = ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖V‖ ^ 2 - ⟪V, z⟫ ^ 2) := by
    simp only [ha, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq V, real_inner_self_eq_norm_sq z, real_inner_comm z V]
    ring
  have hbz : ⟪b, z⟫ = ‖p‖ ^ 2 * ⟪z, e⟫ := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hpz, mul_zero, sub_zero,
      real_inner_comm e z]
  have hbb : ⟪b, b⟫ = ‖p‖ ^ 2 * (‖p‖ ^ 2 - ⟪p, e⟫ ^ 2) := by
    simp only [hb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq e, real_inner_self_eq_norm_sq p, real_inner_comm p e, he]
    ring
  have hcsa : ⟪a, p⟫ ^ 2 ≤ ⟪a, a⟫ * ⟪p, p⟫ := by
    have h := abs_real_inner_le_norm a p
    rw [real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq p]
    nlinarith [h, abs_nonneg (⟪a, p⟫ : ℝ), sq_abs (⟪a, p⟫ : ℝ), norm_nonneg a, norm_nonneg p,
      mul_nonneg (norm_nonneg a) (norm_nonneg p)]
  have hcsb : ⟪b, z⟫ ^ 2 ≤ ⟪b, b⟫ * ⟪z, z⟫ := by
    have h := abs_real_inner_le_norm b z
    rw [real_inner_self_eq_norm_sq b, real_inner_self_eq_norm_sq z]
    nlinarith [h, abs_nonneg (⟪b, z⟫ : ℝ), sq_abs (⟪b, z⟫ : ℝ), norm_nonneg b, norm_nonneg z,
      mul_nonneg (norm_nonneg b) (norm_nonneg z)]
  rw [hap, haa, real_inner_self_eq_norm_sq p] at hcsa
  rw [hbz, hbb, real_inner_self_eq_norm_sq z] at hcsb
  set P := ‖p‖ ^ 2 with hP
  set Z := ‖z‖ ^ 2 with hZ
  set r := ‖p‖ ^ 2 - ⟪p, e⟫ ^ 2 with hr
  set S := ‖z‖ ^ 2 * ‖V‖ ^ 2 - ⟪V, z⟫ ^ 2 with hS
  have hP0 : 0 ≤ P := sq_nonneg _
  have hZ0 : 0 ≤ Z := sq_nonneg _
  rcases eq_or_lt_of_le hZ0 with hZ0' | hZpos
  · -- z = 0
    have hz0 : z = 0 := by
      have : ‖z‖ = 0 := by
        have := hZ0'.symm; rw [hZ] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
      simpa using this
    simp only [hz0, inner_zero_left, inner_zero_right, mul_zero] at *
    simp [hS]
  · rcases eq_or_lt_of_le hP0 with hP0' | hPpos
    · -- p = 0
      have hp0 : p = 0 := by
        have : ‖p‖ = 0 := by
          have := hP0'.symm; rw [hP] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
        simpa using this
      simp only [hp0, inner_zero_left, inner_zero_right, mul_zero, zero_mul] at *
      simp [hr]
    · -- generic case
      have hA : Z * ⟪V, p⟫ ^ 2 ≤ S * P := by
        have e1 : (Z * ⟪V, p⟫) ^ 2 = Z * (Z * ⟪V, p⟫ ^ 2) := by ring
        have e2 : Z * S * P = Z * (S * P) := by ring
        rw [e1, e2] at hcsa
        exact le_of_mul_le_mul_left hcsa hZpos
      have hBe : P * ⟪z, e⟫ ^ 2 ≤ r * Z := by
        have e1 : (P * ⟪z, e⟫) ^ 2 = P * (P * ⟪z, e⟫ ^ 2) := by ring
        have e2 : P * r * Z = P * (r * Z) := by ring
        rw [e1, e2] at hcsb
        exact le_of_mul_le_mul_left hcsb hPpos
      have hSnn : 0 ≤ S := by
        rw [hS]; nlinarith [abs_real_inner_le_norm V z, abs_nonneg (⟪V, z⟫ : ℝ),
          sq_abs (⟪V, z⟫ : ℝ), norm_nonneg V, norm_nonneg z,
          mul_nonneg (norm_nonneg V) (norm_nonneg z)]
      have hmul := mul_le_mul hA hBe (mul_nonneg hP0 (sq_nonneg _)) (mul_nonneg hSnn hP0)
      have key : Z * P * ((⟪V, p⟫ * ⟪z, e⟫) ^ 2) ≤ Z * P * (r * S) := by nlinarith [hmul]
      have hZP : 0 < Z * P := mul_pos hZpos hPpos
      exact le_of_mul_le_mul_left key hZP

end

variable {k : ℕ} {u : 𝔼 6 → EuclideanSpace ℝ (Fin (k + 1))}

/-- `p(-ξ) = p(ξ)`. -/
theorem evenPart_neg (ξ : 𝔼 6) : evenPart u (-ξ) = evenPart u ξ := by
  show (1 / 2 : ℝ) • (u (-ξ) + u (-(-ξ))) = (1 / 2 : ℝ) • (u ξ + u (-ξ))
  rw [neg_neg, add_comm (u (-ξ)) (u ξ)]

/-- `z(-ξ) = -z(ξ)`. -/
theorem oddPart_neg (ξ : 𝔼 6) : oddPart u (-ξ) = - oddPart u ξ := by
  show (1 / 2 : ℝ) • (u (-ξ) - u (-(-ξ))) = -((1 / 2 : ℝ) • (u ξ - u (-ξ)))
  rw [neg_neg, ← smul_neg, neg_sub]

/-- `u = p + z`. -/
theorem evenPart_add_oddPart (ξ : 𝔼 6) : evenPart u ξ + oddPart u ξ = u ξ := by
  simp only [evenPart, oddPart, ← smul_add]
  rw [show u ξ + u (-ξ) + (u ξ - u (-ξ)) = (2 : ℝ) • u ξ by rw [two_smul]; abel]
  rw [smul_smul]; norm_num

/-- On the sphere `⟪p, z⟫ = 0` because `|u ξ| = |u (-ξ)| = 1`. -/
theorem inner_evenPart_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) : ⟪evenPart u ξ, oddPart u ξ⟫ = 0 := by
  have h1 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hξ' : -ξ ∈ sphere (0 : 𝔼 6) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hξ
  have h2 : ‖u (-ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (-ξ) hξ')
  simp only [evenPart, oddPart, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
    inner_add_left]
  rw [real_inner_comm (u (-ξ)) (u ξ), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    h1, h2]
  ring

/-- `ξ ↦ u (-ξ)` is continuous on the sphere. -/
theorem continuous_comp_neg_sphere (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6))) := by
  have heq : (fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)))
      = fun ξ : sphere (0 : 𝔼 6) 1 => homExt u (-(ξ : 𝔼 6)) := by
    funext ξ
    have hn : ‖(-(ξ : 𝔼 6))‖ = 1 := by rw [norm_neg]; exact norm_eq_of_mem_sphere ξ
    simp only [homExt, hn, inv_one, one_smul]
  rw [heq]
  refine hu.contDiffOn.continuousOn.comp_continuous (continuous_subtype_val.neg) fun ξ => ?_
  have hn : ‖(-(ξ : 𝔼 6))‖ = 1 := by rw [norm_neg]; exact norm_eq_of_mem_sphere ξ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h; rw [h, norm_zero] at hn; exact one_ne_zero hn.symm

/-- `ξ ↦ p ξ` is continuous on the sphere. -/
theorem continuous_evenPart_sphere (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6)) := by
  simp only [evenPart]
  exact (((continuous_sphere_restrict hu.contDiffOn.continuousOn).add
    (continuous_comp_neg_sphere hu)).const_smul (1 / 2 : ℝ))

/-- `ξ ↦ z ξ` is continuous on the sphere. -/
theorem continuous_oddPart_sphere (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6)) := by
  simp only [oddPart]
  exact (((continuous_sphere_restrict hu.contDiffOn.continuousOn).sub
    (continuous_comp_neg_sphere hu)).const_smul (1 / 2 : ℝ))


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


theorem productMean_general (hu : IsSmoothLink 6 k u)
    (L : 𝔼 6 →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    {e₀ : EuclideanSpace ℝ (Fin (k + 1))} (he₀ : ‖e₀‖ = 1) (a : ℝ) :
    ⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ ∂μS) - (∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂μS) • sphereAverage u
        - a • ∫ ξ, ‖L ξ‖ • (evenPart u ξ - sphereAverage u) ∂μS⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μS) - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖a • L ξ - ‖L ξ‖ • oddPart u ξ‖ ^ 2 ∂μS)
          - ((∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂μS) - a * ∫ ξ, ‖L ξ‖ ∂μS) ^ 2) := by
  have he₀2 : ‖e₀‖ ^ 2 = 1 := by rw [he₀]; norm_num
  set κ' : ℝ := (∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS) - a * ∫ ξ, ‖L (ξ : 𝔼 6)‖ ∂μS
    with hκ'
  -- pointwise Cauchy–Schwarz bound for the paired scalar field
  have hle : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
          + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ^ 2
        ≤ ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
            + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2))
          * ((⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
            + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
              - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2)) := fun ξ => by
    have hE1 := productMean_cauchy (p := evenPart u (ξ : 𝔼 6)) (z := oddPart u (ξ : 𝔼 6))
      (e := e₀) (V := L (ξ : 𝔼 6)) (inner_evenPart_oddPart hu ξ.2) he₀
    have hα : 0 ≤ ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2 := by
      nlinarith [cs_sq (evenPart u (ξ : 𝔼 6)) e₀, he₀2]
    have hβ : 0 ≤ ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
        - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2 := by
      nlinarith [cs_sq (L (ξ : 𝔼 6)) (oddPart u (ξ : 𝔼 6))]
    exact pm_elementary
      (x := ⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
      (y := ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
      (c := ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) hE1 hα hβ
  -- continuity for the integrability of the three fields
  have hcL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6) :=
    L.continuous.comp continuous_subtype_val
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcPf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcp.inner continuous_const
  have hcZf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪oddPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcz.inner continuous_const
  have hcbf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcp
  have hcgf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcz
  have hcφf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ := hcL.norm
  have ih : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
        + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) μS :=
    integrable_sphere_of_continuous 6 _
      (((hcPf.sub continuous_const).mul ((hcgf.sub (continuous_const.mul hcφf)).sub
        continuous_const)).add (hcbf.mul hcZf))
  have iF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
        + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2)) μS :=
    integrable_sphere_of_continuous 6 _ (((hcPf.sub continuous_const).pow 2).add
      ((hcp.norm.pow 2).sub (hcPf.pow 2)))
  have iG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
        + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
          - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2)) μS :=
    integrable_sphere_of_continuous 6 _
      ((((hcgf.sub (continuous_const.mul hcφf)).sub continuous_const).pow 2).add
        (((hcz.norm.pow 2).mul (hcφf.pow 2)).sub (hcgf.pow 2)))
  have hF0 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
      + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2) := fun ξ => by
    nlinarith [cs_sq (evenPart u (ξ : 𝔼 6)) e₀, he₀2,
      sq_nonneg (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)]
  have hG0 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      0 ≤ (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
        + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
          - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2) := fun ξ => by
    nlinarith [cs_sq (L (ξ : 𝔼 6)) (oddPart u (ξ : 𝔼 6)),
      sq_nonneg (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')]
  have hCS := sq_integral_le_of_sq_le ih iF iG hF0 hG0 hle
  rw [pm_bigid hu L e₀ a, ← hκ']
  refine hCS.trans_eq ?_
  rw [pm_Fint hu e₀, pm_Gint hu L a hκ']


end HarmonicMap
