module

public import HarmonicMap.SixSphere.EvenWeighted
import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.SixSphere.CubicMoments
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.TestSlopes

/-!
# The mean term of the six-axis multiplier

III.1.20, `main.tex` lines 9119–9133. Centering the coefficients on the
first six axes makes the multiplier a pure quadratic harmonic. Its pairing
with the centered even part therefore sees only degree two.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 7)))

private theorem mean_six_moment (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (hw : ∑ i, w i = 0) :
    (∫ ξ, (∑ i, w i * ⟪(ξ : 𝔼), e i⟫ ^ 2) ^ 2 ∂μ) = 2 / 63 * ∑ i, w i ^ 2 := by
  have hc (i : Fin 7) : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hi (i j : Fin 7) : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
      w i * w j * (⟪(ξ : 𝔼), e i⟫ ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2)) μ :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul (((hc i).pow 2).mul ((hc j).pow 2)))
  have he (ξ : sphere (0 : 𝔼) 1) :
      (∑ i, w i * ⟪(ξ : 𝔼), e i⟫ ^ 2) ^ 2 =
        ∑ i, ∑ j, w i * w j * (⟪(ξ : 𝔼), e i⟫ ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have hm (i j : Fin 7) :
      w i * w j * ((‖e i‖ ^ 2 * ‖e j‖ ^ 2 + 2 * ⟪e j, e i⟫ ^ 2) / 63) =
        w i / 63 * w j + if j = i then 2 / 63 * w i ^ 2 else 0 := by
    rw [e.norm_eq_one, e.norm_eq_one, e.inner_eq_ite]
    split_ifs with h
    · subst j
      ring
    · ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul,
    integral_inner_sq_mul_inner_sq, hm, sum_add_distrib, ← mul_sum, hw,
    mul_zero, zero_add, sum_ite_eq', mem_univ, ite_true]

private theorem mean_six_class (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (hw : ∑ i, w i = 0) :
    ∃ b : 𝓛, b ∈ sphericalHarmonic 6 2 ∧
      ⇑b =ᵐ[μ] fun ξ => ∑ i, w i * ⟪(ξ : 𝔼), e i⟫ ^ 2 := by
  obtain ⟨β, hβ, hβae, -, -⟩ := exists_quadratic_classes e
  refine ⟨∑ j, w j • β j j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hβ j j), ?_⟩
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun j => w j • β j j),
    ae_all_iff.mpr fun j => Lp.coeFn_smul (w j) (β j j),
    ae_all_iff.mpr fun j => hβae j j] with ξ hsum hmul he
  rw [hsum]
  simp only [hmul, Pi.smul_apply, smul_eq_mul, he, ← sq, mul_sub,
    sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero]

private theorem mean_six_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a : 𝔼) :
    ∃ f : 𝓛, (⇑f =ᵐ[μ] fun ξ => ⟪evenPart u ξ - a, a⟫) ∧
      ⇑((sphericalHarmonic 6 2).starProjection f) =ᵐ[μ]
        fun ξ => ⟪harmonicPart u 2 ξ, a⟫ := by
  let g : 𝔼 → ℝ := fun ξ => ⟪u ξ, a⟫
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hG : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ + g (-ξ))) {0}ᶜ :=
    contDiffOn_const.mul (hg.add (contDiffOn_homExt_comp_neg hg))
  have h₁ := memLp_sphere_of_continuousOn_homExt 6 _ hG.continuousOn
  have h₂ : MemLp (fun _ : sphere (0 : 𝔼) 1 => (⟪a, a⟫ : ℝ)) 2 μ := memLp_const _
  refine ⟨h₁.toLp _ - h₂.toLp _, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (h₁.toLp _) (h₂.toLp _), h₁.coeFn_toLp, h₂.coeFn_toLp]
      with ξ hsub h₁ξ h₂ξ
    rw [hsub, Pi.sub_apply, h₁ξ, h₂ξ, inner_sub_left, evenPart, real_inner_smul_left,
      inner_add_left]
  · rw [map_sub, ← harmonicProj_of_ae_eq h₁.coeFn_toLp.symm,
      ← harmonicProj_of_ae_eq h₂.coeFn_toLp.symm, harmonicProj_const _ (by norm_num),
      sub_zero, harmonicProj_evenPart hg, ite_eq_left even_two]
    unfold g
    rw [harmonicProj_inner_const 2 hu.contDiffOn]
    exact eta_ae 2 a

/-- Squared norm and mean-to-quadratic pairing of the centered six-axis multiplier. -/
theorem self_g_twelve_mean_six {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hl : x (Fin.last 6) ≤ 0.16) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    (∫ ξ, (ζ ξ) ^ 2 ∂μ) = 2 * v / 9 ∧
      (∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂μ) =
        ∫ ξ, ζ ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ ∂μ := by
  intro y r ζ v
  have hsum := (frame_weights hF hs).2.2
  have hr : ∑ i, -r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    simp only [r, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last _).ne,
      neg_zero, add_zero, sum_neg_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, y]
    linarith only [hsum]
  constructor
  · have hv : ∑ i, (-r i) ^ 2 = 7 * v := by
      rw [Fin.sum_univ_castSucc]
      simp only [neg_sq, r, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last _).ne,
        zero_pow (by decide : 2 ≠ 0), add_zero]
      exact (self_ea_split hsum (hl.trans (by norm_num))).1
    unfold ζ
    rw [mean_six_moment e _ hr, hv]
    ring
  · obtain ⟨b, hb, hζ⟩ := mean_six_class e _ hr
    obtain ⟨f, hf, hf₂⟩ := mean_six_projection hu (sphereAverage u)
    have he : ⇑((sphericalHarmonic 6 2).starProjection f) =ᵐ[μ]
        fun ξ => ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ := by
      filter_upwards [hf₂, harmonicPart_zero hu] with ξ h₂ h₀
      rw [h₂, h₀, real_inner_comm]
    exact (inner_eq_integral_of_aeeq _ _ hζ he).symm.trans
      ((inner_starProjection_of_mem hb f).trans (inner_eq_integral_of_aeeq _ _ hζ hf))

end HarmonicMap
