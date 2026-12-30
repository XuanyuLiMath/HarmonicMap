module

public import HarmonicMap.SixSphere.CubicMoments
public import HarmonicMap.SixSphere.DegreeParity
import HarmonicMap.Link.ArrayCurrent

/-!
# The off-diagonal quadratic pairing

III.1.20, `main.tex` lines 9119–9133. Products of distinct coordinate
functions are pure degree two, so the off-diagonal pairing can be
evaluated against the centered even part of the link.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼}

private theorem off_centered_proj (hu : IsSmoothLink 6 6 u) (a : 𝔼) :
    harmonicProj 6 2 (fun ξ => ⟪evenPart u ξ - sphereAverage u, a⟫) =
      harmonicProj 6 2 (fun ξ => ⟪u ξ, a⟫) := by
  have hc : ContDiffOn ℝ ∞ (homExt fun ξ => ⟪u ξ, a⟫) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hm : MemLp (fun ξ : sphere (0 : 𝔼) 1 => 1 / 2 * (⟪u ξ, a⟫ + ⟪u (-ξ), a⟫)) 2 μ :=
    memLp_sphere_of_continuousOn_homExt 6 (fun ξ => 1 / 2 * (⟪u ξ, a⟫ + ⟪u (-ξ), a⟫))
      (contDiffOn_const.mul (hc.add (contDiffOn_homExt_comp_neg hc))).continuousOn
  have hm' : MemLp (fun _ : sphere (0 : 𝔼) 1 => ⟪sphereAverage u, a⟫) 2 μ := memLp_const _
  have he : (fun ξ : sphere (0 : 𝔼) 1 => ⟪evenPart u ξ - sphereAverage u, a⟫) =
      fun ξ : sphere (0 : 𝔼) 1 =>
        1 * (1 / 2 * (⟪u ξ, a⟫ + ⟪u (-ξ), a⟫)) + (-1) * ⟪sphereAverage u, a⟫ := by
    funext ξ
    rw [inner_sub_left, evenPart, real_inner_smul_left, inner_add_left]
    ring
  rw [he, harmonicProj_linear_combo 1 (-1) hm.coeFn_toLp.symm hm'.coeFn_toLp.symm,
    harmonicProj_evenPart hc, ite_eq_left (by decide), harmonicProj_const _ (by norm_num),
    one_smul, smul_zero, add_zero]

private theorem off_quadratic_entry (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {i h : Fin 7} (hne : i ≠ h) :
    let P := fun (j : ℕ) k => harmonicProj 6 j (fun ξ => ⟪u ξ, f k⟫)
    let v := sphereAverage u
    ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫ =
      ∫ ξ, ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫ * ⟪evenPart u ξ - v, f h⟫ ∂μ := by
  intro P v
  let ψ := sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i))
  have h0 : ⇑(P 0 i) =ᵐ[μ] fun _ => ⟪v, f i⟫ := by
    unfold P
    rw [harmonicProj_inner_const 0 hu.contDiffOn]
    filter_upwards [eta_ae (u := u) 0 (f i), harmonicPart_zero hu] with ξ h1 h2
    rw [h1, h2]
  have hψ : ⇑ψ =ᵐ[μ] fun ξ => ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫ := by
    unfold ψ
    filter_upwards [coeFn_sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)),
      coeFn_sphereMul 6 (e i) (P 0 i), h0] with ξ h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hmem : ψ ∈ sphericalHarmonic 6 2 := by
    obtain ⟨β, hβ, hae, -, -⟩ := exists_quadratic_classes e
    have he : ψ = ⟪v, f i⟫ • β i h := by
      apply Lp.ext
      filter_upwards [hψ, Lp.coeFn_smul ⟪v, f i⟫ (β i h), hae i h] with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, ite_eq_right hne, sub_zero, smul_eq_mul, mul_assoc]
    rw [he]
    exact Submodule.smul_mem _ _ (hβ i h)
  have hm : MemLp (fun ξ : sphere (0 : 𝔼) 1 => ⟪evenPart u ξ - v, f h⟫) 2 μ :=
    (((continuous_sphere_evenPart hu).sub continuous_const).inner continuous_const
      ).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ⟪ψ, harmonicProj 6 2 (fun ξ => ⟪u ξ, f h⟫)⟫ = _
  rw [← off_centered_proj hu (f h), harmonicProj_of_ae_eq hm.coeFn_toLp.symm,
    inner_starProjection_of_mem hmem]
  exact inner_eq_integral_of_aeeq _ _ hψ hm.coeFn_toLp

/-- The constant-to-quadratic term is the integral against the centered even part. -/
theorem self_g_twelve_off_pair (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) :
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫
    let v := sphereAverage u
    let R := fun ξ : 𝔼 => Real.sqrt 63 •
      ∑ h, (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    N = ∫ ξ, ⟪R ξ, evenPart u ξ - v⟫ ∂μ := by
  intro P N v R
  let Y := fun h i (ξ : sphere (0 : 𝔼) 1) =>
    b i h * ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫ * ⟪evenPart u ξ - v, f h⟫
  have hY (h i) : Integrable (Y h i) μ := by
    have hc := continuous_sphere_evenPart hu
    exact integrable_sphere_of_continuous 6 _ (by unfold Y; fun_prop)
  have he (ξ : sphere (0 : 𝔼) 1) :
      ⟪R ξ, evenPart u ξ - v⟫ = Real.sqrt 63 * ∑ h, ∑ i, Y h i ξ := by
    simp only [R, real_inner_smul_left, sum_inner, sum_mul, Y, real_inner_comm (f _)]
  simp_rw [he]
  unfold N
  rw [sum_comm, integral_const_mul, integral_finsetSum _ (fun h _ =>
    integrable_finsetSum _ (fun i _ => hY h i))]
  apply congrArg (Real.sqrt 63 * ·)
  refine sum_congr rfl fun h _ => ?_
  rw [integral_finsetSum _ (fun i _ => hY h i)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hne : i = h
  · subst h
    have hz : b i i = 0 := by linarith only [hb i i]
    simp [Y, hz]
  · have hentry := off_quadratic_entry hu e f hne
    change ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫ = _ at hentry
    rw [hentry, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [Y, v, mul_assoc]

end HarmonicMap
