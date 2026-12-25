module

public import HarmonicMap.Sphere.QuadraticClasses
public import HarmonicMap.Analysis.QuadraticLadder
public import HarmonicMap.Defs.CubicCoupling
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.SphereMul
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.CurrentOperator

/-!
# The degree-one part and the cubic entries of a link

The pairings behind the cubic estimate for the third harmonic (`main.tex` lines 3060–3094). The
degree-one part of a link is a.e. its first harmonic `A ξ`; the degree-`j` pairing `η_j(b)` of the
components against a vector `b` is a degree-`j` harmonic a.e. equal to `⟨u_j, b⟩`; and the cubic
entry `Y_{ij} = ∫ ξ_i ξ_j² ⟨u₃, A e_i⟩` is realised as a diagonal or off-diagonal projection
pairing, with the entries of each row summing to zero.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max =>
  Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The degree-one part of a link is a.e. its first harmonic `A ξ`. -/
theorem harmonicPart_one_ae (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    harmonicPart u 1 =ᵐ[sphereMeasure (𝔼 6)] fun ξ => firstHarmonic u (ξ : 𝔼 6) := by
  have hcoord : ∀ α, ContDiffOn ℝ ∞ (homExt fun ξ => u ξ α) {0}ᶜ := fun α =>
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj α) hu
  have key : ∀ α, harmonicProj 6 1 (fun ξ => u ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => firstHarmonic u (ξ : 𝔼 6) α := by
    intro α
    obtain ⟨P, hPhom, hPharm, hPae⟩ :=
      exists_harmonicPoly_of_mem (harmonicProj_mem 6 1 (fun ξ => u ξ α))
    obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 6 P hPhom
    have hUα : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) 2 (sphereMeasure (𝔼 6)) :=
      memLp_sphere_of_continuousOn_homExt 6 (fun ξ => u ξ α) (hcoord α).continuousOn
    have hβae : harmonicProj 6 1 (fun ξ => u ξ α)
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), a⟫ := by
      filter_upwards [hPae] with ξ h; rw [h, ha]
    have hpstar : harmonicProj 6 1 (fun ξ => u ξ α)
        = (sphericalHarmonic 6 1).starProjection (hUα.toLp _) :=
      harmonicProj_of_ae_eq hUα.coeFn_toLp.symm
    have hcoef : ∀ c : 𝔼 6, ⟪c, a⟫ = firstHarmonic u c α := by
      intro c
      obtain ⟨ℓ, hℓmem, hℓae, -⟩ := exists_linear_mem (d := 6) c
      have h1 : ⟪ℓ, harmonicProj 6 1 (fun ξ => u ξ α)⟫ = ⟪c, a⟫ / 7 := by
        rw [inner_eq_integral_of_aeeq ℓ (harmonicProj 6 1 _) hℓae hβae, sphere_inner_moment]
        norm_num
      have h2 : ⟪ℓ, harmonicProj 6 1 (fun ξ => u ξ α)⟫ = firstHarmonic u c α / 7 := by
        rw [hpstar, inner_starProjection_of_mem hℓmem,
          inner_eq_integral_of_aeeq ℓ (hUα.toLp _) hℓae hUα.coeFn_toLp]
        have hb := sphere_integral_inner_mul_inner hu c (EuclideanSpace.single α 1)
        simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hb
        rw [hb]; norm_num
      have := h1.symm.trans h2
      linarith [this]
    filter_upwards [hβae] with ξ h
    rw [h, hcoef ξ]
  filter_upwards [MeasureTheory.ae_all_iff.mpr key] with ξ h
  ext α
  exact h α

/-- `η_j(b) = ∑_α b_α Π_j u_α` is a degree-`j` harmonic. -/
private theorem eta_mem (j : ℕ) (b : 𝔼 k) :
    (∑ α, b α • harmonicProj 6 j (fun ξ => u ξ α)) ∈ sphericalHarmonic 6 j :=
  Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ (b α) (harmonicProj_mem 6 j _)

/-- `η_j(b)` is a.e. the pairing `⟨u_j, b⟩`. -/
theorem eta_ae (j : ℕ) (b : 𝔼 k) :
    (⇑(∑ α, b α • harmonicProj 6 j (fun ξ => u ξ α)) : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪harmonicPart u j ξ, b⟫ := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun α => b α • harmonicProj 6 j (fun ξ => u ξ α)),
    MeasureTheory.ae_all_iff.mpr
      (fun α => Lp.coeFn_smul (b α) (harmonicProj 6 j (fun ξ => u ξ α)))] with ξ h1 h2
  rw [h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h2 α, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rfl

/-- The pairing `c ⟨u_j, b⟩` is integrable for continuous weights `c`. -/
theorem eta_integrable (j : ℕ) (b : 𝔼 k) {c : sphere (0 : 𝔼 6) 1 → ℝ}
    (hc : Continuous c) :
    Integrable (fun ξ => c ξ * ⟪harmonicPart u j ξ, b⟫) (sphereMeasure (𝔼 6)) := by
  have hcm : MemLp c 2 (sphereMeasure (𝔼 6)) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgm : MemLp (fun ξ => ⟪harmonicPart u j ξ, b⟫) 2 (sphereMeasure (𝔼 6)) :=
    (Lp.memLp (∑ α, b α • harmonicProj 6 j (fun ξ => u ξ α))).ae_eq (eta_ae j b)
  exact hcm.integrable_mul hgm

/-- The degree-one linear part is orthogonal to the degree-three part. -/
private theorem eta_orth (a : 𝔼 6) (b : 𝔼 k) :
    (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪harmonicPart u 3 ξ, b⟫ ∂(sphereMeasure (𝔼 6))) = 0 := by
  obtain ⟨ℓ, hℓmem, hℓae, -⟩ := exists_linear_mem (d := 6) a
  have h := inner_eq_integral_of_aeeq ℓ (∑ α, b α • harmonicProj 6 3 (fun ξ => u ξ α))
    hℓae (eta_ae 3 b)
  have horth0 : ⟪ℓ, ∑ α, b α • harmonicProj 6 3 (fun ξ => u ξ α)⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (show (1 : ℕ) ≠ 3 by norm_num) ⟨ℓ, hℓmem⟩
      ⟨_, eta_mem 3 b⟩
  rw [horth0] at h
  exact h.symm

/-- The core cubic pairing: `⟨ξ_p η₃(A e_q), β⟩` sees only the third moment of `β`. -/
private theorem cubic_pairing (p q r s : Fin 7) (δ : ℝ)
    {β : 𝓛 6} (hβae : (⇑β : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫ - δ) :
    ⟪sphereMul 6 (e p) (∑ α, firstHarmonic u (e q) α • harmonicProj 6 3 (fun ξ => u ξ α)), β⟫
      = ∫ ξ, ⟪(ξ : 𝔼 6), e p⟫ * (⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫)
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hae : (⇑(sphereMul 6 (e p)
        (∑ α, firstHarmonic u (e q) α • harmonicProj 6 3 (fun ξ => u ξ α)))
        : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ⟪(ξ : 𝔼 6), e p⟫ * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫ :=
    (coeFn_sphereMul 6 (e p) _).trans
      (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (eta_ae 3 (firstHarmonic u (e q))))
  rw [inner_eq_integral_of_aeeq _ β hae hβae]
  have hintA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e p⟫
      * (⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫) * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫)
      (sphereMeasure (𝔼 6)) :=
    (eta_integrable 3 (firstHarmonic u (e q))
      (c := fun ξ => ⟪(ξ : 𝔼 6), e p⟫ * (⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫)) (by fun_prop)).congr
      (by filter_upwards with ξ; ring)
  have hintB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e p⟫
      * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫) (sphereMeasure (𝔼 6)) :=
    eta_integrable 3 (firstHarmonic u (e q)) (c := fun ξ => ⟪(ξ : 𝔼 6), e p⟫) (by fun_prop)
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e p⟫
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫)
          * (⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫ - δ))
      = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e p⟫ * (⟪(ξ : 𝔼 6), e r⟫ * ⟪(ξ : 𝔼 6), e s⟫)
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫
        - δ * (⟪(ξ : 𝔼 6), e p⟫ * ⟪harmonicPart u 3 ξ, firstHarmonic u (e q)⟫) from
    funext fun ξ => by ring,
    integral_sub hintA (hintB.const_mul δ), integral_const_mul,
    eta_orth (e p) (firstHarmonic u (e q)), mul_zero, sub_zero]

/-- The cubic entry as a diagonal projection pairing. -/
theorem cubic_entry_eq1 (i j : Fin 7)
    {β : 𝓛 6} (hβae : (⇑β : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e j⟫ - 1 / 7) :
    ⟪sphereMul 6 (e i) (∑ α, firstHarmonic u (e i) α • harmonicProj 6 3 (fun ξ => u ξ α)), β⟫
      = cubicEntry u e i j := by
  rw [cubic_pairing i i j j (1 / 7) hβae, cubicEntry]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)

/-- The cubic entry as an off-diagonal projection pairing. -/
theorem cubic_entry_eq2 (i a : Fin 7)
    {β : 𝓛 6} (hβae : (⇑β : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e a⟫ - if i = a then 1 / 7 else 0) :
    ⟪sphereMul 6 (e i) (∑ α, firstHarmonic u (e a) α • harmonicProj 6 3 (fun ξ => u ξ α)), β⟫
      = cubicEntry u e a i := by
  rw [cubic_pairing i a i a (if i = a then 1 / 7 else 0) hβae, cubicEntry]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)

/-- The cubic entries of each row sum to zero. -/
theorem cubic_entry_sum_zero (i : Fin 7) :
    (∑ j, cubicEntry u e i j) = 0 := by
  have hint : ∀ j : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)
      (sphereMeasure (𝔼 6)) := fun j =>
    (eta_integrable 3 (firstHarmonic u (e i))
      (c := fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) (by fun_prop)).congr
      (by filter_upwards with ξ; ring)
  simp only [cubicEntry]
  rw [← integral_finsetSum _ (fun j _ => hint j),
    show (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
          ⟪(ξ : 𝔼 6), e i⟫ * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫ from
    funext fun ξ => by
      have hsq : (∑ j, ⟪(ξ : 𝔼 6), e j⟫ ^ 2) = 1 := by
        rw [e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp ξ.2]; norm_num
      rw [show (∑ j, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
            * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)
          = (∑ j, ⟪(ξ : 𝔼 6), e j⟫ ^ 2)
            * (⟪(ξ : 𝔼 6), e i⟫ * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫) from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring, hsq, one_mul]]
  exact eta_orth (e i) (firstHarmonic u (e i))

end HarmonicMap
