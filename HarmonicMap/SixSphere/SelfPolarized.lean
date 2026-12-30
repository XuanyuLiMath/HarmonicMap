module

public import HarmonicMap.SixSphere.SpectralIdentities
import HarmonicMap.SixSphere.SelfCubicPair
public import HarmonicMap.Link.Stress

/-!
# III.1.4. Polarized spectral identities

Use a trace-free diagonal weight in an arbitrary orthonormal basis. In particular,
the basis need not diagonalize the first harmonic. The weight is `ζ = ψ₀ / s`.
The band and Laplacian arguments below generalize EvenWeighted, SpectralInputs,
DegreeCoupling and SpectralIdentities, which treat only the length defect.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {w : Fin 7 → ℝ} {ζ : (𝔼 6) → ℝ}

local notation "𝕄ζ" => (fun j : ℕ =>
  ∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
local notation "ℕζ" => (fun j : ℕ =>
  ∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂(sphereMeasure (𝔼 6)))

private theorem polarized_continuous
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ζ ξ := by
  simp_rw [hζ]
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)

private theorem polarized_mean_zero (hw : ∑ i, w i = 0)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    ∫ ξ, ζ ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
  simp_rw [hζ]
  have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have h : ∀ i, ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := fun i => by
    simp only [sq, sphere_inner_moment, e.inner_eq_one]
    norm_num
  simp_rw [integral_const_mul, h]
  rw [← Finset.sum_mul, hw, zero_mul]

/-- Pairings of the operator `ζ` with an element without component in the reached degrees. -/
private theorem band_zero (hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)))
    (c : Fin 7 → ℝ) (i j : ℕ) (h0 : i ≠ j) (h1 : i ≠ j + 2) (h2 : j ≠ i + 2)
    (φ : Lp ℝ 2 (sphereMeasure (𝔼 6))) (hφ : φ ∈ sphericalHarmonic 6 i)
    (ψ : Lp ℝ 2 (sphereMeasure (𝔼 6))) (hψ : ψ ∈ sphericalHarmonic 6 j) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) c φ, ψ⟫ = 0 := by
  have h := starProjection_quadraticOp_eq_zero hm c hφ h0.symm h2 h1
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal] at h
  rw [real_inner_comm]
  exact h ψ hψ

/-- `∫ ζ f g` as a sum over the degrees, for smooth scalar functions. -/
private theorem polarized_band
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    {f g : (𝔼 6) → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j =>
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 j fun ξ => f ξ), harmonicProj 6 j fun ξ => g ξ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 j fun ξ => f ξ), harmonicProj 6 (j + 2) fun ξ => g ξ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 (j + 2) fun ξ => f ξ), harmonicProj 6 j fun ξ => g ξ⟫)
      (∫ ξ, ζ ξ * (f ξ * g ξ) ∂(sphereMeasure (𝔼 6))) := by
  have hF' : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => f ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 f hf.continuousOn
  have hG' : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have h := hasSum_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
    (T := quadraticOp (fun i => sphereMul 6 (e i)) w)
    (fun φ ψ => quadraticOp_symm hm _ φ ψ)
    (fun i j h0 h1 h2 φ hφ ψ hψ => band_zero hm _ i j h0 h1 h2 φ hφ ψ hψ)
    (hF'.toLp _) (hG'.toLp _)
  have h1 : ⟪quadraticOp (fun i => sphereMul 6 (e i)) w (hF'.toLp _), hG'.toLp _⟫
      = ∫ ξ, ζ ξ * (f ξ * g ξ) ∂(sphereMeasure (𝔼 6)) := by
    have hq : ⇑(quadraticOp (fun i => sphereMul 6 (e i)) w (hF'.toLp _))
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ζ ξ * f ξ := by
      filter_upwards [coeFn_quadraticOp e w (hF'.toLp _), hF'.coeFn_toLp]
        with ξ h1 h2
      rw [h1, h2, hζ ξ]
    rw [inner_eq_integral_of_aeeq _ _ hq hG'.coeFn_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    ring
  rw [h1] at h
  simp only [← harmonicProj_of_ae_eq hF'.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hG'.coeFn_toLp.symm] at h
  exact h

private theorem polarized_laplacian (hsum0 : ∑ j, w j = 0)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, ζ ξ * -Δ (homExt g) (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = 14 * ∫ ξ, ζ ξ * g ξ ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨β, hβmem, hβae, -, -⟩ := exists_quadratic_classes e
  set b : 𝓛 6 := ∑ j, w j • β j j with hb_def
  have hbmem : b ∈ sphericalHarmonic 6 2 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hβmem j j)
  have hbae : ⇑b =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ζ ξ := by
    rw [hb_def]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => w j • β j j),
      MeasureTheory.ae_all_iff.mpr fun j => Lp.coeFn_smul (w j) (β j j),
      MeasureTheory.ae_all_iff.mpr fun j => hβae j j] with ξ h1 h2 hβξ
    rw [h1]
    have hterm : ∀ j : Fin 7, (⇑(w j • β j j) : sphere (0 : 𝔼 6) 1 → ℝ) ξ
        = w j * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7) := fun j => by
      rw [h2 j, Pi.smul_apply, hβξ j, smul_eq_mul, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      hζ ξ,
      show (∑ j, w j * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7))
        = (∑ j, w j * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) - (∑ j, w j) * (1 / 7) from by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring, hsum0]
    ring
  have hh := memLp_neg_laplacian hg
  have hg2 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have hLHS : ∫ ξ, ζ ξ * -Δ (homExt g) (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = ⟪b, hh.toLp _⟫ :=
    (inner_eq_integral_of_aeeq b (hh.toLp _) hbae hh.coeFn_toLp).symm
  have hRHS : ∫ ξ, ζ ξ * g ξ ∂(sphereMeasure (𝔼 6)) = ⟪b, hg2.toLp _⟫ :=
    (inner_eq_integral_of_aeeq b (hg2.toLp _) hbae hg2.coeFn_toLp).symm
  have e1 : (sphericalHarmonic 6 2).starProjection (hh.toLp (fun ξ => -Δ (homExt g) (ξ : 𝔼 6)))
      = sphericalEigenvalue 6 2
        • (sphericalHarmonic 6 2).starProjection (hg2.toLp (fun ξ => g ξ)) := by
    rw [← harmonicProj_of_ae_eq hh.coeFn_toLp.symm, ← harmonicProj_of_ae_eq hg2.coeFn_toLp.symm,
      harmonicProj_neg_laplacian 2 hg]
  rw [hLHS, hRHS]
  calc ⟪b, hh.toLp _⟫
      = ⟪b, (sphericalHarmonic 6 2).starProjection (hh.toLp _)⟫ :=
        (inner_starProjection_of_mem hbmem _).symm
    _ = ⟪b, sphericalEigenvalue 6 2
          • (sphericalHarmonic 6 2).starProjection (hg2.toLp _)⟫ := by rw [e1]
    _ = sphericalEigenvalue 6 2 * ⟪b, (sphericalHarmonic 6 2).starProjection (hg2.toLp _)⟫ :=
        real_inner_smul_right _ _ _
    _ = sphericalEigenvalue 6 2 * ⟪b, hg2.toLp _⟫ := by rw [inner_starProjection_of_mem hbmem]
    _ = 14 * ⟪b, hg2.toLp _⟫ := by norm_num [sphericalEigenvalue]

private theorem polarized_inner
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    (i j : ℕ) :
    (∫ ξ, ζ ξ * ⟪harmonicPart u i ξ, harmonicPart u j ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 i fun η => u η α), harmonicProj 6 j fun η => u η α⟫ := by
  have hae : ∀ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 i fun η => u η α), harmonicProj 6 j fun η => u η α⟫
      = ∫ ξ, (∑ m, w m * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), e m⟫ ^ 2)
          * (harmonicProj 6 i (fun η => u η α) ξ * harmonicProj 6 j (fun η => u η α) ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) := fun α => by
    rw [inner_eq_integral_of_aeeq _ _
      (coeFn_quadraticOp e w (harmonicProj 6 i fun η => u η α))
      Filter.EventuallyEq.rfl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
        (∑ m, w m * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), e m⟫ ^ 2)
          * (harmonicProj 6 i (fun η => u η α) ξ * harmonicProj 6 j (fun η => u η α) ξ))
      (sphereMeasure (EuclideanSpace ℝ (Fin 7))) := fun α => by
    refine (L2.integrable_inner (𝕜 := ℝ)
      (quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 i fun η => u η α)) (harmonicProj 6 j fun η => u η α)).congr ?_
    filter_upwards [coeFn_quadraticOp e w
      (harmonicProj 6 i fun η => u η α)] with ξ hξ
    rw [RCLike.inner_apply, conj_trivial, hξ]; ring
  rw [Finset.sum_congr rfl fun α _ => hae α, ← integral_finsetSum _ fun α _ => hint α]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [hζ ξ, harmonicPart, harmonicPart,
    PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by
    simp only [RCLike.inner_apply, conj_trivial]; ring

/-- `𝕄ζ j = ∑_α ⟨T Π_j u_α, Π_j u_α⟩`. -/
private theorem pol_WM
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (j : ℕ) :
    𝕄ζ j = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫ := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact polarized_inner (u := u) hζ j j

/-- `ℕζ j = ∑_α ⟨T Π_j u_α, Π_{j+2} u_α⟩`. -/
private theorem pol_WP
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (j : ℕ) :
    ℕζ j = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 (j + 2) fun ξ => u ξ α⟫ := by
  exact polarized_inner (u := u) hζ j (j + 2)

/-- `∑_α ⟨T Π_{j+2} u_α, Π_j u_α⟩ = ℕζ j` (symmetry of `T`). -/
private theorem pol_WP'
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (j : ℕ) :
    (∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 (j + 2) fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫)
      = ℕζ j := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  rw [pol_WP (u := u) hζ]
  exact Finset.sum_congr rfl fun α _ =>
    (quadraticOp_symm hm _ _ _).trans (real_inner_comm _ _)

/-- `∑_α (u ξ α)² = 1` on the sphere. -/
private theorem pol_unit (hu : IsSmoothLink 6 k u) (ξ : sphere (0 : 𝔼 6) 1) :
    (∑ α, u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) = 1 := by
  have h1 : ‖u (ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have h2 := EuclideanSpace.real_norm_sq_eq (u (ξ : 𝔼 6))
  rw [h1, one_pow] at h2
  rw [show (∑ α, u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) = ∑ α, u (ξ : 𝔼 6) α ^ 2 from
    Finset.sum_congr rfl fun α _ => by ring]
  exact h2.symm

/-- The harmonic-map substitution `Π_j (|∇u|² u_α) = λ_j Π_j u_α`. -/
private theorem pol_sub (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (α : Fin (k + 1)) (j : ℕ) :
    harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
      = sphericalEigenvalue 6 j
        • harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) := by
  have hfun : (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
      = (fun ξ : sphere (0 : 𝔼 6) 1 => -Δ (homExt (fun ζ => u ζ α)) (ξ : 𝔼 6)) := by
    funext ξ
    have h := laplacian_homExt_CLM_comp_link u hu hharm (EuclideanSpace.proj α) (ξ : 𝔼 6) ξ.2
    simp only [EuclideanSpace.coe_proj, smul_eq_mul] at h
    rw [h]; ring
  rw [hfun, harmonicProj_neg_laplacian j (contDiffOn_homExt_coord hu α)]

/-- The second substitution `Π_j (-Δ(|∇u|² u_α)) = λ_j² Π_j u_α`. -/
private theorem pol_sub2 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (α : Fin (k + 1)) (j : ℕ) :
    harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 =>
        -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
      = (sphericalEigenvalue 6 j * sphericalEigenvalue 6 j)
        • harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) := by
  rw [harmonicProj_neg_laplacian j (memLp_link_components hu α).1, pol_sub hu hharm α j, smul_smul]

/-- The weighted length integrals: `∑_α ∫ ζ (u_α · (c u_α)) = ∫ ζ c`. -/
private theorem pol_keysum (hu : IsSmoothLink 6 k u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (c : (𝔼 6) → ℝ)
    (hc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => c (ξ : 𝔼 6))) :
    (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
      ∂(sphereMeasure (𝔼 6))) = ∫ ξ, ζ ξ * c (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp hcu
  have cζ := polarized_continuous hζ
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ζ (ξ : 𝔼 6) * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcα α).mul (hc.mul (hcα α))))
  rw [← integral_finsetSum _ (fun α _ => hint α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [show (∑ α, ζ (ξ : 𝔼 6) * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      = ζ (ξ : 𝔼 6) * c (ξ : 𝔼 6) * ∑ α, (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring, pol_unit hu ξ, mul_one]

/-- `∑_α ∫ ζ u_α² = 0`. -/
private theorem pol_V1 (hu : IsSmoothLink 6 k u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) ∂(sphereMeasure (𝔼 6))) = 0 := by
  have hζ0 := polarized_mean_zero hw hζ
  have h := pol_keysum hu hζ (fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul, mul_one] at h
  rw [h, hζ0]

/-- `∑_α ∫ ζ (u_α (|∇u|² u_α)) = ∫ |∇u|² ζ`. -/
private theorem pol_V2 (hu : IsSmoothLink 6 k u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    (∑ α, ∫ ξ, ζ ξ
        * (u (ξ : 𝔼 6) α * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
        ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)) := by
  have hcen : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  rw [pol_keysum hu hζ (gradNormSq (homExt u)) hcen]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)

/-- The degree-three value: `∑_α (∫ ζ u_α w'_α - ∫ ζ w_α²) = 14 ∫ |∇u|² ζ`. -/
private theorem pol_V3 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α
          * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
          ∂(sphereMeasure (𝔼 6)))
        - (∑ α, ∫ ξ, ζ ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
            * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))
      = 14 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)) := by
  have hcen : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp hcu
  have cζ := polarized_continuous hζ
  have hCDen : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)
  have hintA : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ζ (ξ : 𝔼 6)
      * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcα α).mul
      (continuous_sphere_of_continuousOn
        ((continuousOn_laplacian_of_contDiffOn (memLp_link_components hu α).1
          isOpen_compl_singleton).neg))))
  have hintB : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ζ (ξ : 𝔼 6)
      * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
        * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcen.mul (hcα α)).mul (hcen.mul (hcα α))))
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, ζ (ξ : 𝔼 6)
        * (u (ξ : 𝔼 6) α * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6)))
        - (∑ α, ζ (ξ : 𝔼 6) * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
          * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      = ζ (ξ : 𝔼 6) * -Δ (homExt (gradNormSq (homExt u))) (ξ : 𝔼 6) := fun ξ => by
    have hc3 := sum_mul_laplacian_energy hu hharm ξ.2
    have hu1 := pol_unit hu ξ
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ α, u (ξ : 𝔼 6) α
          * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
          = -(∑ α, u (ξ : 𝔼 6) α
            * Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6)) from by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ => by ring, hc3,
      show (∑ α, (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
            * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
          = gradNormSq (homExt u) (ξ : 𝔼 6) ^ 2 * ∑ α, u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring, hu1, mul_one]
    ring
  have key : (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
        ∂(sphereMeasure (𝔼 6)))
      - (∑ α, ∫ ξ, ζ ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
          * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ζ ξ * -Δ (homExt (gradNormSq (homExt u))) (ξ : 𝔼 6)
        ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_finsetSum _ (fun α _ => hintA α), ← integral_finsetSum _ (fun α _ => hintB α),
      ← integral_sub (integrable_finsetSum Finset.univ (fun α _ => hintA α))
        (integrable_finsetSum Finset.univ (fun α _ => hintB α))]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [key, polarized_laplacian hw hζ (g := gradNormSq (homExt u)) hCDen]
  exact congrArg (14 * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring))

/-- Summability of the weighted and eigenvalue-weighted masses. -/
private theorem pol_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    Summable (𝕄ζ)
      ∧ Summable (fun j => sphericalEigenvalue 6 j * 𝕄ζ j) := by
  have hΦsum : ∀ α : Fin (k + 1), Summable (fun j =>
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫) := fun α => by
    have hU := (memLp_link_components hu α).2.1
    have h := summable_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) w) 0
      (hU.toLp (fun ξ => u ξ α)) (hU.toLp (fun ξ => u ξ α))
    simp only [Nat.add_zero] at h
    exact h.congr fun j => by rw [← harmonicProj_of_ae_eq hU.coeFn_toLp.symm]
  have hΦWsum : ∀ α : Fin (k + 1), Summable (fun j => sphericalEigenvalue 6 j
      * ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫) := fun α => by
    have hU := (memLp_link_components hu α).2.1
    have hW := (memLp_link_components hu α).2.2.1
    have h := summable_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) w) 0
      (hU.toLp (fun ξ => u ξ α)) (hW.toLp (fun ξ => gradNormSq (homExt u) ξ * u ξ α))
    simp only [Nat.add_zero] at h
    refine h.congr fun j => ?_
    rw [← harmonicProj_of_ae_eq hU.coeFn_toLp.symm, ← harmonicProj_of_ae_eq hW.coeFn_toLp.symm,
      pol_sub hu hharm α j, real_inner_smul_right]
  refine ⟨?_, ?_⟩
  · rw [show 𝕄ζ = fun j => ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i))
        w (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫
      from funext (pol_WM (u := u) hζ)]
    exact (hasSum_sum (fun α (_ : α ∈ Finset.univ) => (hΦsum α).hasSum)).summable
  · rw [show (fun j => sphericalEigenvalue 6 j * 𝕄ζ j)
        = fun j => ∑ α, sphericalEigenvalue 6 j * ⟪quadraticOp (fun i => sphereMul 6 (e i))
          w (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫
      from funext fun j => by rw [pol_WM (u := u) hζ j, Finset.mul_sum]]
    exact (hasSum_sum (fun α (_ : α ∈ Finset.univ) => (hΦWsum α).hasSum)).summable

/-- `∑_j (M_j + 2 N_j) = ∫ ζ = 0`. -/
private theorem pol_S1 (hu : IsSmoothLink 6 k u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => 𝕄ζ j + 2 * ℕζ j) 0 := by
  have c : HasSum (fun j => 𝕄ζ j + 2 * ℕζ j)
      (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α)
        ∂(sphereMeasure (𝔼 6))) := by
    refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) => polarized_band hζ
      (contDiffOn_homExt_coord hu α) (contDiffOn_homExt_coord hu α))).congr_fun fun j => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pol_WM (u := u) hζ j,
      ← pol_WP (u := u) hζ j, pol_WP' (u := u) hζ j]; ring
  rwa [pol_V1 hu hw hζ] at c

/-- `∑_j (λ_j M_j + (λ_j + λ_{j+2}) N_j) = ∫ |∇u|² ζ`. -/
private theorem pol_S2 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => sphericalEigenvalue 6 j * 𝕄ζ j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * ℕζ j)
      (∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) := by
  have c : HasSum (fun j => sphericalEigenvalue 6 j * 𝕄ζ j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * ℕζ j)
      (∑ α, ∫ ξ, ζ ξ
        * (u (ξ : 𝔼 6) α * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
        ∂(sphereMeasure (𝔼 6))) := by
    refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) => polarized_band hζ
      (contDiffOn_homExt_coord hu α) (memLp_link_components hu α).1)).congr_fun fun j => ?_
    simp only [pol_sub hu hharm, real_inner_smul_right]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← pol_WM (u := u) hζ j, ← pol_WP (u := u) hζ j, pol_WP' (u := u) hζ j]; ring
  rwa [pol_V2 hu hζ] at c

/-- The degree-three `(u, w')` sum. -/
private theorem pol_uw' (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => sphericalEigenvalue 6 j * sphericalEigenvalue 6 j * 𝕄ζ j
        + (sphericalEigenvalue 6 j * sphericalEigenvalue 6 j
          + sphericalEigenvalue 6 (j + 2) * sphericalEigenvalue 6 (j + 2)) * ℕζ j)
      (∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
        ∂(sphereMeasure (𝔼 6))) := by
  have hCDw' : ∀ α : Fin (k + 1), ContDiffOn ℝ ∞
      (homExt (fun ζ => -Δ (homExt (fun ζ' => gradNormSq (homExt u) ζ' * u ζ' α)) ζ)) {0}ᶜ :=
    fun α => contDiffOn_homExt_of_contDiffOn
      ((contDiffOn_laplacian (memLp_link_components hu α).1 isOpen_compl_singleton).neg)
  refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) =>
    polarized_band hζ (contDiffOn_homExt_coord hu α) (hCDw' α))).congr_fun fun j => ?_
  simp only [pol_sub2 hu hharm, real_inner_smul_right]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← pol_WM (u := u) hζ j, ← pol_WP (u := u) hζ j, pol_WP' (u := u) hζ j]; ring

/-- The degree-three `(w, w)` sum. -/
private theorem pol_ww (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => sphericalEigenvalue 6 j * sphericalEigenvalue 6 j * 𝕄ζ j
        + 2 * (sphericalEigenvalue 6 j * sphericalEigenvalue 6 (j + 2)) * ℕζ j)
      (∑ α, ∫ ξ, ζ ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
        * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6))) := by
  refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) =>
    polarized_band hζ (memLp_link_components hu α).1
      (memLp_link_components hu α).1)).congr_fun fun j => ?_
  simp only [pol_sub hu hharm, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [← pol_WM (u := u) hζ j, ← pol_WP (u := u) hζ j, pol_WP' (u := u) hζ j]; ring

/-- `∑_j (λ_{j+2} - λ_j)² N_j = 14 ∫ |∇u|² ζ`. -/
private theorem pol_S3 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * ℕζ j)
      (14 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) := by
  have c : HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * ℕζ j)
      ((∑ α, ∫ ξ, ζ ξ * (u (ξ : 𝔼 6) α
          * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
          ∂(sphereMeasure (𝔼 6)))
        - (∑ α, ∫ ξ, ζ ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
            * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))) :=
    ((pol_uw' hu hharm hζ).sub (pol_ww hu hharm hζ)).congr_fun fun j => by ring
  rwa [pol_V3 hu hharm hw hζ] at c

/-- The five weighted spectral identities (`main.tex` lines 3017–3030): for a harmonic link the
weighted masses `M_j = ∫ ζ |u_j|²` and pairs `N_j = ∫ ζ u_j · u_{j+2}` satisfy
`∑ (M_j + 2 N_j) = 0`, `∑ (λ_j M_j + (λ_j + λ_{j+2}) N_j) = ∫ |∇u|² ζ`, and
`∑ (λ_{j+2} - λ_j)² N_j = 14 ∫ |∇u|² ζ`, with both series summable. -/
theorem polarized_raw_identities (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    Summable (𝕄ζ) ∧
    Summable (fun j => sphericalEigenvalue 6 j * 𝕄ζ j) ∧
    HasSum (fun j => 𝕄ζ j + 2 * ℕζ j) 0 ∧
    HasSum (fun j => sphericalEigenvalue 6 j * 𝕄ζ j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * ℕζ j)
      (∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) ∧
    HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * ℕζ j)
      (14 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) :=
  ⟨(pol_summable hu hharm hζ).1, (pol_summable hu hharm hζ).2, pol_S1 hu hw hζ,
    pol_S2 hu hharm hζ, pol_S3 hu hharm hw hζ⟩

/-- `∑_j (0.4 λ_j + 2.1) M_j = -0.3 K`, with `K = ∫ |∇u|² ζ`. -/
theorem polarized_raw_Ra (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * 𝕄ζ j)
      (-(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := polarized_raw_identities hu hharm hw hζ
  have h := (((hS2.mul_left 8).sub hS3).add (hS1.mul_left 42)).mul_left (1 / 20)
  have c := h.congr_fun (g := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * 𝕄ζ j)
    fun j => by simp only [sphericalEigenvalue]; push_cast; ring
  rwa [show (1 / 20 : ℝ)
      * ((8 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))
        - 14 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)))
        + 42 * 0)
      = -(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)))
      from by ring] at c

/-- `∑_j (13 (λ_j - 24) M_j + 18 (c_j - 22) N_j) = 6 K`, with `K = ∫ |∇u|² ζ`. -/
theorem polarized_raw_Rb (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * 𝕄ζ j)
        + 18 * ((cDegree j - 22) * ℕζ j))
      (6 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := polarized_raw_identities hu hharm hw hζ
  have h := ((hS2.mul_left 13).sub (hS3.mul_left (1 / 2))).sub (hS1.mul_left 312)
  have c := h.congr_fun (g := fun j => 13 * ((sphericalEigenvalue 6 j - 24) * 𝕄ζ j)
      + 18 * ((cDegree j - 22) * ℕζ j))
    fun j => by simp only [sphericalEigenvalue, cDegree]; push_cast; ring
  rwa [show (13 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))
        - 1 / 2 * (14 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))))
        - 312 * 0
      = 6 * ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6)) from by ring]
    at c

local notation "𝓜ζ" => (fun j : ℕ =>
  ite (j = 1) (0 : ℝ) (𝕄ζ j / (linkEnergy u - 6)))
local notation "𝓝ζ" => (fun j : ℕ =>
  ite (j = 1) (0 : ℝ) (ℕζ j / (linkEnergy u - 6)))
local notation "𝓶ζ" => (9 / 2 * firstHarmonicMass u *
  (∫ ξ, ζ ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / (linkEnergy u - 6))
local notation "𝓴ζ" => ((∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) /
  (linkEnergy u - 6))

/-- The degree-one diagonal term for the polarized weight. -/
theorem polarized_mass_one (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) (hw : ∑ i, w i = 0)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    𝕄ζ 1 = -(firstHarmonicMass u *
      ∫ ξ, ζ ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ := polarized_continuous hζ
  have cl : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have im : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ζ ξ * lengthDefect u ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cζ.mul cl)
  have iz := integrable_sphere_of_continuous 6 _ cζ
  have he : 𝕄ζ 1 = ∫ ξ, firstHarmonicMass u *
      (ζ ξ - ζ ξ * lengthDefect u ξ) ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae ?_
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    rw [hξ]
    linear_combination (-ζ ξ) * firstHarmonicMass_sub_normSq_eq hs ξ
  rw [he, integral_const_mul, integral_sub iz im, polarized_mean_zero hw hζ]
  ring

private theorem erase_one_summable {f : ℕ → ℝ} (hf : Summable f) (t : ℝ) :
    Summable (fun j => if j = 1 then 0 else f j / t) := by
  refine ((hf.hasSum.sub (hasSum_ite_eq 1 (f 1))).div_const t).summable.congr fun j => ?_
  by_cases hj : j = 1
  · subst j
    simp
  · simp [hj]

/-- Each series used in (S) and (S1) converges separately, including the series
of pairs with the quadratic weight `cDegree`. -/
theorem polarized_spectral_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    Summable 𝓜ζ ∧ Summable (fun j => sphericalEigenvalue 6 j * 𝓜ζ j) ∧
    Summable 𝓝ζ ∧ Summable (fun j => cDegree j * 𝓝ζ j) := by
  obtain ⟨hM, hL, h₁, -, h₃⟩ := polarized_raw_identities hu hharm hw hζ
  have hN : Summable (ℕζ) :=
    ((h₁.summable.sub hM).mul_left (1 / 2)).congr fun j => by ring
  have hC : Summable (fun j => cDegree j * ℕζ j) := by
    refine ((h₃.summable.sub (hN.mul_left 324)).mul_left (1 / 16)).congr fun j => ?_
    simp only [sphericalEigenvalue, cDegree]
    push_cast
    ring
  let t := linkEnergy u - 6
  refine ⟨erase_one_summable hM t, ?_, erase_one_summable hN t, ?_⟩
  · refine (erase_one_summable hL t).congr fun j => ?_
    simp only [t, mul_ite, mul_zero, mul_div_assoc]
  · refine (erase_one_summable hC t).congr fun j => ?_
    simp only [t, mul_ite, mul_zero, mul_div_assoc]

/-- Pass a raw identity to the normalized coefficients, retaining the pair at degree one. -/
private theorem normalized_polarized_sum (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    (A B : ℕ → ℝ) (C : ℝ)
    (h : HasSum (fun j => A j * 𝕄ζ j + B j * ℕζ j) C) :
    HasSum (fun j => A j * 𝓜ζ j + B j * 𝓝ζ j)
      (C / (linkEnergy u - 6) + A 1 * (2 / 9 * 𝓶ζ)
        - B 1 * (ℕζ 1 / (linkEnergy u - 6))) := by
  let t := linkEnergy u - 6
  have h' := (h.sub (hasSum_ite_eq 1 (A 1 * 𝕄ζ 1 + B 1 * ℕζ 1))).div_const t
  rw [show C / (linkEnergy u - 6) + A 1 * (2 / 9 * 𝓶ζ)
        - B 1 * (ℕζ 1 / (linkEnergy u - 6))
      = (C - (A 1 * 𝕄ζ 1 + B 1 * ℕζ 1)) / t by
    rw [polarized_mass_one hu hs hw hζ]
    dsimp only [t]
    ring]
  refine h'.congr_fun fun j => ?_
  by_cases hj : j = 1
  · subst j
    simp
  · simp [t, hj, add_div, mul_div_assoc]

/-- **III.1.4, (S).** Both identities for a polarized multiplier, with
`m = (9/2)s ∫ ζ (1 - |V|²) / t` and `k = ∫ |∇u|² ζ / t`. -/
theorem polarized_spectral_identities (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    𝓶ζ = (∑' j, (7 / 4 * sphericalEigenvalue 6 j - 6) * 𝓜ζ j)
        + 3 / 2 * ∑' j, cDegree j * 𝓝ζ j ∧
    𝓴ζ = 9 / 2 * (∑' j, (sphericalEigenvalue 6 j - 6) * 𝓜ζ j)
        + 5 * ∑' j, cDegree j * 𝓝ζ j := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := polarized_raw_identities hu hharm hw hζ
  obtain ⟨hM, hL, -, hC⟩ := polarized_spectral_summable hu hharm hw hζ
  constructor
  · have h := normalized_polarized_sum hu hs hw hζ (fun j => 7 / 4 * sphericalEigenvalue 6 j - 6)
        (fun j => 3 / 2 * cDegree j) 0 (by
      have h := ((h₂.mul_left (7 / 4)).sub (h₁.mul_left 6)).sub (h₃.mul_left (1 / 8))
      convert h.congr_fun (g := fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * 𝕄ζ j
        + 3 / 2 * cDegree j * ℕζ j) (fun j => by
          simp only [sphericalEigenvalue, cDegree]
          push_cast
          ring) using 1
      ring)
    have hA : Summable (fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * 𝓜ζ j) :=
      ((hL.mul_left (7 / 4)).sub (hM.mul_left 6)).congr fun j => by ring
    have h' := (hA.hasSum.add (hC.hasSum.mul_left (3 / 2))).congr_fun
      (g := fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * 𝓜ζ j
        + 3 / 2 * cDegree j * 𝓝ζ j) fun j => by ring
    have h'' := h.unique h'
    norm_num only [zero_div, zero_add, mul_zero, zero_mul, add_zero, sub_zero,
      show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue],
      show cDegree 1 = 0 by norm_num [cDegree]] at h''
    linarith only [h'']
  · let K := ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))
    have h := normalized_polarized_sum hu hs hw hζ
        (fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6)) (fun j => 5 * cDegree j) K (by
      have h := ((h₂.mul_left (9 / 2)).sub (h₁.mul_left 27)).sub (h₃.mul_left (1 / 4))
      convert h.congr_fun (g := fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6) * 𝕄ζ j
        + 5 * cDegree j * ℕζ j) (fun j => by
          simp only [sphericalEigenvalue, cDegree]
          push_cast
          ring) using 1
      dsimp only [K]
      ring)
    have hA : Summable (fun j => (sphericalEigenvalue 6 j - 6) * 𝓜ζ j) :=
      (hL.sub (hM.mul_left 6)).congr fun j => by ring
    have h' := ((hA.hasSum.mul_left (9 / 2)).add (hC.hasSum.mul_left 5)).congr_fun
      (g := fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6) * 𝓜ζ j
        + 5 * cDegree j * 𝓝ζ j) fun j => by ring
    have h'' := h.unique h'
    norm_num only [zero_div, zero_add, mul_zero, zero_mul, add_zero, sub_zero,
      show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue],
      show cDegree 1 = 0 by norm_num [cDegree]] at h''
    exact h''

/-- **III.1.4, (S1).** The cubic term is `P₃ = 9 ∫ ζ u₁ · u₃ / t`.
The degree-three coefficients in the second line vanish separately. -/
theorem polarized_spectral_cubic (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    𝓶ζ - 0.3 * 𝓴ζ = (∑' j, (0.4 * sphericalEigenvalue 6 j + 2.1) * 𝓜ζ j) ∧
    9 * (ℕζ 1 / (linkEnergy u - 6)) = 13 / 11 * 𝓶ζ - 3 / 22 * 𝓴ζ
        + 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * 𝓜ζ j)
        + 9 / 22 * ∑' j, (cDegree j - 22) * 𝓝ζ j := by
  let K := ∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))
  have hL₁ : sphericalEigenvalue 6 1 = 6 := by norm_num [sphericalEigenvalue]
  constructor
  · have h := normalized_polarized_sum hu hs hw hζ
        (fun j => 0.4 * sphericalEigenvalue 6 j + 2.1) (fun _ => 0) _
        ((polarized_raw_Ra hu hharm hw hζ).congr_fun fun j => by ring)
    simp only [zero_mul, add_zero, sub_zero, hL₁] at h
    rw [h.tsum_eq]
    change 𝓶ζ - 0.3 * (K / (linkEnergy u - 6))
      = -(0.3 * K) / (linkEnergy u - 6) + _ * (2 / 9 * 𝓶ζ)
    ring
  · obtain ⟨hM, hL, hN, hC⟩ := polarized_spectral_summable hu hharm hw hζ
    have hA : Summable (fun j => (sphericalEigenvalue 6 j - 24) * 𝓜ζ j) :=
      (hL.sub (hM.mul_left 24)).congr fun j => by ring
    have hB : Summable (fun j => (cDegree j - 22) * 𝓝ζ j) :=
      (hC.sub (hN.mul_left 22)).congr fun j => by ring
    have h := normalized_polarized_sum hu hs hw hζ
        (fun j => 13 * (sphericalEigenvalue 6 j - 24)) (fun j => 18 * (cDegree j - 22)) _
        ((polarized_raw_Rb hu hharm hw hζ).congr_fun fun j => by ring)
    have h' := ((hA.hasSum.mul_left 13).add (hB.hasSum.mul_left 18)).congr_fun
      (g := fun j => 13 * (sphericalEigenvalue 6 j - 24) * 𝓜ζ j
        + 18 * (cDegree j - 22) * 𝓝ζ j) fun j => by ring
    have h'' := h.unique h'
    rw [hL₁, show cDegree 1 = 0 by norm_num [cDegree], mul_div_assoc 6,
      show K / (linkEnergy u - 6) = 𝓴ζ from rfl] at h''
    linear_combination h'' / 44

private theorem pol_band_sum_degree_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {P Q : ℕ → H} (h0 : ∀ j, j ≠ 1 → P j = 0) (h1 : P 1 = Q 1)
    {a : ℝ} (h : HasSum (fun j => ⟪T (P j), Q j⟫ + ⟪T (P j), Q (j + 2)⟫
      + ⟪T (P (j + 2)), Q j⟫) a) :
    a = ⟪T (Q 1), Q 1⟫ + ⟪T (Q 1), Q 3⟫ := by
  have hsum := h.unique (hasSum_single 1 fun j hj => by
    simp [h0 j hj, h0 (j + 2) (by omega)])
  rw [hsum, h1, h0 (1 + 2) (by decide), map_zero, inner_zero_left, add_zero]

private theorem pol_cubic_coord_first (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 1 (fun ξ => firstHarmonic u ξ α) = harmonicProj 6 1 (fun ξ => u ξ α) := by
  have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] harmonicProj 6 1 (fun ξ => u ξ α) := by
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    exact congrArg (fun v : 𝔼 k => v α) hξ.symm
  rw [harmonicProj_of_ae_eq hae]
  exact Submodule.starProjection_eq_self_iff.mpr (harmonicProj_mem 6 1 _)

private theorem pol_cubic_coord_ne_one (u : (𝔼 6) → 𝔼 k) (α : Fin (k + 1)) (j : ℕ) (hj : j ≠ 1) :
    harmonicProj 6 j (fun ξ => firstHarmonic u ξ α) = 0 := by
  have h : ∀ ξ : 𝔼 6, firstHarmonic u ξ α =
      ⟪ξ, (firstHarmonic u).adjoint (EuclideanSpace.single α 1)⟫ := fun ξ => by
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]
    simp
  simp_rw [h]
  exact harmonicProj_inner_linear _ hj

/-- The degree selection rule for a single coordinate of `v = A ξ`. -/
private theorem pol_cubic_pair_coord (hu : IsSmoothLink 6 k u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (α : Fin (k + 1)) :
    (∫ ξ, ζ ξ * (firstHarmonic u ξ α * u ξ α) ∂(sphereMeasure (𝔼 6)))
      = ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 1 fun ξ => u ξ α), harmonicProj 6 1 fun ξ => u ξ α⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) w
          (harmonicProj 6 1 fun ξ => u ξ α), harmonicProj 6 3 fun ξ => u ξ α⟫ := by
  have hv : ContDiffOn ℝ ∞ (homExt fun ξ => firstHarmonic u ξ α) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn
      ((EuclideanSpace.proj α).contDiff.comp (firstHarmonic u).contDiff).contDiffOn
  exact pol_band_sum_degree_one (P := fun j => harmonicProj 6 j fun ξ => firstHarmonic u ξ α)
    (Q := fun j => harmonicProj 6 j fun ξ => u ξ α)
    (T := quadraticOp (fun i => sphereMul 6 (e i)) w)
    (pol_cubic_coord_ne_one u α) (pol_cubic_coord_first hu α)
    (polarized_band hζ (f := fun ξ => firstHarmonic u ξ α) (g := fun ξ => u ξ α)
      hv (contDiffOn_homExt_coord hu α))

/-- `∫ ζ u · v = ∫ ζ |v|² + ∫ ζ v · u₃`, by the quadratic selection rule. -/
private theorem polarized_inner_first (hu : IsSmoothLink 6 k u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    (∫ ξ, ζ ξ * ⟪u ξ, firstHarmonic u ξ⟫ ∂(sphereMeasure (𝔼 6)))
      = 𝕄ζ 1 + ℕζ 1 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cζ := polarized_continuous hζ
  have hi : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ζ ξ * (firstHarmonic u ξ α * u ξ α)) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul (((EuclideanSpace.proj α).continuous.comp cv).mul
      ((EuclideanSpace.proj α).continuous.comp cu)))
  rw [pol_WM (u := u) hζ 1, pol_WP (u := u) hζ 1,
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun α _ => (pol_cubic_pair_coord hu hζ α).symm),
    ← integral_finsetSum _ (fun α _ => hi α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]

/-- The two cubic expressions with the same weight, as in (LS). -/
theorem polarized_cubic_pair (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    𝓶ζ - 9 / (2 * (linkEnergy u - 6)) *
        (∫ ξ, ζ ξ * ‖u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 9 * (ℕζ 1 / (linkEnergy u - 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cζ := polarized_continuous hζ
  have iz := integrable_sphere_of_continuous 6 _ cζ
  have ip : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ζ ξ * ⟪u ξ, firstHarmonic u ξ⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cζ.mul (cu.inner cv))
  have im : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ζ ξ * ‖firstHarmonic u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cζ.mul (cv.norm.pow 2))
  have hM : (∫ ξ, ζ ξ * ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = 𝕄ζ 1 := by
    refine integral_congr_ae ?_
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    rw [hξ]
  have he : (∫ ξ, ζ ξ * ‖u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) =
      ∫ ξ, ζ ξ - 2 * (ζ ξ * ⟪u ξ, firstHarmonic u ξ⟫) + ζ ξ * ‖firstHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]
    ring
  have idiff : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ζ ξ - 2 * (ζ ξ * ⟪u ξ, firstHarmonic u ξ⟫)) (sphereMeasure (𝔼 6)) :=
    iz.sub (ip.const_mul 2)
  rw [he, integral_add idiff im, integral_sub iz (ip.const_mul 2),
    integral_const_mul, polarized_mean_zero hw hζ, hM, polarized_inner_first hu hζ,
    polarized_mass_one hu hs hw hζ, div_mul_eq_div_div]
  ring


/-- The fourth moment `∫ ξ_i² ξ_j² = (1 + 2 δ_{ij}) / 63`. -/
private theorem polarized_moment4 (i j : Fin 7) :
    (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63 := by
  have h := sphere_inner_sq_mul_inner_sq (e.norm_eq_one i) (e j)
  have hnorm : ‖e j‖ ^ 2 = 1 := by rw [e.norm_eq_one j]; norm_num
  have hinner : ⟪e j, e i⟫ ^ 2 = (if i = j then (1 : ℝ) else 0) := by
    rw [e.inner_eq_ite j i]
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · norm_num
  rw [hnorm, hinner] at h
  push_cast at h
  linarith [h]

/-- The double fourth-moment integral. -/
private theorem polarized_double_moment (c : Fin 7 → Fin 7 → ℝ) :
    (∫ ξ, (∑ i, ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
      ∂(sphereMeasure (𝔼 6)))
      = ∑ i, ∑ j, c i j * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63) := by
  have hintj : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (sphereMeasure (𝔼 6)) := fun i j =>
    integrable_sphere_of_continuous 6 _ (by fun_prop)
  have hinti : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
      (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _ (by fun_prop)
  rw [integral_finsetSum _ (fun i _ => hinti i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hintj i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, polarized_moment4]


/-- Polarizing the identity `(9/2) ∫ ζ² = d` in the singular frame. -/
theorem polarized_cross_moment {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hw : ∑ i, w i = 0)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    9 / 2 * (∫ ξ, ζ ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
      = (∑ i, w i * (1 - x i)) / 7 := by
  have hq : (fun ξ : sphere (0 : 𝔼 6) 1 => ζ ξ * lengthDefect u ξ) =
      fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ∑ j, ((1 - x i) * w j) *
        (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) := by
    funext ξ
    rw [hζ ξ, lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2), mul_comm,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq, polarized_double_moment, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, ((1 - x i) * w j) * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63)
      = (1 - x i) / 63 * w j + (if i = j then 2 * ((1 - x i) * w j) / 63 else 0) :=
    fun j => by split <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ i)]
  ring

/-- Stress formula for `k` with any trace-free weight. For (LS), take `w i = -r i`. -/
theorem polarized_stress (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hw : ∑ i, w i = 0) (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) :
    𝓴ζ = -(2 / (5 * (linkEnergy u - 6))) *
      ∑ i, w i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hG : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      w i * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)) (sphereMeasure (𝔼 6)) :=
    fun _ => integrable_sphere_of_continuous 6 _ (continuous_const.mul
      (hG.mul ((continuous_subtype_val.inner continuous_const).pow 2)))
  have he : (∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂(sphereMeasure (𝔼 6))) =
      ∑ i, w i * ((linkEnergy u - 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (𝔼 6))) / 5) := by
    have hq : (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * ζ ξ) =
        fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, w i *
          (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) := by
      funext ξ
      rw [hζ ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [hq, integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    refine congrArg (w i * ·) ?_
    have h := conformalField_stress hu hharm (e i)
    rw [e.norm_eq_one i] at h
    push_cast at h
    rw [linkEnergy]
    linarith only [h]
  have hsplit : (∑ i, w i * ((linkEnergy u - 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
      ∂(sphereMeasure (𝔼 6))) / 5)) =
      (∑ i, w i) * linkEnergy u / 5 - 2 / 5 *
      (∑ i, w i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, hsplit, hw, div_mul_eq_div_div]
  ring

/-- Swap a coordinate sum past a weighted finite sum (real-valued, so cheap). -/
private theorem sum_comm_mul {ι : Type*} [Fintype ι] (s : Finset ℕ) (c : ℕ → ℝ) (f : ι → ℕ → ℝ) :
    (∑ a : ι, ∑ i ∈ s, c i * f a i) = ∑ i ∈ s, c i * ∑ a : ι, f a i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Sum a family of tridiagonal partial-sum inequalities over the coordinates (real-valued). -/
private theorem pol_sum_coords {ι : Type*} [Fintype ι] (n : ℕ) (p κ : ℕ → ℝ)
    (D O : ι → ℕ → ℝ) (Dcl Ocl : ℕ → ℝ)
    (hA : ∀ a, 0 ≤ (∑ i ∈ Finset.range (n + 1), p i * D a i)
      + 2 * ∑ i ∈ Finset.range n, κ i * O a i)
    (hD : ∀ i, (∑ a, D a i) = Dcl i) (hO : ∀ i, (∑ a, O a i) = Ocl i) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), p i * Dcl i)
      + 2 * ∑ i ∈ Finset.range n, κ i * Ocl i := by
  have h := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => hA a)
  rw [Finset.sum_add_distrib, sum_comm_mul, ← Finset.mul_sum, sum_comm_mul] at h
  simp_rw [hD, hO] at h
  exact h

/-- The band operators resolve the identity: `∑ ⟨m_i φ, m_i ψ⟩ = ⟨φ, ψ⟩`. -/
private theorem pol_hmap (φ ψ : 𝓛 6) :
    (∑ i, ⟪sphereMul 6 (e i) φ, sphereMul 6 (e i) ψ⟫) = ⟪φ, ψ⟫ := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  conv_rhs => rw [← sum_sphereMul_basis e φ]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => ((hm i).symm _ _).symm

/-- `0 < λ_{2i+5} - 24`. -/
private theorem pol_hp (i : ℕ) : (0 : ℝ) < sphericalEigenvalue 6 (2 * i + 5) - 24 := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  simp only [sphericalEigenvalue]; push_cast; nlinarith [hi]

local notation "𝓙" => (fun i : ℕ => 2 * i + 5)
local notation "𝓟" => (fun i : ℕ => sphericalEigenvalue 6 (𝓙 i) - 24)
local notation "𝓚" => (fun i : ℕ => 9 / 13 * (cDegree (𝓙 i) - 22))
local notation "𝓣" => (fun z : Fin 7 → ℝ => quadraticOp (fun i => sphereMul 6 (e i)) z)
local notation "𝓤" => (fun i : ℕ => fun α : Fin (k + 1) =>
  harmonicProj 6 (𝓙 i) (fun ξ => u ξ α))

private theorem pol_corr (i : ℕ) :
    (𝓚 i) ^ 2 ≤ 0.70 ^ 2 * (𝓟 i * 𝓟 (i + 1)) := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  simp only [cDegree, sphericalEigenvalue]
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem pol_psd {y : Fin 7 → ℝ} (hy : ∀ i, 0 ≤ y i)
    {a : ℝ} (ha : ∀ i, (a * 𝓚 i) ^ 2 ≤ 𝓟 i * 𝓟 (i + 1))
    {D O : ℕ → ℝ} (hD : ∀ i, (∑ α, ⟪𝓣 y (𝓤 i α), 𝓤 i α⟫) = D i)
    (hO : ∀ i, (∑ α, ⟪𝓣 y (𝓤 i α), 𝓤 (i + 1) α⟫) = O i) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), 𝓟 i * D i)
      + 2 * ∑ i ∈ Finset.range n, (a * 𝓚 i) * O i := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hpos : ∀ φ, 0 ≤ ⟪𝓣 y φ, φ⟫ := fun φ => by
    rw [inner_quadraticOp hm]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hy i)
      (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
  apply pol_sum_coords n 𝓟 (fun i => a * 𝓚 i)
    (fun α i => ⟪𝓣 y (𝓤 i α), 𝓤 i α⟫) (fun α i => ⟪𝓣 y (𝓤 i α), 𝓤 (i + 1) α⟫)
    D O _ hD hO
  intro α
  exact tridiagonal_nonneg (v := fun i => 𝓤 i α)
    (p := 𝓟) (κ := fun i => a * 𝓚 i) (quadraticOp_symm hm y) hpos
    (fun i j hij => band_zero hm y (2 * i + 5) (2 * j + 5)
      (by omega) (by omega) (by omega) _ (harmonicProj_mem _ _ _) _ (harmonicProj_mem _ _ _))
    pol_hp ha n

private theorem pol_identity_diag (i : ℕ) : (∑ α, ⟪𝓤 i α, 𝓤 i α⟫) = degreeMass u (𝓙 i) := by
  simp only [real_inner_self_eq_norm_sq, degreeMass_eq]

private theorem pol_identity_off (i : ℕ) : (∑ α, ⟪𝓤 i α, 𝓤 (i + 1) α⟫) = 0 := by
  refine Finset.sum_eq_zero fun α _ => ?_
  exact sphericalHarmonic_orthogonalFamily 6 (show 2 * i + 5 ≠ 2 * (i + 1) + 5 by omega)
    ⟨_, harmonicProj_mem _ _ _⟩ ⟨_, harmonicProj_mem _ _ _⟩

private theorem pol_transfer {A : Type*} {T X W : A → A → ℝ}
    {φ ψ : Fin (k + 1) → A} {a b d o p r s : ℝ} {I : A → A → ℝ}
    (he : ∀ v z, T v z = W v z - b * I v z + a * X v z)
    (hD : (∑ α, W (φ α) (φ α)) = d) (hO : (∑ α, W (φ α) (ψ α)) = o)
    (hP : (∑ α, I (φ α) (φ α)) = p) (hQ : (∑ α, I (φ α) (ψ α)) = 0)
    (hR : (∑ α, X (φ α) (φ α)) = r) (hS : (∑ α, X (φ α) (ψ α)) = s) :
    (∑ α, T (φ α) (φ α)) = d - b * p + a * r ∧
    (∑ α, T (φ α) (ψ α)) = o + a * s := by
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hD, hO, hP, hQ, hR, hS, mul_zero, sub_zero, and_self]

private theorem pol_off
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (i : ℕ) :
    (∑ α, ⟪𝓣 w (𝓤 i α), 𝓤 (i + 1) α⟫) = ℕζ (𝓙 i) := by
  have hp := pol_WP (u := u) hζ (2 * i + 5)
  rw [show 2 * i + 5 + 2 = 2 * (i + 1) + 5 by omega] at hp
  exact hp.symm

private theorem pol_diff {A : Type*} {T W I : A → A → ℝ}
    {φ ψ : Fin (k + 1) → A} {d o p : ℝ}
    (he : ∀ v z, T v z = I v z - W v z)
    (hD : (∑ α, W (φ α) (φ α)) = d) (hO : (∑ α, W (φ α) (ψ α)) = o)
    (hP : (∑ α, I (φ α) (φ α)) = p) (hQ : (∑ α, I (φ α) (ψ α)) = 0) :
    (∑ α, T (φ α) (φ α)) = p - d ∧ (∑ α, T (φ α) (ψ α)) = -o := by
  simp only [he, Finset.sum_sub_distrib, hD, hO, hP, hQ, zero_sub, and_self]

private theorem pol_operator_x {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    (∑ α, ⟪𝓣 x (𝓤 i α), 𝓤 i α⟫) = degreeMass u (𝓙 i) - weightedMass u (𝓙 i) ∧
    (∑ α, ⟪𝓣 x (𝓤 i α), 𝓤 (i + 1) α⟫) = -weightedPair u (𝓙 i) := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have he : ∀ φ ψ, ⟪𝓣 x φ, ψ⟫ = ⟪φ, ψ⟫ - ⟪𝓣 (fun i => 1 - x i) φ, ψ⟫ := fun φ ψ => by
    rw [inner_quadraticOp hm, inner_quadraticOp hm, ← pol_hmap (e := e) φ ψ,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hζ := fun ξ : sphere (0 : 𝔼 6) 1 =>
    lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2)
  exact pol_diff (φ := 𝓤 i) (ψ := 𝓤 (i + 1)) (I := fun v z => ⟪v, z⟫)
    (T := fun v z => ⟪𝓣 x v, z⟫) (W := fun v z => ⟪𝓣 (fun j => 1 - x j) v, z⟫)
    he (pol_WM (u := u) hζ (𝓙 i)).symm (pol_off (u := u) hζ i)
    (pol_identity_diag (u := u) i) (pol_identity_off (u := u) i)

private theorem pol_mul_sum (b : ℝ) (w x f : Fin 7 → ℝ) :
    (∑ j, (w j - b + 0.60 * x j) * f j) =
      (∑ j, w j * f j) - b * (∑ j, f j) + 0.60 * ∑ j, x j * f j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pol_operator_shift {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    (b : ℝ) (i : ℕ) :
    let y := fun j => w j - b + 0.60 * x j
    (∑ α, ⟪𝓣 y (𝓤 i α), 𝓤 i α⟫) = 𝕄ζ (𝓙 i) - b * degreeMass u (𝓙 i)
      + 0.60 * (degreeMass u (𝓙 i) - weightedMass u (𝓙 i)) ∧
    (∑ α, ⟪𝓣 y (𝓤 i α), 𝓤 (i + 1) α⟫) = ℕζ (𝓙 i) + 0.60 * (-weightedPair u (𝓙 i)) := by
  intro y
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have he : ∀ φ ψ, ⟪𝓣 y φ, ψ⟫ = ⟪𝓣 w φ, ψ⟫ - b * ⟪φ, ψ⟫ + 0.60 * ⟪𝓣 x φ, ψ⟫ :=
    fun φ ψ => by
      rw [inner_quadraticOp hm, inner_quadraticOp hm, inner_quadraticOp hm,
        ← pol_hmap (e := e) φ ψ]
      exact pol_mul_sum b w x (fun j => ⟪sphereMul 6 (e j) φ, sphereMul 6 (e j) ψ⟫)
  exact pol_transfer (φ := 𝓤 i) (ψ := 𝓤 (i + 1)) (I := fun v z => ⟪v, z⟫)
    (T := fun v z => ⟪𝓣 y v, z⟫) (W := fun v z => ⟪𝓣 w v, z⟫)
    (X := fun v z => ⟪𝓣 x v, z⟫) (a := 0.60) (b := b)
    he (pol_WM (u := u) hζ (𝓙 i)).symm (pol_off (u := u) hζ i)
    (pol_identity_diag (u := u) i) (pol_identity_off (u := u) i)
    (pol_operator_x hF hs i).1 (pol_operator_x hF hs i).2

private theorem pol_partial_bound {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    {b : ℝ} (hb : ∀ i, b ≤ w i + 0.60 * x i) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), 𝓟 i * (𝕄ζ (𝓙 i) - b * degreeMass u (𝓙 i)
      + 1.02 * (degreeMass u (𝓙 i) - weightedMass u (𝓙 i))))
      + ∑ i ∈ Finset.range n, 2 * 𝓚 i * ℕζ (𝓙 i) := by
  have h₁ := pol_psd (e := e) (u := u) (y := fun j => w j - b + 0.60 * x j)
    (fun i => by linarith only [hb i]) (a := 1)
    (fun i => by linarith only [pol_corr i, mul_pos (pol_hp i) (pol_hp (i + 1))])
    (D := fun i => 𝕄ζ (𝓙 i) - b * degreeMass u (𝓙 i)
      + 0.60 * (degreeMass u (𝓙 i) - weightedMass u (𝓙 i)))
    (O := fun i => ℕζ (𝓙 i) + 0.60 * (-weightedPair u (𝓙 i)))
    (fun i => (pol_operator_shift hF hs hζ b i).1)
    (fun i => (pol_operator_shift hF hs hζ b i).2) n
  have h₂ := pol_psd (e := e) (u := u) (frame_weights hF hs).1 (a := -(10/7))
    (fun i => by linarith only [pol_corr i])
    (D := fun i => degreeMass u (𝓙 i) - weightedMass u (𝓙 i))
    (O := fun i => -weightedPair u (𝓙 i))
    (fun i => (pol_operator_x hF hs i).1) (fun i => (pol_operator_x hF hs i).2) n
  apply (add_nonneg h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.42) h₂)).trans_eq
  rw [mul_add, add_add_add_comm, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
    (Finset.sum_congr rfl fun i _ => by ring)

/-- III.1.19, mixed odd estimate for a multiplier bounded below by `b - 0.60 φ²`.
Here `degreeMass - weightedMass = ∫ φ² |uⱼ|²` and `1.02 = 0.60 × 1.70`.
This version is multiplied through by `44 t / 13`. -/
theorem polarized_odd_estimate {x : Fin 7 → ℝ} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hw : ∑ i, w i = 0)
    (hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)
    {b : ℝ} (hb : ∀ i, b ≤ w i + 0.60 * x i) :
    0 ≤ ∑' i, (𝓟 i * (𝕄ζ (𝓙 i) - b * degreeMass u (𝓙 i)
        + 1.02 * (degreeMass u (𝓙 i) - weightedMass u (𝓙 i))) + 2 * 𝓚 i * ℕζ (𝓙 i)) := by
  have hinj : Function.Injective 𝓙 := fun i j h => by simpa using h
  obtain ⟨hM, hL, -⟩ := polarized_raw_identities hu hharm hw hζ
  obtain ⟨hM', hL', -⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hD, hLD, -⟩ := degreeMass_sums hu
  have h1 : Summable fun i => 𝓟 i * 𝕄ζ (𝓙 i) :=
    ((hL.sub (hM.mul_left 24)).comp_injective hinj).congr fun i => by
      simp only [Function.comp_apply, sub_mul]
  have h2 : Summable fun i => 𝓟 i * weightedMass u (𝓙 i) :=
    ((hL'.sub (hM'.mul_left 24)).comp_injective hinj).congr fun i => by
      simp only [Function.comp_apply, sub_mul]
  have h3 : Summable fun i => 𝓟 i * degreeMass u (𝓙 i) :=
    ((hLD.summable.sub (hD.summable.mul_left 24)).comp_injective hinj).congr fun i => by
      simp only [Function.comp_apply, sub_mul]
  have h4 := (polarized_raw_Rb hu hharm hw hζ).summable.comp_injective hinj
  apply tsum_nonneg_of_shifted_sums (pol_partial_bound hF hs hζ hb)
  · exact ((h1.sub (h3.mul_left b)).add ((h3.sub h2).mul_left 1.02)).congr fun i => by ring
  · refine (((h4.mul_left (1 / 13)).sub (h3.mul_left b)).add
      ((h3.sub h2).mul_left 1.02)).congr fun i => ?_
    simp only [Function.comp_apply]
    ring


/-- III.1.19, (LS). The last coordinate is numbered six in the ordered Lean frame. -/
theorem self_six_axis_cubic {x : Fin 7 → ℝ} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let y := (7 - x 6) / 6
    let r := fun i => if i = 6 then (0 : ℝ) else x i - y
    let ζ₆ := fun ξ : 𝔼 6 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let v := (∑ i, r i ^ 2) / 7
    let t := linkEnergy u - 6
    let z := t / firstHarmonicMass u
    let K := (∫ ξ, gradNormSq (homExt u) ξ * ζ₆ ξ ∂(sphereMeasure (𝔼 6))) / t
    let P := 9 * ((∫ ξ, ζ₆ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫
      ∂(sphereMeasure (𝔼 6))) / t)
    let M := fun j => if j = 1 then 0 else
      (∫ ξ, ζ₆ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) / t
    let N := fun j => if j = 1 then 0 else
      (∫ ξ, ζ₆ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂(sphereMeasure (𝔼 6))) / t
    P = v / z - 9 / (2 * t) *
        (∫ ξ, ζ₆ ξ * ‖u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
    K = 2 / (5 * t) * (∑ i, r i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
      ∂(sphereMeasure (𝔼 6))) ∧
    P = 13 / 11 * (v / z) - 3 / 22 * K
      + 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * M j)
      + 9 / 22 * ∑' j, (cDegree j - 22) * N j := by
  intro y r ζ₆ v t z K P M N
  have hr : ∑ i, r i = 0 := by
    have hr' : ∀ i, r i = x i - y - (if i = 6 then x 6 - y else 0) := by
      intro i
      by_cases hi : i = 6
      · subst i
        simp [r]
      · simp [r, hi]
    simp only [hr', Finset.sum_sub_distrib, (frame_weights hF hs).2.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, y]
    push_cast
    ring
  have hw : ∑ i, -r i = 0 := by rw [Finset.sum_neg_distrib, hr, neg_zero]
  have hζ : ∀ ξ : sphere (0 : 𝔼 6) 1, ζ₆ ξ = ∑ i, (-r i) * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 :=
    fun _ => rfl
  have hv : (∑ i, -r i * (1 - x i)) = ∑ i, r i ^ 2 := by
    have hr' : ∀ i, -r i * (1 - x i) = r i ^ 2 + (y - 1) * r i := by
      intro i
      unfold r
      split <;> ring
    simp_rw [hr']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr, mul_zero, add_zero]
  have hc := polarized_cross_moment hF hs hw hζ
  rw [hv] at hc
  have hm : 9 / 2 * firstHarmonicMass u *
      (∫ ξ, ζ₆ ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t = v / z := by
    rw [show z = t / firstHarmonicMass u from rfl, div_div_eq_mul_div,
      show v = (∑ i, r i ^ 2) / 7 from rfl, ← hc]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hm]
    exact (polarized_cubic_pair hu hs hw hζ).symm
  · have h := polarized_stress hu hharm hw hζ
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, mul_neg] at h
    exact h
  · rw [← hm]
    exact (polarized_spectral_cubic hu hharm hs hw hζ).2

end HarmonicMap
