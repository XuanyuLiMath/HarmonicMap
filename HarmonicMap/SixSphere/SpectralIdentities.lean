module

public import HarmonicMap.SixSphere.SpectralInputs
public import HarmonicMap.SixSphere.EvenWeighted
public import HarmonicMap.Analysis.QuadraticLadder
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.Link.HomExtHessian
public import HarmonicMap.Defs.SixSphereComparison

/-!
# The weighted spectral identities of the third harmonic

The three stress identities and their two recombinations (`main.tex` lines 3005–3045). For a
harmonic link the weighted masses `M_j = ∫ ζ |u_j|²` and pairs `N_j = ∫ ζ u_j · u_{j+2}` satisfy
`∑ (M_j + 2 N_j) = 0`, `∑ (λ_j M_j + (λ_j + λ_{j+2}) N_j) = ∫ |∇u|² ζ` and
`∑ (λ_{j+2} - λ_j)² N_j = 14 ∫ |∇u|² ζ`, with both relevant series summable. The combinations
`∑ (0.4 λ_j + 2.1) M_j = -0.3 K` and `∑ [13 (λ_j - 24) M_j + 18 (c_j - 22) N_j] = 6 K` follow.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- `weightedMass u j = ∑_α ⟨T Π_j u_α, Π_j u_α⟩`. -/
private theorem wsi_WM (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    weightedMass u j = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫ := by
  rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
  exact integral_lengthDefect_inner hF hs j j

/-- `weightedPair u j = ∑_α ⟨T Π_j u_α, Π_{j+2} u_α⟩`. -/
private theorem wsi_WP (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    weightedPair u j = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 (j + 2) fun ξ => u ξ α⟫ := by
  rw [weightedPair]; exact integral_lengthDefect_inner hF hs j (j + 2)

/-- `∑_α ⟨T Π_{j+2} u_α, Π_j u_α⟩ = weightedPair u j` (symmetry of `T`). -/
private theorem wsi_WP' (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    (∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 (j + 2) fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫)
      = weightedPair u j := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  rw [wsi_WP hF hs]
  exact Finset.sum_congr rfl fun α _ =>
    (quadraticOp_symm hm _ _ _).trans (real_inner_comm _ _)

/-- `∑_α (u ξ α)² = 1` on the sphere. -/
theorem self_wsi_unit (hu : IsSmoothLink 6 k u) (ξ : sphere (0 : 𝔼 6) 1) :
    (∑ α, u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) = 1 := by
  have h1 : ‖u (ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have h2 := EuclideanSpace.real_norm_sq_eq (u (ξ : 𝔼 6))
  rw [h1, one_pow] at h2
  rw [show (∑ α, u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) = ∑ α, u (ξ : 𝔼 6) α ^ 2 from
    Finset.sum_congr rfl fun α _ => by ring]
  exact h2.symm

/-- The harmonic-map substitution `Π_j (|∇u|² u_α) = λ_j Π_j u_α`. -/
theorem self_wsi_sub (hu : IsSmoothLink 6 k u)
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
theorem self_wsi_sub2 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (α : Fin (k + 1)) (j : ℕ) :
    harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 =>
        -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
      = (sphericalEigenvalue 6 j * sphericalEigenvalue 6 j)
        • harmonicProj 6 j (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) := by
  rw [harmonicProj_neg_laplacian j (memLp_link_components hu α).1, self_wsi_sub hu hharm α j,
    smul_smul]

/-- The weighted length integrals: `∑_α ∫ ζ (u_α · (c u_α)) = ∫ ζ c`. -/
private theorem wsi_keysum (hu : IsSmoothLink 6 k u) (c : (𝔼 6) → ℝ)
    (hc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => c (ξ : 𝔼 6))) :
    (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
      ∂(sphereMeasure (𝔼 6))) = ∫ ξ, lengthDefect u ξ * c (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp hcu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u (ξ : 𝔼 6) :=
    continuous_const.sub (cV.norm.pow 2)
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      lengthDefect u (ξ : 𝔼 6) * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcα α).mul (hc.mul (hcα α))))
  rw [← integral_finsetSum _ (fun α _ => hint α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [show (∑ α, lengthDefect u (ξ : 𝔼 6) * (u (ξ : 𝔼 6) α * (c (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      = lengthDefect u (ξ : 𝔼 6) * c (ξ : 𝔼 6) * ∑ α, (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring, self_wsi_unit hu ξ, mul_one]

/-- `∑_α ∫ ζ u_α² = 0`. -/
private theorem wsi_V1 (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α) ∂(sphereMeasure (𝔼 6))) = 0 := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hζ0 : ∫ ξ, lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    have i1 : Integrable (fun _ : sphere (0 : 𝔼 6) 1 => (1 : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ continuous_const
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cV.norm.pow 2)
    simp only [lengthDefect]
    rw [integral_sub i1 i2, (lengthMean_mem hF hs).1]; simp
  have h := wsi_keysum hu (fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul, mul_one] at h
  rw [h, hζ0]

/-- `∑_α ∫ ζ (u_α (|∇u|² u_α)) = ∫ |∇u|² ζ`. -/
private theorem wsi_V2 (hu : IsSmoothLink 6 k u) :
    (∑ α, ∫ ξ, lengthDefect u ξ
        * (u (ξ : 𝔼 6) α * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
        ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) := by
  have hcen : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  rw [wsi_keysum hu (gradNormSq (homExt u)) hcen]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)

/-- The degree-three value: `∑_α (∫ ζ u_α w'_α - ∫ ζ w_α²) = 14 ∫ |∇u|² ζ`. -/
private theorem wsi_V3 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α
          * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
          ∂(sphereMeasure (𝔼 6)))
        - (∑ α, ∫ ξ, lengthDefect u ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
            * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))
      = 14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) := by
  have hcen : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp hcu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u (ξ : 𝔼 6) :=
    continuous_const.sub (cV.norm.pow 2)
  have hCDen : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)
  have hintA : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u (ξ : 𝔼 6)
      * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcα α).mul
      (continuous_sphere_of_continuousOn
        ((continuousOn_laplacian_of_contDiffOn (memLp_link_components hu α).1
          isOpen_compl_singleton).neg))))
  have hintB : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u (ξ : 𝔼 6)
      * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
        * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul ((hcen.mul (hcα α)).mul (hcen.mul (hcα α))))
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, lengthDefect u (ξ : 𝔼 6)
        * (u (ξ : 𝔼 6) α * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6)))
        - (∑ α, lengthDefect u (ξ : 𝔼 6) * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
          * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)))
      = lengthDefect u (ξ : 𝔼 6) * -Δ (homExt (gradNormSq (homExt u))) (ξ : 𝔼 6) := fun ξ => by
    have hc3 := sum_mul_laplacian_energy hu hharm ξ.2
    have hu1 := self_wsi_unit hu ξ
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
  have key : (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
        ∂(sphereMeasure (𝔼 6)))
      - (∑ α, ∫ ξ, lengthDefect u ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
          * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, lengthDefect u ξ * -Δ (homExt (gradNormSq (homExt u))) (ξ : 𝔼 6)
        ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_finsetSum _ (fun α _ => hintA α), ← integral_finsetSum _ (fun α _ => hintB α),
      ← integral_sub (integrable_finsetSum Finset.univ (fun α _ => hintA α))
        (integrable_finsetSum Finset.univ (fun α _ => hintB α))]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [key, integral_lengthDefect_laplacian hF hs (g := gradNormSq (homExt u)) hCDen]
  exact congrArg (14 * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring))

/-- Summability of the weighted and eigenvalue-weighted masses. -/
private theorem wsi_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    Summable (weightedMass u)
      ∧ Summable (fun j => sphericalEigenvalue 6 j * weightedMass u j) := by
  have hΦsum : ∀ α : Fin (k + 1), Summable (fun j =>
      ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫) := fun α => by
    have hU := (memLp_link_components hu α).2.1
    have h := summable_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)) 0
      (hU.toLp (fun ξ => u ξ α)) (hU.toLp (fun ξ => u ξ α))
    simp only [Nat.add_zero] at h
    exact h.congr fun j => by rw [← harmonicProj_of_ae_eq hU.coeFn_toLp.symm]
  have hΦWsum : ∀ α : Fin (k + 1), Summable (fun j => sphericalEigenvalue 6 j
      * ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫) := fun α => by
    have hU := (memLp_link_components hu α).2.1
    have hW := (memLp_link_components hu α).2.2.1
    have h := summable_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)) 0
      (hU.toLp (fun ξ => u ξ α)) (hW.toLp (fun ξ => gradNormSq (homExt u) ξ * u ξ α))
    simp only [Nat.add_zero] at h
    refine h.congr fun j => ?_
    rw [← harmonicProj_of_ae_eq hU.coeFn_toLp.symm, ← harmonicProj_of_ae_eq hW.coeFn_toLp.symm,
      self_wsi_sub hu hharm α j, real_inner_smul_right]
  refine ⟨?_, ?_⟩
  · rw [show weightedMass u = fun j => ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i))
        (fun i => 1 - x i) (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫
      from funext (wsi_WM hF hs)]
    exact (hasSum_sum (fun α (_ : α ∈ Finset.univ) => (hΦsum α).hasSum)).summable
  · rw [show (fun j => sphericalEigenvalue 6 j * weightedMass u j)
        = fun j => ∑ α, sphericalEigenvalue 6 j * ⟪quadraticOp (fun i => sphereMul 6 (e i))
          (fun i => 1 - x i) (harmonicProj 6 j fun ξ => u ξ α), harmonicProj 6 j fun ξ => u ξ α⟫
      from funext fun j => by rw [wsi_WM hF hs j, Finset.mul_sum]]
    exact (hasSum_sum (fun α (_ : α ∈ Finset.univ) => (hΦWsum α).hasSum)).summable

/-- `∑_j (M_j + 2 N_j) = ∫ ζ = 0`. -/
private theorem wsi_S1 (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => weightedMass u j + 2 * weightedPair u j) 0 := by
  have c : HasSum (fun j => weightedMass u j + 2 * weightedPair u j)
      (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α * u (ξ : 𝔼 6) α)
        ∂(sphereMeasure (𝔼 6))) := by
    refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) => hasSum_lengthDefect_mul hF hs
      (contDiffOn_homExt_coord hu α) (contDiffOn_homExt_coord hu α))).congr_fun fun j => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← wsi_WM hF hs j, ← wsi_WP hF hs j,
      wsi_WP' hF hs j]; ring
  rwa [wsi_V1 hu hF hs] at c

/-- `∑_j (λ_j M_j + (λ_j + λ_{j+2}) N_j) = ∫ |∇u|² ζ`. -/
private theorem wsi_S2 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => sphericalEigenvalue 6 j * weightedMass u j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) := by
  have c : HasSum (fun j => sphericalEigenvalue 6 j * weightedMass u j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∑ α, ∫ ξ, lengthDefect u ξ
        * (u (ξ : 𝔼 6) α * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α))
        ∂(sphereMeasure (𝔼 6))) := by
    refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) => hasSum_lengthDefect_mul hF hs
      (contDiffOn_homExt_coord hu α) (memLp_link_components hu α).1)).congr_fun fun j => ?_
    simp only [self_wsi_sub hu hharm, real_inner_smul_right]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← wsi_WM hF hs j, ← wsi_WP hF hs j, wsi_WP' hF hs j]; ring
  rwa [wsi_V2 hu] at c

/-- The degree-three `(u, w')` sum. -/
private theorem wsi_uw' (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => sphericalEigenvalue 6 j * sphericalEigenvalue 6 j * weightedMass u j
        + (sphericalEigenvalue 6 j * sphericalEigenvalue 6 j
          + sphericalEigenvalue 6 (j + 2) * sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α
        * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
        ∂(sphereMeasure (𝔼 6))) := by
  have hCDw' : ∀ α : Fin (k + 1), ContDiffOn ℝ ∞
      (homExt (fun ζ => -Δ (homExt (fun ζ' => gradNormSq (homExt u) ζ' * u ζ' α)) ζ)) {0}ᶜ :=
    fun α => contDiffOn_homExt_of_contDiffOn
      ((contDiffOn_laplacian (memLp_link_components hu α).1 isOpen_compl_singleton).neg)
  refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) =>
    hasSum_lengthDefect_mul hF hs (contDiffOn_homExt_coord hu α) (hCDw' α))).congr_fun fun j => ?_
  simp only [self_wsi_sub2 hu hharm, real_inner_smul_right]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← wsi_WM hF hs j, ← wsi_WP hF hs j, wsi_WP' hF hs j]; ring

/-- The degree-three `(w, w)` sum. -/
private theorem wsi_ww (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => sphericalEigenvalue 6 j * sphericalEigenvalue 6 j * weightedMass u j
        + 2 * (sphericalEigenvalue 6 j * sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∑ α, ∫ ξ, lengthDefect u ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
        * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6))) := by
  refine (hasSum_sum (fun α (_ : α ∈ Finset.univ) =>
    hasSum_lengthDefect_mul hF hs (memLp_link_components hu α).1
      (memLp_link_components hu α).1)).congr_fun fun j => ?_
  simp only [self_wsi_sub hu hharm, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [← wsi_WM hF hs j, ← wsi_WP hF hs j, wsi_WP' hF hs j]; ring

/-- `∑_j (λ_{j+2} - λ_j)² N_j = 14 ∫ |∇u|² ζ`. -/
private theorem wsi_S3 (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * weightedPair u j)
      (14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) := by
  have c : HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * weightedPair u j)
      ((∑ α, ∫ ξ, lengthDefect u ξ * (u (ξ : 𝔼 6) α
          * -Δ (homExt (fun ζ => gradNormSq (homExt u) ζ * u ζ α)) (ξ : 𝔼 6))
          ∂(sphereMeasure (𝔼 6)))
        - (∑ α, ∫ ξ, lengthDefect u ξ * ((gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)
            * (gradNormSq (homExt u) (ξ : 𝔼 6) * u (ξ : 𝔼 6) α)) ∂(sphereMeasure (𝔼 6)))) :=
    ((wsi_uw' hu hharm hF hs).sub (wsi_ww hu hharm hF hs)).congr_fun fun j => by ring
  rwa [wsi_V3 hu hharm hF hs] at c

/-- The five weighted spectral identities (`main.tex` lines 3017–3030): for a harmonic link the
weighted masses `M_j = ∫ ζ |u_j|²` and pairs `N_j = ∫ ζ u_j · u_{j+2}` satisfy
`∑ (M_j + 2 N_j) = 0`, `∑ (λ_j M_j + (λ_j + λ_{j+2}) N_j) = ∫ |∇u|² ζ`, and
`∑ (λ_{j+2} - λ_j)² N_j = 14 ∫ |∇u|² ζ`, with both series summable. -/
theorem weighted_spectral_identities (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    Summable (weightedMass u) ∧
    Summable (fun j => sphericalEigenvalue 6 j * weightedMass u j) ∧
    HasSum (fun j => weightedMass u j + 2 * weightedPair u j) 0 ∧
    HasSum (fun j => sphericalEigenvalue 6 j * weightedMass u j
        + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 2)) * weightedPair u j)
      (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) ∧
    HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - sphericalEigenvalue 6 j) ^ 2
        * weightedPair u j)
      (14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) :=
  ⟨(wsi_summable hu hharm hF hs).1, (wsi_summable hu hharm hF hs).2, wsi_S1 hu hF hs,
    wsi_S2 hu hharm hF hs, wsi_S3 hu hharm hF hs⟩

/-- `∑_j (0.4 λ_j + 2.1) M_j = -0.3 K`, with `K = ∫ |∇u|² ζ`. -/
theorem weighted_spectral_Ra (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * weightedMass u j)
      (-(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := weighted_spectral_identities hu hharm hF hs
  have h := (((hS2.mul_left 8).sub hS3).add (hS1.mul_left 42)).mul_left (1 / 20)
  have c := h.congr_fun (g := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * weightedMass u j)
    fun j => by simp only [sphericalEigenvalue]; push_cast; ring
  rwa [show (1 / 20 : ℝ)
      * ((8 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
        - 14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
        + 42 * 0)
      = -(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
      from by ring] at c

/-- `∑_j (13 (λ_j - 24) M_j + 18 (c_j - 22) N_j) = 6 K`, with `K = ∫ |∇u|² ζ`. -/
theorem weighted_spectral_Rb (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * weightedMass u j)
        + 18 * ((cDegree j - 22) * weightedPair u j))
      (6 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := weighted_spectral_identities hu hharm hF hs
  have h := ((hS2.mul_left 13).sub (hS3.mul_left (1 / 2))).sub (hS1.mul_left 312)
  have c := h.congr_fun (g := fun j => 13 * ((sphericalEigenvalue 6 j - 24) * weightedMass u j)
      + 18 * ((cDegree j - 22) * weightedPair u j))
    fun j => by simp only [sphericalEigenvalue, cDegree]; push_cast; ring
  rwa [show (13 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
        - 1 / 2 * (14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))))
        - 312 * 0
      = 6 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) from by ring]
    at c

end HarmonicMap
