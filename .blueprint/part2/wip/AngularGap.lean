module

public import P2.AngularGapRegularized
public import P2.SphereParametricIntegral

open MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The total length mass of the normalized first harmonic is one, `∫ |V|² = 1`. -/
theorem integral_normSq_normalizedHarmonic (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
      = (√(firstHarmonicMass u))⁻¹ ^ 2 * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
    rw [show normalizedHarmonic u (ξ : 𝔼 6)
        = (√(firstHarmonicMass u))⁻¹ • firstHarmonic u (ξ : 𝔼 6) from smul_apply _ _ _,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    show (∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = firstHarmonicMass u
      from rfl, inv_pow, Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

/-- **A5** (II.B.45 §4.3): the spectral gap for the harmonic-weighted map `φ u`, `φ = |V|`
(`main.tex` line 3303), by the `δ → 0` limit of the smoothed gap. -/
theorem angular_energy_gap (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    18 * cubicTail u
        + 8 * (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 14 * ‖∫ ξ, ‖normalizedHarmonic u ξ‖ • evenPart u ξ ∂(sphereMeasure (𝔼 6))‖ ^ 2
      ≤ (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 := by
  -- continuity of the pieces on the sphere
  have hmem0 : ∀ ξ : sphere (0 : 𝔼 6) 1, (ξ : 𝔼 6) ∈ ({0}ᶜ : Set (𝔼 6)) := fun ξ => by
    have hn : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h; rw [h, norm_zero] at hn; exact one_ne_zero hn.symm
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hunegc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    continuous_sphere_restrict (contDiffOn_homExt_comp_neg hu.contDiffOn).continuousOn
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) := by
    simp only [evenPart]; exact (hcu.add hunegc).const_smul (1 / 2 : ℝ)
  have hzc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) := by
    simp only [oddPart]; exact (hcu.sub hunegc).const_smul (1 / 2 : ℝ)
  have hVsq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 :=
    (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.pow 2)
  have hgc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6) :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val hmem0
  -- joint continuity of √(|V|²+δ²)
  have hψ : Continuous (fun p : ℝ × sphere (0 : 𝔼 6) 1 =>
      √(‖normalizedHarmonic u (p.2 : 𝔼 6)‖ ^ 2 + p.1 ^ 2)) :=
    Real.continuous_sqrt.comp ((hVsq.comp continuous_snd).add (continuous_fst.pow 2))
  -- the δ-dependent scalar integrals
  have hA : Continuous (fun δ : ℝ =>
      ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
    continuous_sphere_param
      (((hVsq.comp continuous_snd).add (continuous_fst.pow 2)).mul
        ((hzc.comp continuous_snd).norm.pow 2))
  have hB : Continuous (fun δ : ℝ =>
      ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
    continuous_sphere_param
      (((hVsq.comp continuous_snd).add (continuous_fst.pow 2)).mul
        ((hpc.comp continuous_snd).norm.pow 2))
  have hC : Continuous (fun δ : ℝ =>
      ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) ξ
        ∂(sphereMeasure (𝔼 6))) :=
    continuous_sphere_param
      (((hVsq.comp continuous_snd).add (continuous_fst.pow 2)).mul (hgc.comp continuous_snd))
  -- the δ-dependent vector integral for the even mean
  have hM : Continuous (fun δ : ℝ =>
      ∫ ξ, √(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • evenPart u ξ ∂(sphereMeasure (𝔼 6))) :=
    continuous_sphere_param (hψ.smul (hpc.comp continuous_snd))
  -- the δ-dependent first harmonic mass as a sum
  have hcoord : ∀ i, Continuous (fun p : ℝ × sphere (0 : 𝔼 6) 1 =>
      (⟪(p.2 : 𝔼 6), (EuclideanSpace.basisFun (Fin 7) ℝ) i⟫ : ℝ)) :=
    fun i => (continuous_subtype_val.comp continuous_snd).inner continuous_const
  have hN : ∀ i, Continuous (fun δ : ℝ =>
      ∫ ξ, ⟪(ξ : 𝔼 6), (EuclideanSpace.basisFun (Fin 7) ℝ) i⟫
        • (√(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • oddPart u ξ) ∂(sphereMeasure (𝔼 6))) :=
    fun i => continuous_sphere_param
      ((hcoord i).smul (hψ.smul (hzc.comp continuous_snd)))
  have hFHMeq : (fun δ : ℝ =>
        firstHarmonicMass (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ))
      = fun δ : ℝ => 7 * ∑ i, ‖∫ ξ, ⟪(ξ : 𝔼 6), (EuclideanSpace.basisFun (Fin 7) ℝ) i⟫
          • (√(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • oddPart u ξ)
          ∂(sphereMeasure (𝔼 6))‖ ^ 2 := by
    funext δ
    have hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ) (ξ : 𝔼 6) :=
      (Real.continuous_sqrt.comp (hVsq.add continuous_const)).smul hzc
    rw [firstHarmonicMass_eq_sum hw (EuclideanSpace.basisFun (Fin 7) ℝ)]
    norm_num
  have hFHM : Continuous (fun δ : ℝ =>
      firstHarmonicMass (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ)) := by
    rw [hFHMeq]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hN i).norm.pow 2)
  -- continuity of the two sides as functions of δ
  have hLcont : Continuous (fun δ : ℝ =>
      18 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
              ∂(sphereMeasure (𝔼 6)))
            - firstHarmonicMass (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ))
        + 8 * (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)))
        - 14 * ‖∫ ξ, √(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • evenPart u ξ
            ∂(sphereMeasure (𝔼 6))‖ ^ 2) :=
    (((continuous_const.mul (hA.sub hFHM)).add (continuous_const.mul hB)).sub
      (continuous_const.mul (hM.norm.pow 2)))
  have hRcont : Continuous (fun δ : ℝ =>
      (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) ξ
            ∂(sphereMeasure (𝔼 6)))
        - 6 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
              ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
              ∂(sphereMeasure (𝔼 6)))) :=
    ((continuous_const.add hC).sub (continuous_const.mul (hB.add hA)))
  -- the regularized inequality holds eventually near 0
  have hev : (fun δ : ℝ =>
        18 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6)))
              - firstHarmonicMass (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ))
          + 8 * (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
              ∂(sphereMeasure (𝔼 6)))
          - 14 * ‖∫ ξ, √(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • evenPart u ξ
              ∂(sphereMeasure (𝔼 6))‖ ^ 2)
      ≤ᶠ[𝓝[>] (0 : ℝ)] (fun δ : ℝ =>
        (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ ∂(sphereMeasure (𝔼 6)))
          + (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) ξ
              ∂(sphereMeasure (𝔼 6)))
          - 6 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6)))
            + ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6)))) :=
    Filter.eventually_of_mem self_mem_nhdsWithin
      (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => angular_energy_gap_reg hu (ne_of_gt hδ))
  have hkey := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (hLcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (hRcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hev
  -- evaluate both sides at δ = 0
  have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
  -- `|p|² + |z|² = 1` pointwise on the sphere
  have hunit : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 + ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 = 1 := fun ξ => by
    have hu1 : ‖u (ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ ξ.2)
    have hnegmem : (-(ξ : 𝔼 6)) ∈ sphere (0 : 𝔼 6) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp ξ.2
    have hun1 : ‖u (-(ξ : 𝔼 6))‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ hnegmem)
    have hsum : evenPart u (ξ : 𝔼 6) + oddPart u (ξ : 𝔼 6) = u (ξ : 𝔼 6) := by
      simp only [evenPart, oddPart]; module
    have hzp : (⟪evenPart u (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) = 0 := by
      simp only [evenPart, oddPart, real_inner_smul_left, real_inner_smul_right, inner_add_left,
        inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hu1, hun1, real_inner_comm (u (-(ξ : 𝔼 6))) (u (ξ : 𝔼 6))]; ring
    have hexp : ‖u (ξ : 𝔼 6)‖ ^ 2 = ‖evenPart u (ξ : 𝔼 6)‖ ^ 2
        + 2 * ⟪evenPart u (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ + ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 := by
      rw [← hsum]; exact norm_add_sq_real _ _
    rw [hu1, hzp] at hexp; nlinarith [hexp]
  -- `∫ |φ z|² = ∫ |V|² |z|²`
  have hwo : (∫ ξ, ‖weightedOdd u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [weightedOdd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
  -- `∫ |V|² |p|² + ∫ |V|² |z|² = 1`
  have hsumPZ : (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = 1 := by
    have iP : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u (ξ : 𝔼 6)‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hVsq.mul (hpc.norm.pow 2))
    have iZ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u (ξ : 𝔼 6)‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hVsq.mul (hzc.norm.pow 2))
    rw [← integral_add iP iZ]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u (ξ : 𝔼 6)‖ ^ 2
          + ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u (ξ : 𝔼 6)‖ ^ 2
        = ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
      rw [← mul_add, hunit ξ, mul_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_normSq_normalizedHarmonic hs]
  -- rewrite the goal LHS/RHS to the `δ = 0` values
  have hbigL : 18 * cubicTail u
        + 8 * (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 14 * ‖∫ ξ, ‖normalizedHarmonic u ξ‖ • evenPart u ξ ∂(sphereMeasure (𝔼 6))‖ ^ 2
      = 18 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) * ‖oddPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6)))
              - firstHarmonicMass
                  (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + (0 : ℝ) ^ 2) • oddPart u ζ))
          + 8 * (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) * ‖evenPart u ξ‖ ^ 2
              ∂(sphereMeasure (𝔼 6)))
          - 14 * ‖∫ ξ, √(‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) • evenPart u ξ
              ∂(sphereMeasure (𝔼 6))‖ ^ 2 := by
    have hct : cubicTail u
        = (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - firstHarmonicMass (fun ζ => ‖normalizedHarmonic u ζ‖ • oddPart u ζ) := by
      show (∫ ξ, ‖weightedOdd u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - firstHarmonicMass (weightedOdd u) = _
      rw [hwo]; rfl
    rw [hct]
    simp only [h02, add_zero, Real.sqrt_sq_eq_abs, abs_norm]
  have hbigR : (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ
          ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - 6
      = (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ ∂(sphereMeasure (𝔼 6)))
          + (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) * gradNormSq (homExt u) ξ
              ∂(sphereMeasure (𝔼 6)))
          - 6 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) * ‖evenPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6)))
            + ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + (0 : ℝ) ^ 2) * ‖oddPart u ξ‖ ^ 2
                ∂(sphereMeasure (𝔼 6))) := by
    simp only [h02, add_zero]
    rw [hsumPZ, mul_one]
  rw [hbigL, hbigR]
  exact hkey

end HarmonicMap
