module

public import HarmonicMap.FiveSphere.Exclusion
public import HarmonicMap.LinearAlgebra.SingularFrames
public import HarmonicMap.Link.FiveGram
public import HarmonicMap.Link.LinkMoment
public import HarmonicMap.Link.SingleField

/-!
# The energy bound of `pr:five`

`main.tex` chapters I.3–I.5. A stable link `u : S⁵ → S⁵` with `c = 1 - |ū|² > 0`, in singular
frames for `A = firstHarmonic u`, gives numbers satisfying `FiveSphereData`; these force
`r = E / c - 5 ≤ 0`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}

/-- **The geometric half of `pr:five`** (`main.tex` lines 447–519, 553–661 and 740–746): the
normalized energies of a stable link in singular frames satisfy all the inequalities of
`FiveSphereData`. -/
theorem fiveSphereData_of_frames (hu : IsStableLink 5 5 u) (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2)
    {e b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))} {s : Fin 6 → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hsm : Monotone s) (hA : ∀ i, firstHarmonic u (e i) = s i • b i)
    (hA' : ∀ i, ContinuousLinearMap.adjoint (firstHarmonic u) (b i) = s i • e i) :
    FiveSphereData
      ((∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        / (1 - ‖sphereAverage u‖ ^ 2) - 5)
      ((∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        / (1 - ‖sphereAverage u‖ ^ 2))
      (‖sphereAverage u‖ ^ 2 / (1 - ‖sphereAverage u‖ ^ 2))
      ((‖sphereAverage u‖ ^ 2 - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) / (1 - ‖sphereAverage u‖ ^ 2))
      (6 * (∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2) / (1 - ‖sphereAverage u‖ ^ 2))
      (fun i => s i ^ 2 / (1 - ‖sphereAverage u‖ ^ 2))
      (fun i => (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) / (1 - ‖sphereAverage u‖ ^ 2))
      (fun i => shiftedJacobiForm (hShift 5) u (linkTestField u (b i))
        / (1 - ‖sphereAverage u‖ ^ 2))
      (fun i => residualMass u (b i) / (1 - ‖sphereAverage u‖ ^ 2))
      (fun i => residualExcess u (b i) / (1 - ‖sphereAverage u‖ ^ 2)) := by
  have hl := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hcd := hl.contDiffOn
  have hsh : hShift 5 = (4 : ℝ) := by
    rw [hShift]
    norm_num
  -- norms of the frame vectors
  have hbn : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  have hen : ∀ i, ‖e i‖ = 1 := e.orthonormal.1
  have hAb : ∀ i, ‖ContinuousLinearMap.adjoint (firstHarmonic u) (b i)‖ ^ 2 = s i ^ 2 := fun i => by
    rw [hA', norm_smul, hen, mul_one, Real.norm_eq_abs, sq_abs]
  have hAeb : ∀ i, ⟪firstHarmonic u (e i), b i⟫ = s i := fun i => by
    rw [hA, real_inner_smul_left, real_inner_self_eq_norm_sq, hbn, one_pow, mul_one]
  -- the global identities
  have htr := sum_normSq_adjoint_eq_sphere_integral (d := 5) (k := 5) (firstHarmonic u) b
  simp only [hAb] at htr
  have hpy := sphere_pythagoras 5 u hcd
  rw [sphere_integral_normSq_one 5 5 u hl] at hpy
  have hW : ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := rfl
  rw [hW] at hpy
  have hmass := sum_residualMass (d := 5) (k := 5) hcd b
  have hexc := sum_residualExcess (d := 5) (k := 5) hcd b
  have hZ := sum_integral_normSq_conformalField (d := 5) (k := 5) hcd e
  have hall := shiftedJacobiForm_sum_orthonormalBasis (d := 5) (k := 5) u hl hh (hShift 5) b
  have hperp := perp_mass_ge (d := 5) (k := 5) hl (sphereAverage u)
  have hH0 : ∀ i, 0 ≤ shiftedJacobiForm (hShift 5) u (linkTestField u (b i)) := fun i =>
    hu.stable _ (linkTestField_isLinkVariation (d := 5) (k := 5) u hl (b i))
  have hT := fun i => integral_gradNormSq_mul_inner_sq (d := 5) (k := 5) hl hh (b i)
  have hS := fun i => conformalField_stress (d := 5) (k := 5) hl hh (e i)
  have hG1 := fun i => jacobi_gram_le_d5 hu (e i) (b i)
  have hG2 := fun i => energy_gram_le (d := 5) (k := 5) hl hh (e i) (b i)
  have hsingle := fun i => shiftedJacobiForm_linkTestField_le (d := 5) (k := 5) hl hh
    (h := hShift 5) (by rw [hsh]; norm_num) (hbn i)
  have hcomp := fun i => integral_inner_sub_average_sq (d := 5) (k := 5) hcd (b i)
  have hmom1 := sum_normSq_quadraticMoment_le (d := 5) (k := 5) hl (e 0) b
  have hmom2 := raw_moment_le hl hs0 hA hA'
  have hk0 := cubicMoment_self_sq_le hcd (hen 0) (b 0)
  have hk1 := fun i : Fin 5 => cubicMoment_sq_le_of_orthogonal hcd (hen 0) (hen i.succ)
    (e.orthonormal.2 (Fin.succ_ne_zero i)) (b i.succ)
  -- the largest singular value bounds `|Aᵗ ū|`
  have hAm : ‖ContinuousLinearMap.adjoint (firstHarmonic u) (sphereAverage u)‖ ^ 2
      ≤ s 5 ^ 2 * ‖sphereAverage u‖ ^ 2 := by
    have h1 := e.sum_sq_norm_inner_right
      (ContinuousLinearMap.adjoint (firstHarmonic u) (sphereAverage u))
    have h2 := b.sum_sq_norm_inner_right (sphereAverage u)
    rw [← h1, ← h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_left, norm_mul, mul_pow,
      Real.norm_eq_abs (s i), sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hs0 i) (hsm (Fin.le_last i)) 2) (by positivity)
  simp only [hAb, hAeb, hen, one_pow, one_mul] at hT hS hG1 hG2 hsingle hcomp
  conv_rhs at hall => rw [hsh]
  push_cast at htr hpy hexc hall hperp hT hS hG2 hcomp hmom1
  set c := 1 - ‖sphereAverage u‖ ^ 2 with hcdef
  set E := ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) with hEdef
  set W := ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) with hWdef
  set S := ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) with hSdef
  set m := ‖sphereAverage u‖ with hmdef
  have hc1 : c ≤ 1 := by
    rw [hcdef]
    linarith [sq_nonneg m]
  have hc' : c ≠ 0 := hc.ne'
  -- `1 + η = 1 / c`
  have hη : 1 + m ^ 2 / c = 1 / c := by
    rw [eq_div_iff hc', add_mul, div_mul_cancel₀ _ hc', hcdef]
    ring
  refine
    { eta_nonneg := by positivity
      y_nonneg := by positivity
      sigma_nonneg := fun i => by positivity
      sigma_mono := fun i j hij => ?_
      a_nonneg := fun i => div_nonneg (integral_nonneg fun _ => by positivity) hc.le
      t_nonneg := fun i => div_nonneg (hH0 i) hc.le
      p_nonneg := fun i => div_nonneg (residualMass_nonneg _) hc.le
      g_nonneg := fun i => div_nonneg (residualExcess_nonneg hcd _) hc.le
      sum_sigma := ?_
      sum_p := ?_
      sum_g := ?_
      sum_a := ?_
      sum_t := ?_
      gram_jacobi := fun i => ?_
      gram_energy := fun i => ?_
      t_le := fun i => ?_
      omega_ge := ?_
      y_le := ?_
      moment := ?_ }
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hs0 i) (hsm hij) 2) hc.le
  · rw [← Finset.sum_div, htr]
    field_simp
    linarith
  · rw [← Finset.sum_div, hmass]
  · rw [← Finset.sum_div, hexc]
    field_simp
    linarith
  · rw [← Finset.sum_div, hZ]
    field_simp
    ring
  · rw [← Finset.sum_div, hall]
    field_simp
    linarith
  · rw [hη]
    have h := div_le_div_of_nonneg_right (hG1 i) (sq_nonneg c)
    convert h using 1
    · field_simp
      ring
    · field_simp
  · rw [hη]
    have h3 := hG2 i
    rw [hT i, show ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e i⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) = E / 4 - (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) / 2 by linarith [hS i]] at h3
    have h := div_le_div_of_nonneg_right h3 (sq_nonneg c)
    convert h using 1
    · field_simp
      ring
    · field_simp
      ring
  · have h3 := hsingle i
    rw [hT i, hcomp i] at h3
    conv_rhs at h3 => rw [hsh]
    have h := div_le_div_of_nonneg_right h3 hc.le
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  · rw [hη, ← Finset.sum_div]
    have h3 : m ^ 2 * ∑ i : Fin 5, s i.castSucc ^ 2 ≤ 6 * (m ^ 2 - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))) := by
      rw [Fin.sum_univ_castSucc] at htr
      have h4 : Fin.last 5 = (5 : Fin 6) := rfl
      rw [h4] at htr
      have h5 : S = ((∑ i : Fin 5, s i.castSucc ^ 2) + s 5 ^ 2) / 6 := by linarith
      rw [h5] at hperp
      linarith
    have h := div_le_div_of_nonneg_right h3 (sq_nonneg c)
    convert h using 1 <;> field_simp
  · have h := div_le_div_of_nonneg_right hmom1 hc.le
    refine le_trans (le_of_eq ?_) h
    ring
  · have hQ : 0 ≤ ∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hcan : ∀ z : ℝ, c * (z / c) = z := fun z => mul_div_cancel₀ z hc'
    refine moment_of_raw (c := c) (η := m ^ 2 / c)
      (y := 6 * (∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2) / c) (σ := fun i => s i ^ 2 / c)
      (p := fun i => residualMass u (b i) / c) (g := fun i => residualExcess u (b i) / c)
      (κ := fun i => cubicMoment u (e 0) (e i) (b i)) hc (by positivity)
      (by positivity) (fun i => by positivity)
      (fun i => div_nonneg (residualMass_nonneg _) hc.le)
      (fun i => div_nonneg (residualExcess_nonneg hcd _) hc.le) ?_ ?_ ?_ (fun i => ?_)
      (fun i => ?_) ?_
    · rw [← Finset.sum_div, htr]
      field_simp
      linarith
    · rw [← Finset.sum_div, hexc]
      field_simp
      linarith
    · simpa only [hcan] using hk0
    · simpa only [hcan] using (hk1 i).1
    · have h := (hk1 i).2
      refine h.trans (le_of_eq ?_)
      field_simp
    · have h1 : ∀ i, √(s i ^ 2) = s i := fun i => Real.sqrt_sq (hs0 i)
      have h2 : ∀ q : ℝ, 6 * q / 6 = q := fun q => by ring
      have h3 : √(m ^ 2) = m := Real.sqrt_sq (norm_nonneg _)
      have h4 : S = c - W := by linarith
      simp only [hcan, h1, h2, h3]
      refine hmom2.trans (le_of_eq ?_)
      rw [hexc, h4]
      field_simp
      ring

/-- **The energy bound of `pr:five`**: `E ≤ 5 (1 - |ū|²)` for a stable link `S⁵ → S⁵` with
`|ū| < 1` (`main.tex` lines 828–830). -/
theorem energy_le_five_c_d5 (hu : IsStableLink 5 5 u) (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 5 * (1 - ‖sphereAverage u‖ ^ 2) := by
  obtain ⟨e, b, s, hs0, hsm, hA, hA'⟩ := exists_singular_frames (n := 6)
    (by rw [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin]) (firstHarmonic u)
  have h := (fiveSphereData_of_frames hu hc hs0 hsm hA hA').r_nonpos
  rwa [sub_nonpos, div_le_iff₀ hc] at h

end HarmonicMap
