module

public import HarmonicMap.Link.JacobiBilin
public import HarmonicMap.Link.Stress

/-!
# The entries of the two Gram matrices

`main.tex` lines 493–503 before division by `c`: the Cauchy–Schwarz inequality for `H` on the pair
`Z_a, W_b`, the one for the weight `|∇u|²` on the pair `⟨ξ, a⟩, b · u`, and `∑ |Z_{e_i}|² = E`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- The first identity of `eq:totals` (`main.tex` line 472): `∑ ∫ |Z_{e_i}|² = E` over an
orthonormal source basis. -/
theorem sum_integral_normSq_conformalField {ι : Type*} [Fintype ι]
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    ∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Weighted Cauchy–Schwarz on the sphere for two functions. -/
theorem sphere_sq_integral_mul_mul_le {w f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) (hw0 : ∀ ξ, 0 ≤ w ξ) :
    (∫ ξ, w ξ * (f ξ * g ξ) ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) ^ 2
      ≤ (∫ ξ, w ξ * f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        * ∫ ξ, w ξ * g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The Gram determinant of `⟨ξ, a⟩, b · u` for the weight `|∇u|²` (`main.tex` lines 496–502). -/
theorem energy_gram_le (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ((d : ℝ) / (d + 1) * ⟪firstHarmonic u a, b⟫) ^ 2
      ≤ (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        * ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hw : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val hne
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have h := sphere_sq_integral_mul_mul_le hw
    (continuous_subtype_val.inner (continuous_const (y := a)) : Continuous fun
      ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫)
    ((continuous_const (y := b)).inner hc) fun ξ => by
      unfold gradNormSq
      positivity
  rw [← integral_gradNormSq_mul_inner_mul_inner hu hharm a b]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [real_inner_comm b (u ξ)]
  ring

end General

/-- The Gram determinant of `Z_a, W_b` for `H` on `S⁵`, where `δ = h - d + 2 = 1`
(`main.tex` lines 447 and 495–500). -/
theorem jacobi_gram_le_d5 {u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (hu : IsStableLink 5 5 u) (a b : EuclideanSpace ℝ (Fin 6)) :
    (5 / 6 * ⟪firstHarmonic u a, b⟫) ^ 2
      ≤ (∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        * shiftedJacobiForm (hShift 5) u (linkTestField u b) := by
  have hs := hu.toIsSmoothLink
  have hsh : hShift 5 = (4 : ℝ) := by
    rw [hShift]
    norm_num
  have hZ := conformalField_isLinkVariation (d := 5) (k := 5) hs a
  have hJ := sq_sum_shiftedJacobiBilin_le (d := 5) (k := 5) (ι := Unit) hs.contDiffOn hu.stable
    (V := fun _ => conformalField u a) (W := fun _ => linkTestField u b) (fun _ => hZ)
    fun _ => linkTestField_isLinkVariation (d := 5) (k := 5) u hs b
  simp only [Finset.univ_unique, Finset.sum_singleton] at hJ
  rw [shiftedJacobiBilin_conformalField_linkTestField (d := 5) (k := 5) (by norm_num) hs
      hu.harmonic, ← shiftedJacobiBilin_self (hShift 5) u (conformalField u a),
    shiftedJacobiBilin_conformalField (d := 5) (k := 5) hs hu.harmonic _ _ hZ] at hJ
  simp only [real_inner_self_eq_norm_sq] at hJ
  have h1 : hShift 5 - ((5 : ℕ) : ℝ) + 2 = 1 := by
    rw [hsh]
    norm_num
  rw [h1] at hJ
  push_cast at hJ
  norm_num at hJ ⊢
  exact hJ

end HarmonicMap
