module

public import HarmonicMap.SixSphere.InitialBounds

/-!
# III.1.2: the energy dichotomy for self-maps of the six-sphere

Equation (10) forces rigidity up to and including energy six. In the remaining case
it controls the mean relative to the excess energy. For the last bound in (11) we
only need the degree-two term of (9), obtained from Parseval and the stress estimate.
-/

open MeasureTheory Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- The degree-two term in (9) of III.1.2, before division by `E²`. -/
theorem energy_quadratic_le_self (hu : IsStableLink 6 6 u) :
    7 / 4 * harmonicComponentSq 6 2 (gradNormSq (homExt u)) ≤
      linkEnergy u * (355 / 32 - 7 * linkEnergy u / 12) := by
  have hs := hu.toIsSmoothLink
  let e := gradNormSq (homExt u)
  have he := contDiffOn_homExt_gradNormSq hs
  have h0 : harmonicComponentSq 6 0 e = linkEnergy u ^ 2 := harmonicComponentSq_zero he
  have h2 : harmonicComponentSq 6 2 e ≤ energySq u - linkEnergy u ^ 2 := by
    have h := le_hasSum (hasSum_degree_tail (d := 6) he).1 0
      (fun j _ => harmonicComponentSq_nonneg 6 (j + 2) e)
    exact h.trans ((sub_le_self _ (harmonicComponentSq_nonneg 6 1 e)).trans_eq
      (congrArg (fun t => energySq u - t) h0))
  have hZ := harmonic_energy_le_stressMass hs hu.harmonic
  have hV := energy_variance_le le_rfl hu
  norm_num at hV
  dsimp [e] at h2
  linarith only [hV, h2, hZ, harmonicComponentSq_nonneg 6 3 (gradNormSq (homExt u))]

/-- **III.1.2, (10)–(11).** A nonconstant stable self-map is orthogonal or has
strictly positive excess energy, with the stated mean and degree-two bounds. -/
theorem isometry_or_energy_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    let E := linkEnergy u
    let a := (355 / 32 - 7 * E / 12) / 14
    6 < E ∧ ‖sphereAverage u‖ ^ 2 / (E - 6) ≤ a / (E - 6 * a) ∧
      a / (E - 6 * a) < 0.2 ∧
      harmonicComponentSq 6 2 (gradNormSq (homExt u)) / E ^ 2 ≤
        4 / 7 * (355 / (32 * E) - 7 / 12) := by
  have hs := hu.toIsSmoothLink
  have hc := defect_pos 6 6 u hs hnc
  have hT := (energy_splitting hs).1
  have hm := energy_mean_le_self hu
  have hq := energy_quadratic_le_self hu
  set E := linkEnergy u
  set B := ‖sphereAverage u‖ ^ 2
  have hE0 : 0 < E := by linarith only [hc, hT]
  rcases le_or_gt E 6 with hE | hE
  · left
    -- For E ≤ 6, the defect T = E - 6(1-B) satisfies T ≤ E B ≤ a T with a < 1.
    have hEB : E - 6 * (1 - B) ≤ E * B := by
      linarith only [mul_nonneg hc.le (sub_nonneg.mpr hE)]
    have ha : (355 / 32 - 7 * E / 12) / 14 ≤ 0.8 := by linarith only [hE0]
    have hle : E ≤ 6 * (1 - B) := by
      linarith only [hEB, hm, mul_le_mul_of_nonneg_right ha hT]
    refine orthogonal_of_affine 6 6 (by decide) u hs hu.harmonic hc ?_
    apply eq_affine_of_energy_le 6 u hs.contDiffOn
    rw [sphere_integral_normSq_one 6 6 u hs]
    push_cast
    exact hle
  · right
    have ha : 0 < E - 6 * ((355 / 32 - 7 * E / 12) / 14) := by linarith only [hE]
    refine ⟨hE, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (sub_pos.mpr hE) ha]
      linarith only [hm]
    · rw [div_lt_iff₀ ha]
      linarith only [hE]
    · rw [div_le_iff₀ (sq_pos_of_pos hE0)]
      field_simp
      linarith only [hq]

end HarmonicMap
