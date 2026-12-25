module

public import HarmonicMap.SixSphere.LinearHeight
public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Sphere.ParityParts

/-!
# II.5.1: the odd-part refinement of the height energy

`main.tex` lines 1960–1986. For a smooth harmonic link `u : S⁶ → S^k`, a unit target vector `b`
perpendicular to the mean and to the range of the first harmonic, `y = u · b` and `χ = χ₀ + ⟨ξ, a⟩`,
the degrees `0`, `1` of `g = χ y` are controlled (`linear_mul_height_low`), and the extra energy
`10 ∫ g_o²` of the odd part `g_o = χ₀ (z_o · b) + ⟨ξ, a⟩ (p · b)` is added to the degree-two energy
gap (`linear_mul_height_gap_odd`).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The degree-zero component of `g = (χ₀ + ⟨ξ, a⟩) (u · b)` vanishes and its degree-one component
is at most `(4/21) |a|² ∫ (u · b)²`, when `b ⟂ ū` and `b ⟂ A v` (`main.tex` lines 1304–1312; a copy
of the degree bounds of `linear_mul_height_gap`). -/
theorem linear_mul_height_low (hu : IsSmoothLink 6 k u) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k}
    (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6))) :
    harmonicComponentSq 6 0 (fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) = 0 ∧
    harmonicComponentSq 6 1 (fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ))
      ≤ 4 / 21 * ‖a‖ ^ 2 * ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hy0 : ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
    have h := integral_inner (𝕜 := ℝ) (integrable_sphere_of_continuous 6 _ cu) b
    simp only [real_inner_comm _ b] at h ⊢
    exact h.trans hb0
  have hfy : ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [sphere_integral_inner_mul_inner hu.contDiffOn a b, hb1, zero_div]
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (⟪u ξ, b⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul cy)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ, b⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cf.mul cy)
  refine ⟨?_, ?_⟩
  · rw [harmonicComponentSq_zero hg]
    simp only [add_mul]
    rw [integral_add i1 i2, integral_const_mul, hy0, hfy]
    ring
  · have e1 : ∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
      have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        ((continuous_const.mul cy).smul continuous_subtype_val)
      have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪(ξ : 𝔼 6), a⟫ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ ((cf.mul cy).smul continuous_subtype_val)
      have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 6))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        (cy.smul continuous_subtype_val)
      have e2 : ∫ ξ, (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := by
        refine ext_inner_left ℝ fun v => ?_
        rw [← integral_inner j3, inner_zero_right]
        have h := sphere_integral_inner_mul_inner hu.contDiffOn v b
        rw [hb1, zero_div] at h
        refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans h
        simp only [real_inner_smul_right, real_inner_comm v]
        ring
      simp only [add_mul, add_smul]
      rw [integral_add j1 j2]
      simp only [mul_smul]
      rw [integral_smul, e2, smul_zero, zero_add]
    rw [harmonicComponentSq_one hg, e1]
    have h := normSq_integral_linear_mul_le (y := fun ξ => ⟪u ξ, b⟫) cy hy0 a
    push_cast
    linarith

/-- The degree-two energy gap with the odd part: `14 ∫ (χ y)² + 10 ∫ g_o² - (24/7) |a|² ∫ y²`
is at most the energy of `χ y`, where `g_o = χ₀ (z_o · b) + ⟨ξ, a⟩ (p · b)` (`main.tex` lines
1960–1986). -/
theorem linear_mul_height_gap_odd (hu : IsSmoothLink 6 k u) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k}
    (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6))) :
    14 * (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      + 10 * (∫ ξ, (χ₀ * ⟪oddPart u ξ, b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u ξ, b⟫) ^ 2
          ∂(sphereMeasure (𝔼 6)))
      - 24 / 7 * ‖a‖ ^ 2 * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    ≤ ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
        ∂(sphereMeasure (𝔼 6)) := by
  set g : (𝔼 6) → ℝ := fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ) with hgdef
  -- continuity on the sphere
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6) :=
    continuous_sphere_restrict hg.continuousOn
  have hgne := contDiffOn_homExt_comp_neg hg
  have cgn : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (-(ξ : 𝔼 6)) :=
    continuous_sphere_restrict hgne.continuousOn
  -- the degree bounds and the degree energy inequality
  obtain ⟨hN0, hN1⟩ := linear_mul_height_low hu a χ₀ hb0 hb1 hg
  rw [← hgdef] at hN0 hN1
  have hdeg := integral_gradNormSq_ge_degrees hg
  -- even/odd parts and their components
  have hge : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ + g (-ξ))) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_const.mul (hg.add hgne)
  have hgo : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ - g (-ξ))) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_const.mul (hg.sub hgne)
  have hce := harmonicComponentSq_evenPart hg
  have hco := harmonicComponentSq_oddPart hg
  have ge0 : harmonicComponentSq 6 0 (fun ξ => 1 / 2 * (g ξ + g (-ξ)))
      = harmonicComponentSq 6 0 g := by rw [hce 0, ite_eq_left (by decide : Even 0)]
  have ge1 : harmonicComponentSq 6 1 (fun ξ => 1 / 2 * (g ξ + g (-ξ))) = 0 := by
    rw [hce 1, ite_eq_right (by decide : ¬ Even 1)]
  have ge2 : harmonicComponentSq 6 2 (fun ξ => 1 / 2 * (g ξ + g (-ξ)))
      = harmonicComponentSq 6 2 g := by rw [hce 2, ite_eq_left (by decide : Even 2)]
  have ge3 : harmonicComponentSq 6 3 (fun ξ => 1 / 2 * (g ξ + g (-ξ))) = 0 := by
    rw [hce 3, ite_eq_right (by decide : ¬ Even 3)]
  have go0 : harmonicComponentSq 6 0 (fun ξ => 1 / 2 * (g ξ - g (-ξ))) = 0 := by
    rw [hco 0, ite_eq_left (by decide : Even 0)]
  have go1 : harmonicComponentSq 6 1 (fun ξ => 1 / 2 * (g ξ - g (-ξ)))
      = harmonicComponentSq 6 1 g := by rw [hco 1, ite_eq_right (by decide : ¬ Even 1)]
  have go2 : harmonicComponentSq 6 2 (fun ξ => 1 / 2 * (g ξ - g (-ξ))) = 0 := by
    rw [hco 2, ite_eq_left (by decide : Even 2)]
  have go3 : harmonicComponentSq 6 3 (fun ξ => 1 / 2 * (g ξ - g (-ξ)))
      = harmonicComponentSq 6 3 g := by rw [hco 3, ite_eq_right (by decide : ¬ Even 3)]
  have hsumge := sum_harmonicComponentSq_le hge 4
  have hsumgo := sum_harmonicComponentSq_le hgo 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, ge0, ge1, ge2, ge3]
    at hsumge
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, go0, go1, go2, go3]
    at hsumgo
  -- the splitting `∫ g² = ∫ g_e² + ∫ g_o²`
  have hcross : ∫ ξ, 2 * ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6))))
      * (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6))))) ∂(sphereMeasure (𝔼 6)) = 0 := by
    refine sphere_integral_eq_zero_of_odd (f := fun x =>
      2 * ((1 / 2 * (g x + g (-x))) * (1 / 2 * (g x - g (-x))))) fun x => ?_
    simp only [neg_neg]; ring
  have ige2 : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.mul (cg.add cgn)).pow 2)
  have igo2 : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.mul (cg.sub cgn)).pow 2)
  have icross : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6))))
      * (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))))) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((continuous_const.mul (cg.add cgn)).mul (continuous_const.mul
        (cg.sub cgn))))
  have hA : (∫ ξ, ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2
          + (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2) ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, (1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_add ige2 igo2
  have hB : (∫ ξ, (((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2
            + (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2)
          + 2 * ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6))))
              * (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))))) ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2
          + (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2) ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, 2 * ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6))))
            * (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6))))) ∂(sphereMeasure (𝔼 6)) :=
    integral_add (ige2.add igo2) icross
  have hC : (∫ ξ, g (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2
            + (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2)
          + 2 * ((1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6))))
              * (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))))) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hIsum : (∫ ξ, g (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, (1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hC, hB, hA, hcross, add_zero]
  -- convert the goal's integrals
  have hodd_pt : ∀ ξ : 𝔼 6, χ₀ * ⟪oddPart u ξ, b⟫ + ⟪ξ, a⟫ * ⟪evenPart u ξ, b⟫
      = 1 / 2 * (g ξ - g (-ξ)) := fun ξ => by
    simp only [hgdef, oddPart, evenPart, real_inner_smul_left, inner_sub_left, inner_add_left,
      inner_neg_left]
    ring
  have hI1 : (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, g (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
  have hI2 : (∫ ξ, (χ₀ * ⟪oddPart u ξ, b⟫ + ⟪(ξ : 𝔼 6), a⟫ * ⟪evenPart u ξ, b⟫) ^ 2
        ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => congrArg (· ^ 2) (hodd_pt ↑ξ))
  rw [hI1, hI2]
  nlinarith [hN0, hN1, hdeg, hsumge, hsumgo, hIsum]

end HarmonicMap
