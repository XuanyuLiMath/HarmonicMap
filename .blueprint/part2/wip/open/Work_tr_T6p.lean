module

public import P2.Work_tr_T6
public import P2.NormalizedFrame

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- **(T6')** The two terms of the test trace in `χ₀` combine to the completed square
`-(C₁ s + P_c c B)² / (D_p t · s)` when `a + b = 1` and `∑ x_i p_i = 0` (`main.tex` line 1423). -/
theorem testTrace_chi_eq (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) (hab : T.a + T.b = 1)
    (hp : ∑ i, x i * T.p i = 0) (hDp : T.Dp (linkEnergy u - 6) ≠ 0) :
    (T.χ₀ (sixScalars u x)) ^ 2 * (6.25 * T.r - (T.r - 2) * linkEnergy u)
        - 2 * (T.χ₀ (sixScalars u x)) * ((12 + 0.25 * T.r) / 7
              * (∑ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫)
            + 13.5 / 7 * (∑ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫)
            + T.c / √(firstHarmonicMass u) * (6.25 * T.r * ‖sphereAverage u‖ ^ 2))
      = -(T.C₁ * firstHarmonicMass u + T.Pc * T.c * ‖sphereAverage u‖ ^ 2) ^ 2
          / (T.Dp (linkEnergy u - 6) * firstHarmonicMass u) := by
  set s := firstHarmonicMass u with hsdef
  obtain ⟨_, _, hsum⟩ := normalized_frame hF hs
  have hsqs : √s * √s = s := Real.mul_self_sqrt hs.le
  have hsq0 : √s ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hinvs : (√s)⁻¹ * s = √s := by rw [inv_mul_eq_div, Real.div_sqrt]
  -- `⟨A e_i, V e_i⟩ = √s x_i`
  have hAV : ∀ i, ⟪firstHarmonic u (e i), normalizedHarmonic u (e i)⟫ = √s * x i := fun i => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_right, hF.inner_firstHarmonic i i,
      if_pos rfl]
    simp only [← hsdef]
    rw [← mul_assoc, hinvs]
  -- the two column sums
  have hcolLa : ∑ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫ = √s * (7 * T.a) := by
    have col : ∀ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫
        = √s * T.a * x i + √s * (x i * T.p i) := fun i => by
      rw [rotMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
        real_inner_smul_right, hAV]; ring
    rw [Finset.sum_congr rfl fun i _ => col i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, hp]
    ring
  have hcolLb : ∑ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫ = √s * (7 * T.b) := by
    have col : ∀ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫
        = √s * T.b * x i + √s * T.kZ * (x i * T.p i) := fun i => by
      rw [testMatrix, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
        real_inner_smul_right, hAV]; ring
    rw [Finset.sum_congr rfl fun i _ => col i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, hp]
    ring
  have hDpeq : (6.25 : ℝ) * T.r - (T.r - 2) * linkEnergy u = T.Dp (linkEnergy u - 6) := by
    rw [TestCoeffs.Dp, TestCoeffs.Dc]; ring
  rw [hcolLa, hcolLb, hDpeq, TestCoeffs.χ₀]
  simp only [sixScalars, ← hsdef, TestCoeffs.C₁, TestCoeffs.Pc]
  rw [show T.b = 1 - T.a from by linarith]
  obtain ⟨rt, hrt⟩ : ∃ rt, √s = rt := ⟨_, rfl⟩
  have hrt0 : rt ≠ 0 := hrt ▸ hsq0
  have hs2 : s = rt ^ 2 := by rw [← hrt, Real.sq_sqrt hs.le]
  rw [hrt, hs2]
  field_simp
  ring