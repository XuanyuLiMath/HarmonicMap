module

public import P2.Work_cu3b
public import P2.DefsComparisonCore

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The current of the diagonal correction with itself is bounded below by its trace and above by
the residual (`main.tex` lines 2663–2668; II.5.2, II.D.1). -/
theorem integral_currentPairing_corrMap_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {T : TestCoeffs} (h0 : ∑ i, x i * T.p i = 0) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ
        ∂(sphereMeasure (𝔼 6))
      ≤ -(firstHarmonicMass u / 7) * ∑ i, (x i * T.p i) ^ 2
        + 7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) * T.correction x := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hcm : ∀ j, corrMap u e T (e j) = T.p j • normalizedHarmonic u (e j) := fun j => by
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  have hAV : ∀ v, firstHarmonic u v = √(firstHarmonicMass u) • normalizedHarmonic u v := fun v => by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne',
      one_smul]
  have hss : √(firstHarmonicMass u) * √(firstHarmonicMass u) = firstHarmonicMass u :=
    Real.mul_self_sqrt hs.le
  have hinner : ∀ i j, ⟪firstHarmonic u (e i), corrMap u e T (e j)⟫
      = if i = j then √(firstHarmonicMass u) * x i * T.p i else 0 := by
    intro i j
    rw [hcm j, real_inner_smul_right, hAV (e i), real_inner_smul_left, hVij i j]
    split_ifs with h
    · subst h; ring
    · ring
  have hnb : ∀ i, ‖corrMap u e T (e i)‖ ^ 2 = x i * T.p i ^ 2 := by
    intro i
    rw [hcm i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      hVij i i, ite_eq_left rfl]; ring
  have hbound := (integral_currentPairing_clm_bounds (d := 6) hu.contDiffOn (corrMap u e T) e).2
  refine hbound.trans ?_
  -- trace vanishes
  have htrace : (∑ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫) = 0 := by
    have h : ∀ i, ⟪firstHarmonic u (e i), corrMap u e T (e i)⟫
        = √(firstHarmonicMass u) * (x i * T.p i) := fun i => by
      rw [hinner i i, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, h0, mul_zero]
  -- double sum is s ∑ (x_i p_i)²
  have hdouble : (∑ i, ∑ j, ⟪firstHarmonic u (e i), corrMap u e T (e j)⟫
      * ⟪firstHarmonic u (e j), corrMap u e T (e i)⟫)
      = firstHarmonicMass u * ∑ i, (x i * T.p i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hinner i i, ite_eq_left rfl,
        show √(firstHarmonicMass u) * x i * T.p i * (√(firstHarmonicMass u) * x i * T.p i)
          = (√(firstHarmonicMass u) * √(firstHarmonicMass u)) * (x i * T.p i) ^ 2 from by ring, hss]
    · intro j _ hj
      rw [hinner i j]
      split_ifs with h
      · exact absurd h.symm hj
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  -- the series part
  have hseries : (∑' j : ℕ, ((j : ℝ) + (6 : ℕ) + 1)
        * ∑ i, harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, corrMap u e T (e i)⟫))
      ≤ 7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) * T.correction x := by
    have q1 : ∀ i, Summable fun j : ℕ => ((j : ℝ) + (6 : ℕ) + 1)
        * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) := by
      intro i
      have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) {0}ᶜ :=
        ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
      have s1 : Summable fun j : ℕ => ((j : ℝ) + 2)
          * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) := by
        have h := (summable_nat_add_iff 2).mpr (summable_mul_harmonicComponentSq (d := 6) hg)
        simpa using h
      have s2 : Summable fun j : ℕ =>
          harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, corrMap u e T (e i)⟫ : ℝ)) :=
        (hasSum_degree_tail (d := 6) hg).1.summable
      refine (s1.add (Summable.mul_left 5 s2)).congr fun j => ?_
      push_cast; ring
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun i _ => q1 i)]
    simp only [Nat.cast_ofNat]
    refine (Finset.sum_le_sum fun i _ =>
      tsum_seven_degree_le hu hharm (corrMap u e T (e i))).trans ?_
    rw [TestCoeffs.correction, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [hnb i]; ring
  rw [htrace, hdouble]
  have h7 : ((6 : ℕ) : ℝ) + 1 = 7 := by norm_num
  rw [h7, show ((0 : ℝ) ^ 2 - firstHarmonicMass u * ∑ i, (x i * T.p i) ^ 2) / 7
      = -(firstHarmonicMass u / 7) * ∑ i, (x i * T.p i) ^ 2 from by ring]
  linarith [hseries]
