module

public import HarmonicMap.Defs.Reduction
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.InitialBounds

/-!
# II.4: the elementary relations of a link are a `Coupled` instance

`main.tex` lines 1680–1690. The lemma `degree_coupling`, the degree sums `degreeMass_sums` and
`reducedScalar_relations`, and `energy_splitting` together say that the scalars of a smooth link
with `s > 0` and `t > 0` satisfy every elementary relation collected in `SixHarmonics.Coupled`.
-/

@[expose] public section

namespace HarmonicMap

/-- The scalars of a smooth link `S⁶ → S^k` in a singular frame, with `s > 0` and `E > 6`, satisfy
the elementary relations of `SixHarmonics.Coupled`: the masses and pairings are nonnegative, the
spectral series converges, `0 ≤ v_* ≤ 1`, `w ≤ z/8 + 1.75 z e_*`, and `(E.PL)`, `(E.27)`, `θ ≥ 0`
hold (`main.tex` lines 1680–1690). -/
theorem coupled_sixHarmonics {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hx : 0 ≤ x 0) :
    (sixHarmonics u x).Coupled := by
  have ht' : 0 < linkEnergy u - 6 := by linarith
  have hB : (0 : ℝ) ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  -- degree masses are nonnegative
  have hdegnn : ∀ j, 0 ≤ degreeMass u j := fun j => by
    rw [degreeMass]
    exact Finset.sum_nonneg fun α _ => harmonicComponentSq_nonneg 6 j fun ξ => u ξ α
  -- `q_j ≥ 0`
  have hq : ∀ j, 0 ≤ (sixHarmonics u x).q j := fun j => by
    change (0 : ℝ) ≤ if j = 1 then 0 else degreeMass u j / (linkEnergy u - 6)
    split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (hdegnn j) ht'.le
  -- eigenvalues are nonnegative
  have heig : ∀ j : ℕ, 0 ≤ sphericalEigenvalue 6 j := fun j => by
    have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
    rw [sphericalEigenvalue]; push_cast; nlinarith [hj, mul_nonneg hj hj]
  -- `R₀ > 0`
  have hR : 0 < (sixHarmonics u x).R₀ := by
    change (0 : ℝ) < 1 + 6 * (sixHarmonics u x).eStar
    have he0 : (0 : ℝ) ≤ (sixHarmonics u x).eStar :=
      div_nonneg hB ht'.le
    linarith
  -- `U ≥ 0`
  have hU : 0 ≤ (sixHarmonics u x).U := tsum_nonneg fun i => hq (2 * i + 4)
  -- degree coupling: `(E.PL)`, `(E.27)`, `θ ≥ 0`
  obtain ⟨hN, -, hN2, hθ, -⟩ := degree_coupling hu hF hs ht
  -- Dirichlet series converges
  have hsummable : Summable fun j => sphericalEigenvalue 6 j * (sixHarmonics u x).q j := by
    obtain ⟨-, hsumE, -, -, -⟩ := degreeMass_sums hu
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (heig j) (hq j)) (fun j => ?_)
      (hsumE.summable.div_const (linkEnergy u - 6))
    change sphericalEigenvalue 6 j * (if j = 1 then 0 else degreeMass u j / (linkEnergy u - 6))
      ≤ sphericalEigenvalue 6 j * degreeMass u j / (linkEnergy u - 6)
    split_ifs with h
    · rw [mul_zero]; exact div_nonneg (mul_nonneg (heig j) (hdegnn j)) ht'.le
    · exact le_of_eq (mul_div_assoc _ _ _).symm
  -- `v_* ≥ 0`
  have hv_nonneg : 0 ≤ (sixHarmonics u x).vStar := by
    change (0 : ℝ) ≤ (8 * (sixHarmonics u x).q 2 + 30 * (sixHarmonics u x).U)
      / (sixHarmonics u x).R₀
    exact div_nonneg (by linarith [hq 2, hU]) hR.le
  -- `v_* ≤ 1`, from the bound for the odd degrees
  have hv_le : (sixHarmonics u x).vStar ≤ 1 := by
    obtain ⟨-, -, -, h4, h5, -, -⟩ := reducedScalar_relations hu x hs ht
    have hpos : 0 ≤ (linkEnergy u - 6)
        * ((sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar)) :=
      le_trans (by linarith [h5, hdegnn 3]) h4
    by_contra hcon
    rw [not_le] at hcon
    have hneg : (linkEnergy u - 6)
        * ((sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar)) < 0 :=
      mul_neg_of_pos_of_neg ht' (mul_neg_of_pos_of_neg hR (by linarith))
    linarith
  -- `w ≤ z/8 + 1.75 z e_*`, from `8 (1 - s) ≤ t + 14 B`
  have hs0 : firstHarmonicMass u ≠ 0 := ne_of_gt hs
  have ht0 : linkEnergy u - 6 ≠ 0 := ne_of_gt ht'
  have key : 8 * (1 - firstHarmonicMass u)
      ≤ (linkEnergy u - 6) + 14 * ‖sphereAverage u‖ ^ 2 := by
    obtain ⟨-, hES, -⟩ := energy_splitting hu
    linarith [hES]
  have hw_le : (sixHarmonics u x).w
      ≤ (sixHarmonics u x).z / 8 + 1.75 * ((sixHarmonics u x).z * (sixHarmonics u x).eStar) := by
    have e1 : (sixHarmonics u x).w = (1 - firstHarmonicMass u) / firstHarmonicMass u := rfl
    have e2 : (sixHarmonics u x).z = (linkEnergy u - 6) / firstHarmonicMass u := rfl
    have e3 : (sixHarmonics u x).eStar = ‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6) := rfl
    rw [e1, e2, e3, ← sub_nonneg]
    have hdiff : (linkEnergy u - 6) / firstHarmonicMass u / 8
        + 1.75 * ((linkEnergy u - 6) / firstHarmonicMass u
          * (‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6)))
        - (1 - firstHarmonicMass u) / firstHarmonicMass u
        = ((linkEnergy u - 6) + 14 * ‖sphereAverage u‖ ^ 2 - 8 * (1 - firstHarmonicMass u))
          / (8 * firstHarmonicMass u) := by
      field_simp
      ring
    rw [hdiff]
    exact div_nonneg (by linarith [key]) (by linarith [hs])
  exact
    { s_pos := hs
      t_pos := ht'
      B_nonneg := hB
      X_nonneg := hx
      q_nonneg := hq
      summable := hsummable
      v_nonneg := hv_nonneg
      v_le := hv_le
      w_le := hw_le
      N_le := hN
      N_two := hN2
      θ_nonneg := hθ }

end HarmonicMap
