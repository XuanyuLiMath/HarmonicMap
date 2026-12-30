module

public import HarmonicMap.Analysis.BandOperator
public import HarmonicMap.Defs.HarmonicLadder

/-!
# Adjacent degrees under multiplication by one coordinate

III.3E.1, `main.tex` lines 13107–13133. The two adjacent sums are
separately absolutely convergent. Compute one column using the
two parts of the coordinate product, including the bottom degree.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]

private theorem moment_one_column {d : ℕ} {T : 𝓗 →L[ℝ] 𝓗} (ht : HarmonicLadder d H T)
    (x y : 𝓗) (j : ℕ) :
    let P := fun i => (H i).starProjection
    ⟪T x, P (j + 1) y⟫ = ⟪T (P (j + 2) x), P (j + 1) y⟫ +
      ⟪T (P j x), P (j + 1) y⟫ := by
  intro P
  obtain ⟨a, ha, b, hb, h, -⟩ := ht.succ j _ (Submodule.starProjection_apply_mem _ y)
  have hp {i} {z : 𝓗} (hz : z ∈ H i) : ⟪P i x, z⟫ = ⟪x, z⟫ := by
    rw [real_inner_comm, inner_starProjection_of_mem hz, real_inner_comm]
  have h₁ : ⟪P (j + 2) x, b⟫ = 0 :=
    ht.orthogonal (j + 2) j (by omega) _ (Submodule.starProjection_apply_mem _ _) b hb
  have h₂ : ⟪P j x, a⟫ = 0 :=
    ht.orthogonal j (j + 2) (by omega) _ (Submodule.starProjection_apply_mem _ _) a ha
  change T (P (j + 1) y) = a + b at h
  simp only [ht.symm, h, inner_add_right, hp ha, hp hb, h₁, h₂, add_zero, zero_add]

/-- The two adjacent diagonals for a coordinate on the sphere. -/
theorem self_moment_one_band {d : ℕ} {T : 𝓗 →L[ℝ] 𝓗} (ht : HarmonicLadder d H T)
    (hP : ∀ x y : 𝓗, HasSum (fun j => ⟪(H j).starProjection x, (H j).starProjection y⟫) ⟪x, y⟫)
    (x y : 𝓗) :
    let P := fun i => (H i).starProjection
    HasSum (fun j => ⟪T (P j x), P (j + 1) y⟫ + ⟪T (P (j + 1) x), P j y⟫) ⟪T x, y⟫ := by
  intro P
  let f := fun j => ⟪T (P j x), P (j + 1) y⟫
  let g : ℕ → ℝ := fun j => if j = 0 then 0 else f (j - 1)
  have hf : Summable f := summable_inner_band hP T 1 x y
  have hg : HasSum g (∑' j, f j) := by
    have hg' : HasSum (fun i => g (i + 1)) (∑' j, f j) := by simpa [g] using hf.hasSum
    simpa [Finset.sum_range_one, g] using (hasSum_nat_add_iff 1 (f := g)).mp hg'
  have hy : HasSum (fun j => ⟪T x, P j y⟫) ⟪T x, y⟫ := by
    refine (hP (T x) y).congr_fun fun j => ?_
    symm
    rw [real_inner_comm, inner_starProjection_of_mem (Submodule.starProjection_apply_mem _ _),
      real_inner_comm]
  have hv := hf.hasSum.add (hy.sub hg)
  rw [add_comm (_ : ℝ) (_ - _), sub_add_cancel] at hv
  refine hv.congr_fun fun j => congrArg (f j + ·) ?_
  cases j with
  | zero =>
    have h₀ : T (P 0 y) ∈ H 1 := (ht.zero _ (Submodule.starProjection_apply_mem _ _)).1
    rw [show g 0 = 0 by simp [g], sub_zero, ht.symm, ht.symm,
      real_inner_comm (T (P 0 y)) (P 1 x), inner_starProjection_of_mem h₀, real_inner_comm]
  | succ j =>
    symm
    change ⟪T x, P (j + 1) y⟫ - g (j + 1) = _
    rw [moment_one_column ht x y j, show g (j + 1) = f j by simp [g]]
    exact add_sub_cancel_right _ _

end HarmonicMap
