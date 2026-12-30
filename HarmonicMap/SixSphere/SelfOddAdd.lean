module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfOddSeries

/-!
# Additivity of the odd comparison

III.3B, `main.tex` lines 12142–12161. A splitting preserving the
mass, diagonal and adjacent pairings also preserves their infinite
sums. The finite-energy hypotheses pass to both pieces.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_add_series {A B C : ℕ → ℝ} (h : ∀ i, A i = B i + C i)
    (hb : Summable B) (hc : Summable C) :
    (∑' i, A i) = (∑' i, B i) + ∑' i, C i := by
  rw [← hb.tsum_add hc]
  exact tsum_congr h

private theorem odd_add_energy {a b : ℕ → ℝ} (h : ∀ i, 0 ≤ b i) (hle : ∀ i, b i ≤ a i)
    (hs : Summable a) (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * a i)) :
    Summable b ∧ Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * b i) := by
  have hw (i : ℕ) : 0 ≤ sphericalEigenvalue 6 (2 * i + 3) := by
    unfold sphericalEigenvalue
    exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i])
  exact ⟨Summable.of_nonneg_of_le h hle hs, Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hw i) (h i)) (fun i => mul_le_mul_of_nonneg_left (hle i) (hw i)) he⟩

private theorem odd_add_shift {a : ℕ → ℝ} (hs : Summable a)
    (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * a i)) :
    Summable (fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * a (i + 1)) := by
  have hl : Summable (fun i => sphericalEigenvalue 6 (2 * i + 5) * a (i + 1)) :=
    (summable_nat_add_iff 1).mpr he
  exact ((hl.mul_left 2.33).sub (((summable_nat_add_iff 1).mpr hs).mul_left 37.92)).congr
    fun i => by ring

private theorem odd_add_eq {a b c d e a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ}
    (ha : a = a₁ + a₂) (hb : b = b₁ + b₂) (hc : c = c₁ + c₂)
    (hd : d = d₁ + d₂) (he : e = e₁ + e₂) :
    18 * a + b - 2 * c - d - 2 * e =
      (18 * a₁ + b₁ - 2 * c₁ - d₁ - 2 * e₁) + (18 * a₂ + b₂ - 2 * c₂ - d₂ - 2 * e₂) := by
  linarith only [ha, hb, hc, hd, he]

private theorem odd_add_diagonal {v a b : ℕ → ℝ}
    (sa : Summable a) (ea : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * a i))
    (sb : Summable b) (eb : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * b i))
    (hs : ∀ i, v i = a i + b i) :
    let D := fun (n : ℕ → ℝ) i =>
      (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * n (i + 1)
    (∑' i, D v i) = (∑' i, D a i) + ∑' i, D b i := by
  intro D
  refine odd_add_series (A := D v) (fun i => ?_) (odd_add_shift sa ea) (odd_add_shift sb eb)
  unfold D
  rw [hs, mul_add]

private theorem odd_add_source (P V A B : Fin 7 → 𝓛) (hv : ∀ i, V i = A i + B i) :
    (∑ i, ⟪P i, V i⟫) = (∑ i, ⟪P i, A i⟫) + ∑ i, ⟪P i, B i⟫ := by
  simp only [hv, inner_add_right, sum_add_distrib]

/-- Splitting the comparison on two orthogonal blocks. -/
theorem self_odd_add (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) (P : Fin 7 → 𝓛) (V A B : ℕ → Fin 7 → 𝓛)
    (hV : ∀ i r, V i r = A i r + B i r)
    (hs : Summable (fun i => selfOddMass (V i)))
    (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i)))
    (hsplit : ∀ i : ℕ,
      let Q := quadraticOp (fun j => sphereMul 6 (e j)) (selfREWeight δ)
      let h := 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
      let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h
      selfOddMass (V i) = selfOddMass (A i) + selfOddMass (B i) ∧
      (∑ r, ⟪Q (V i r), V i r⟫) =
        (∑ r, ⟪Q (A i r), A i r⟫) + ∑ r, ⟪Q (B i r), B i r⟫ ∧
      (∑ r, ⟪F (V i) r, V (i + 1) r⟫) =
        (∑ r, ⟪F (A i) r, A (i + 1) r⟫) + ∑ r, ⟪F (B i) r, B (i + 1) r⟫) :
    selfOddCost e δ P V = selfOddCost e δ P A + selfOddCost e δ P B ∧
    Summable (fun i => selfOddMass (A i)) ∧
    Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (A i)) ∧
    Summable (fun i => selfOddMass (B i)) ∧
    Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (B i)) := by
  have hn (W : ℕ → Fin 7 → 𝓛) (i) : 0 ≤ selfOddMass (W i) :=
    sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨sa, ea⟩ := odd_add_energy (hn A) (fun i =>
    (le_add_of_nonneg_right (hn B i)).trans_eq (hsplit i).1.symm) hs he
  obtain ⟨sb, eb⟩ := odd_add_energy (hn B) (fun i =>
    (le_add_of_nonneg_left (hn A i)).trans_eq (hsplit i).1.symm) hs he
  refine ⟨?_, sa, ea, sb, eb⟩
  let j := fun i : ℕ => 2 * i + 3
  obtain ⟨ma, ca⟩ := self_odd_series e (selfREWeight δ) (selfREArray δ) j A sa ea
  obtain ⟨mb, cb⟩ := self_odd_series e (selfREWeight δ) (selfREArray δ) j B sb eb
  have hM := odd_add_series (fun i => (hsplit i).2.1) ma mb
  have hC := odd_add_series (fun i => (hsplit i).2.2) ca cb
  have hD := odd_add_diagonal sa ea sb eb (fun i => (hsplit i).1)
  have hp := odd_add_source P _ _ _ (hV 0)
  exact odd_add_eq (hsplit 0).1 hD hp hM hC

end HarmonicMap
