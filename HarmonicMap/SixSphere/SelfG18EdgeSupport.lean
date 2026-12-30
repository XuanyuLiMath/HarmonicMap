module

public import HarmonicMap.Sphere.DirStepSums

/-!
# The two downward steps of a mixed quadratic

III.1.26, `main.tex` lines 10159–10211. Commuting the lowering steps
identifies the two surviving entries. Their squared norms give the
normalization of the mixed quadratic.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Support on the pair `i,7` after two steps forces equal mass on its two
first steps and gives the factor `63` for either ordered second step. -/
theorem self_g_eighteen_edge_support (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {φ : Lp ℝ 2 (sphereMeasure 𝔼)} (hφ : φ ∈ sphericalHarmonic 6 2)
    (h : ∀ c d : Fin 7,
      ¬ ((c = i.castSucc ∧ d = Fin.last 6) ∨ (c = Fin.last 6 ∧ d = i.castSucc)) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) = 0) :
    (∀ k, k ≠ i.castSucc → k ≠ Fin.last 6 → dirStep 6 1 (e k) φ = 0) ∧
      ‖dirStep 6 1 (e i.castSucc) φ‖ ^ 2 = ‖dirStep 6 1 (e (Fin.last 6)) φ‖ ^ 2 ∧
      63 * ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e i.castSucc) φ)‖ ^ 2 = ‖φ‖ ^ 2 := by
  let C := fun c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) φ)
  have hrow (c : Fin 7) : ‖dirStep 6 1 (e c) φ‖ ^ 2 = 7 * ∑ d, ‖C c d‖ ^ 2 := by
    have hr := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e c) φ)).1
    norm_num at hr
    exact hr.symm
  have hs (k : Fin 7) (hk : k ≠ i.castSucc) (hk' : k ≠ Fin.last 6) :
      dirStep 6 1 (e k) φ = 0 := by
    have hz (d : Fin 7) : C k d = 0 :=
      h k d fun z => z.elim (fun w => hk w.1) (fun w => hk' w.1)
    have hr := hrow k
    simpa [hz] using hr
  have hne := (Fin.castSucc_lt_last i).ne
  have hi := hrow i.castSucc
  have hj := hrow (Fin.last 6)
  rw [sum_eq_single_of_mem (Fin.last 6) (mem_univ _) (fun d _ hd => by
    have hz : C i.castSucc d = 0 :=
      h _ _ fun z => z.elim (fun w => hd w.2) (fun w => hne w.1)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)])] at hi
  rw [sum_eq_single_of_mem i.castSucc (mem_univ _) (fun d _ hd => by
    have hz : C (Fin.last 6) d = 0 :=
      h _ _ fun z => z.elim (fun w => hne.symm w.1) (fun w => hd w.2)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]),
    show C (Fin.last 6) i.castSucc = C i.castSucc (Fin.last 6) from
      dirStep_second_comm (e i.castSucc) (e (Fin.last 6)) hφ] at hj
  refine ⟨hs, hi.trans hj.symm, ?_⟩
  have ht := (sum_normSq_dirStep e 1 hφ).1
  rw [← sum_subset (subset_univ ({i.castSucc, Fin.last 6} : Finset (Fin 7))) (fun k _ hk => by
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [hs k hk.1 hk.2]), sum_insert (by simpa only [mem_singleton] using hne),
    sum_singleton, hi, hj] at ht
  unfold C at ht
  norm_num at ht ⊢
  linarith only [ht]

end HarmonicMap
