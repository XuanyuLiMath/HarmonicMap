module

public import HarmonicMap.Defs.SelfWR
public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.Ring

/-!
# Mass and energy in a single round parity

III.4F.1 of `main.tex`, (WH4). The first nonzero index can be
three for the odd series and two for the even series. Restrict
both Parseval identities to these arithmetic progressions.
-/

public section

namespace HarmonicMap

private theorem wh_one_reindex {x : ℕ → ℝ} {M E : ℝ} (hm : HasSum (fun j => x j ^ 2) M)
    (he : HasSum (fun j => sphericalEigenvalue 6 j * x j ^ 2) E) (k : ℕ)
    (hz : ∀ j, j ∉ Set.range (fun i : ℕ => 2 * i + k) → x j = 0) :
    HasSum (fun i => x (2 * i + k) ^ 2) M ∧
      HasSum (fun i => selfWRLambda (2 * i + k) * x (2 * i + k) ^ 2) E := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + k) := fun _ _ h => by simpa using h
  have hL (j : ℕ) : sphericalEigenvalue 6 j = selfWRLambda j := by
    unfold sphericalEigenvalue selfWRLambda
    push_cast
    ring
  simp only [hL] at he
  refine ⟨(hi.hasSum_iff (f := fun j => x j ^ 2) ?_).mpr hm,
    (hi.hasSum_iff (f := fun j => selfWRLambda j * x j ^ 2) ?_).mpr he⟩
  · intro j hj
    simp [hz j hj]
  · intro j hj
    simp [hz j hj]

/-- With the linear mode absent, the odd series start at three. -/
theorem self_wh_one_reindex_odd {x : ℕ → ℝ} {M E : ℝ} (hm : HasSum (fun j => x j ^ 2) M)
    (he : HasSum (fun j => sphericalEigenvalue 6 j * x j ^ 2) E)
    (hz : ∀ i : ℕ, x (2 * i) = 0) (h₁ : x 1 = 0) :
    HasSum (fun i => x (2 * i + 3) ^ 2) M ∧
      HasSum (fun i => selfWRLambda (2 * i + 3) * x (2 * i + 3) ^ 2) E := by
  refine wh_one_reindex hm he 3 fun j hj => ?_
  have h : j = 1 ∨ j = 2 * (j / 2) ∨ 2 * ((j - 3) / 2) + 3 = j := by omega
  rcases h with rfl | h | h
  · exact h₁
  · exact (congrArg x h).trans (hz _)
  · exact (hj ⟨_, h⟩).elim

/-- With the constant mode absent, the even series start at two. -/
theorem self_wh_one_reindex_even {x : ℕ → ℝ} {M E : ℝ} (hm : HasSum (fun j => x j ^ 2) M)
    (he : HasSum (fun j => sphericalEigenvalue 6 j * x j ^ 2) E)
    (hz : ∀ i : ℕ, x (2 * i + 1) = 0) (h₀ : x 0 = 0) :
    HasSum (fun i => x (2 * i + 2) ^ 2) M ∧
      HasSum (fun i => selfWRLambda (2 * i + 2) * x (2 * i + 2) ^ 2) E := by
  refine wh_one_reindex hm he 2 fun j hj => ?_
  have h : j = 0 ∨ j = 2 * (j / 2) + 1 ∨ 2 * ((j - 2) / 2) + 2 = j := by omega
  rcases h with rfl | h | h
  · exact h₀
  · exact (congrArg x h).trans (hz _)
  · exact (hj ⟨_, h⟩).elim

end HarmonicMap
