module

public import HarmonicMap.SixSphere.SelfWHOneMatrix
public import HarmonicMap.SixSphere.SelfWHOneReindex
import Mathlib.Tactic.Linarith

/-!
# A lower bound for odd data in terms of height energy

III.4F.1 of `main.tex`. Apply (WH4) to the odd inputs and the even outputs
of height multiplication. The height energy may be an upper bound.
-/

public section

namespace HarmonicMap

/-- Only the actual mass and energy of the odd input and its height multiple enter the bound. -/
theorem self_wh_one_spectral (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hz : ∀ j, x (2 * j) = 0) (h₁ : x 1 = 0) (h₀ : y 0 = 0)
    (h : ∀ j, y (j + 1) ≤ selfWHOneStep j * x j + selfWHOneStep (j + 1) * x (j + 2))
    {P E M H S : ℝ} (hp : HasSum (fun j => x j ^ 2) P)
    (he : HasSum (fun j => sphericalEigenvalue 6 j * x j ^ 2) E)
    (hm : HasSum (fun j => y j ^ 2) M)
    (hs : HasSum (fun j => sphericalEigenvalue 6 j * y j ^ 2) S) (hu : H ≤ S) :
    60 * P + 10 * (P - x 3 ^ 2) ≤
      7.0376 * (E - H + 6 * M) + 0.6763 * E - 58.24 * P + 8.25 * M := by
  have hz' (j : ℕ) : y (2 * j + 1) = 0 := by
    refine le_antisymm ((h _).trans ?_) (hy _)
    rw [hz, show 2 * j + 2 = 2 * (j + 1) by omega, hz, mul_zero, mul_zero, add_zero]
  obtain ⟨hxM, hxE⟩ := self_wh_one_reindex_odd hp he hz h₁
  obtain ⟨hyM, hyE⟩ := self_wh_one_reindex_even hm hs hz' h₀
  have hfirst : y 2 ≤ selfWHOneStep 2 * x 3 := by
    simpa only [h₁, mul_zero, zero_add] using h 1
  have hstep (i : ℕ) :
      y (2 * (i + 1) + 2) ≤ selfWHOneStep (2 * i + 3) * x (2 * i + 3) +
        selfWHOneStep (2 * i + 4) * x (2 * (i + 1) + 3) := by
    rw [show 2 * (i + 1) + 2 = 2 * i + 3 + 1 by omega,
      show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega]
    exact h (2 * i + 3)
  have hb := self_wh_one_matrix (fun i => x (2 * i + 3)) (fun i => y (2 * i + 2))
    (fun _ => hx _) (fun _ => hy _) hfirst hstep hxM hxE hyM hyE
  refine hb.trans ?_
  linarith only [hu]

end HarmonicMap
