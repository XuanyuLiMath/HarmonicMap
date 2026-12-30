module

public import HarmonicMap.SixSphere.SelfHighSum

/-!
# Stress contribution to the adjacent terms

III.1.16, `main.tex` lines 8272–8279 and 8383–8393. The term
from the exterior product adds twice the coefficient to every
adjacent pair starting in degree two.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Shift a convergent adjacent series by the constant 2c. -/
theorem self_stress_shift {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (G L J c : ℝ) :
    let D := sixHarmonics u x
    let A := fun g j => 9 / 22 * 0.44 * (cDegree j - 22) - 16 * g - 52.5 * L - 2 * J
    (∑' i : ℕ, A G (2 * i + 2) * D.N (2 * i + 2)) + 2 * c * (∑' i : ℕ, D.N (2 * i + 2)) =
      ∑' i : ℕ, A (G - c / 8) (2 * i + 2) * D.N (2 * i + 2) := by
  intro D A
  obtain ⟨-, -, hN, -⟩ := self_spectral_summable hu hharm hF hs
  have he : Function.Injective (fun i : ℕ => 2 * i + 2) := fun _ _ h => by simpa using h
  have hn : Summable fun i : ℕ => D.N (2 * i + 2) := hN.comp_injective he
  have ha : Summable fun i : ℕ => A G (2 * i + 2) * D.N (2 * i + 2) := by
    have h := self_adjacent_summable hu hharm hF hs G L J 0
    simp only [mul_zero, add_zero] at h
    exact h
  rw [← tsum_mul_left, ← ha.tsum_add (hn.mul_left (2 * c))]
  exact tsum_congr fun i => by unfold A; ring

end HarmonicMap
