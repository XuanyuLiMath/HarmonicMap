module

public import HarmonicMap.SixSphere.SelfMomentNineTail
import Mathlib.Tactic.NormNum

/-!
# The four low pairings in the harmonic comparison

III.3E.5, `main.tex` lines 13373–13411. Obtain the signed
series directly from harmonicity and evaluate the four surviving
gaps and scalar coefficients in the given order.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Degree four retains K₄ in the signed inequality for the actual rows of the link. -/
theorem self_moment_nine_four {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ) (m : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ^ 2 ≤ 1)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let n := degreeMass u
    (16.1 + 6 * m) * (β ^ 2 * n 4) ≤
      β ^ 2 * selfMomentTail m n + 18.8 * n 5 +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) -
      β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
        selfMomentPair e 8 0 t d (J 2) (J 1) + selfMomentPair e (-10) 9 t d (J 2) (J 3) +
        selfMomentPair e 12 20 t d (J 4) (J 3)) := by
  intro t d J n
  have h := self_moment_nine_tail hu e f b v m hβ hβ' hn
    (self_moment_pair_series hu hharm e f t d β)
  dsimp only at h
  rw [show sphericalEigenvalue 6 0 - sphericalEigenvalue 6 1 = -6 by
      norm_num [sphericalEigenvalue],
    show (sphericalEigenvalue 6 0 + sphericalEigenvalue 6 1 - 20) / 2 = -7 by
      norm_num [sphericalEigenvalue]] at h
  rw [show sphericalEigenvalue 6 2 - sphericalEigenvalue 6 1 = 8 by
      norm_num [sphericalEigenvalue],
    show (sphericalEigenvalue 6 2 + sphericalEigenvalue 6 1 - 20) / 2 = 0 by
      norm_num [sphericalEigenvalue]] at h
  rw [show sphericalEigenvalue 6 2 - sphericalEigenvalue 6 3 = -10 by
      norm_num [sphericalEigenvalue],
    show (sphericalEigenvalue 6 2 + sphericalEigenvalue 6 3 - 20) / 2 = 9 by
      norm_num [sphericalEigenvalue]] at h
  rw [show sphericalEigenvalue 6 4 - sphericalEigenvalue 6 3 = 12 by
      norm_num [sphericalEigenvalue],
    show (sphericalEigenvalue 6 4 + sphericalEigenvalue 6 3 - 20) / 2 = 20 by
      norm_num [sphericalEigenvalue]] at h
  exact h

end HarmonicMap
