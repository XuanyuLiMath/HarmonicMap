module

public import HarmonicMap.SixSphere.SelfWHFive
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts

/-!
# The displacement in the higher modes of (4C.5)

III.4E.2, `main.tex` lines 15245–15256. Separate the degree-one
pairing before replacing the strong field by its displacement.
The angular coordinate has no projection in degrees two and higher.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The centered first interaction beyond degree one uses only the displacement modes. -/
theorem self_wh_deviation (y : 𝕋 → ℝ) (p : 𝕋 → 𝔽) (hy : Continuous y) (hp : Continuous p)
    (j : 𝔽) (c : ℝ) :
    let Y := ∫ η, y η ∂σ
    let B := fun n i => harmonicProj 5 n (fun η => p η i - (η : 𝔽) i)
    let V := fun n => harmonicProj 5 n y
    let J := ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p η i)
    HasSum (fun n => c * ⟪V (n + 2), ∑ i : Fin 6, j i • B (n + 2) i⟫)
      (c * (∫ η, (y η - Y) * ⟪p η, j⟫ ∂σ) - c * ⟪V 1, J⟫) := by
  intro Y B V J
  have hs := (hasSum_nat_add_iff' 1).mpr (self_wh_five y p hy hp j c)
  rw [Finset.sum_range_one] at hs
  refine hs.congr_fun fun n => ?_
  have hB : B (n + 2) = fun i => harmonicProj 5 (n + 2) (fun η => p η i) := by
    funext i
    let P : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hm : MemLp (fun η => p η i) 2 σ := memLp_of_continuous_sphere (P.continuous.comp hp)
    have hu : MemLp (fun η : 𝕋 => (η : 𝔽) i) 2 σ :=
      memLp_of_continuous_sphere (P.continuous.comp continuous_subtype_val)
    have hz : harmonicProj 5 (n + 2) (fun η : 𝕋 => (η : 𝔽) i) = 0 := by
      simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
        harmonicProj_inner_linear (d := 5) (EuclideanSpace.single i 1) (by omega : n + 2 ≠ 1)
    simpa only [B, one_mul, neg_one_mul, ← sub_eq_add_neg, one_smul, hz, smul_zero,
      add_zero] using harmonicProj_linear_combo (j := n + 2) 1 (-1)
        hm.coeFn_toLp.symm hu.coeFn_toLp.symm
  rw [hB]

end HarmonicMap
