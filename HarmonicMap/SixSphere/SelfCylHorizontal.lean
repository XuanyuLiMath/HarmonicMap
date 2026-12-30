module

public import HarmonicMap.Defs.SelfCyl
import Mathlib.Tactic.Ring

/-!
# Horizontal coordinate multiplication on the cylinder

III.2A.1 and III.4E.3 of `main.tex`. The radius factor supplies
one power for the raised angular harmonic. For the lowered harmonic
there are two extra powers of radius, giving the difference of two
height monomials.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem cyl_horizontal_atom (a : 𝔽) (n k : ℕ) (v : 𝓗) :
    (fun z : ℝ => Real.sqrt (1 - z ^ 2) • sphereMul 5 a (selfCylAtom n k v z)) =
      selfCylAtom n (k + 1) (sphereMul 5 a v) := by
  funext z
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · simp only [selfCylAtom, ite_eq_left hz, map_smul, smul_smul, pow_succ]
    rw [mul_comm (Real.sqrt _) _, mul_assoc]
  · simp [selfCylAtom, hz]

private theorem cyl_horizontal_split (n k : ℕ) (u v : 𝓗) :
    selfCylAtom n (k + 2) (u + v) = selfCylAtom n (k + 2) u +
      (selfCylAtom n k v - selfCylAtom (n + 2) k v) := by
  funext z
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · have hs : 0 ≤ 1 - z ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))
    have he : z ^ n * Real.sqrt (1 - z ^ 2) ^ (k + 2) =
        z ^ n * Real.sqrt (1 - z ^ 2) ^ k - z ^ (n + 2) * Real.sqrt (1 - z ^ 2) ^ k := by
      rw [pow_add (Real.sqrt _) k 2, pow_add z n 2, Real.sq_sqrt hs]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, selfCylAtom, ite_eq_left hz, smul_add]
    rw [← sub_smul, ← he]
  · simp [selfCylAtom, hz]

/-- Multiplication by a horizontal coordinate increases total degree by at most one. -/
theorem self_cyl_horizontal {j : ℕ} {U : ℝ → 𝓗} (hu : U ∈ selfCylSpan j) (a : 𝔽) :
    (fun z : ℝ => Real.sqrt (1 - z ^ 2) • sphereMul 5 a (U z)) ∈ selfCylSpan (j + 1) := by
  let T : (ℝ → 𝓗) →ₗ[ℝ] (ℝ → 𝓗) :=
    { toFun := fun W z => Real.sqrt (1 - z ^ 2) • sphereMul 5 a (W z)
      map_add' := by
        intro W X
        funext z
        simp only [Pi.add_apply, map_add, smul_add]
      map_smul' := by
        intro c W
        funext z
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_comm (Real.sqrt _) c] }
  have atom (n k : ℕ) (h : n + k ≤ j + 1) (v : 𝓗) (hv : v ∈ sphericalHarmonic 5 k) :
      selfCylAtom n k v ∈ selfCylSpan (j + 1) :=
    Submodule.subset_span ⟨n, k, h, v, hv, rfl⟩
  change T U ∈ selfCylSpan (j + 1)
  unfold selfCylSpan at hu
  induction hu using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨n, k, h, v, hv, rfl⟩ := hW
    have ht : T (selfCylAtom n k v) = selfCylAtom n (k + 1) (sphereMul 5 a v) :=
      cyl_horizontal_atom a n k v
    rw [ht]
    cases k with
    | zero =>
      rw [(sphereMul_zero_dirStep a a hv hv).1]
      exact atom n 1 (by omega) _ (dirStep_mem 1 a v)
    | succ k =>
      rw [(sphereMul_eq_dirStep_add (l := k) a hv).1, cyl_horizontal_split]
      exact Submodule.add_mem _ (atom n (k + 2) (by omega) _ (dirStep_mem _ a v))
        (Submodule.sub_mem _ (atom n k (by omega) _ (dirStep_mem k a v))
          (atom (n + 2) k (by omega) _ (dirStep_mem k a v)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add W X _ _ hW hX => rw [map_add]; exact Submodule.add_mem _ hW hX
  | smul c W _ hW => rw [map_smul]; exact Submodule.smul_mem _ c hW

end HarmonicMap
