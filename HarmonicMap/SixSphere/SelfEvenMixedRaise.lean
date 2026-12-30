module

public import HarmonicMap.SixSphere.SelfEvenMixedLower
public import HarmonicMap.SixSphere.SelfEvenSkewScalar
import HarmonicMap.SixSphere.SelfRotationEigen
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.DirStep

/-!
# A fourth projection of one angular-linear skew row

III.3C.3, `main.tex` lines 12527–12580. The fourth projection is
the second upward step applied to the cubic. Use the ladder norm
identity before summing over the output index.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_double_up (a b : 𝔼) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    (sphericalHarmonic 6 4).starProjection (sphereMul 6 a (sphereMul 6 b φ)) =
      dirStep 6 4 a (dirStep 6 3 b φ) := by
  rw [(sphereMul_eq_dirStep_add (l := 1) b hφ).1, map_add, map_add]
  have hz : (sphericalHarmonic 6 4).starProjection
      (sphereMul 6 a (dirStep 6 1 b φ)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro ψ hψ
    rw [(sphereMul_eq_dirStep_add (l := 0) a (dirStep_mem 1 b φ)).1, inner_add_right]
    have ho := sphericalHarmonic_orthogonalFamily 6
    exact (congrArg₂ (· + ·) (ho (by decide : 4 ≠ 2) ⟨_, hψ⟩ ⟨_, dirStep_mem _ _ _⟩)
      (ho (by decide : 4 ≠ 0) ⟨_, hψ⟩ ⟨_, dirStep_mem _ _ _⟩)).trans (zero_add _)
  exact (congrArg (dirStep 6 4 a (dirStep 6 3 b φ) + ·) hz).trans (add_zero _)

/-- Sharp row estimate with a zero diagonal, before summing the weights. -/
theorem self_even_mixed_raise (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 6 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (b : Fin 6 → ℝ) (i : Fin 6) (hb : b i = 0) :
    let L := ∑ j : Fin 6, b j • sphereMul 6 (e i.castSucc) (sphereMul 6 (e j.castSucc) (V j))
    ‖(sphericalHarmonic 6 4).starProjection L‖ ^ 2 ≤
      4 / 143 * ∑ j, ∑ k : Fin 6, (b j * selfEvenEntry e (V j) k.castSucc (Fin.last 6)) ^ 2 := by
  intro L
  let R := fun j (k : Fin 6) => b j * selfEvenEntry e (V j) k.castSucc (Fin.last 6)
  let U := ∑ j : Fin 6, b j • dirStep 6 3 (e j.castSucc) (V j)
  have hU : U ∈ sphericalHarmonic 6 3 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (dirStep_mem _ _ _)
  have hz (k) : R i k = 0 := by simp only [R, hb, zero_mul]
  refine self_even_skew_scalar R i hz (self_even_mixed_cubic e V hV hm b)
    (self_even_mixed_lower e V hV hm b i hb) ?_
  have he : (sphericalHarmonic 6 4).starProjection L = dirStep 6 4 (e i.castSucc) U := by
    simp only [L, U, map_sum, map_smul, fun j : Fin 6 => even_double_up (e i.castSucc)
      (e j.castSucc) (hV j)]
  rw [he]
  have h := (sphereMul_eq_dirStep_add (l := 2) (e i.castSucc) hU).2
  norm_num [e.norm_eq_one] at h
  exact h

end HarmonicMap
