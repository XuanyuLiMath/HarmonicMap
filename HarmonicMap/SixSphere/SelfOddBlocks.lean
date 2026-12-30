module

public import HarmonicMap.SixSphere.SelfOddAdd
public import HarmonicMap.SixSphere.SelfOddSplitParity
public import HarmonicMap.SixSphere.SelfOddSplitTarget
public import HarmonicMap.SixSphere.SelfFlipDegree

/-!
# Three blocks of the odd comparison

III.3B, `main.tex` lines 12142–12161. Split off the weak target,
then split the strong target by reflection in the seventh source
coordinate. The two strong pieces retain their exact parity.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_blocks_target (V : Fin 7 → 𝓛) (r : Fin 7) :
    V r = selfStrongTarget V r + selfWeakTarget V r := by
  unfold selfStrongTarget selfWeakTarget
  split <;> simp

private theorem odd_blocks_parity (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : Fin 7 → 𝓛) (r : Fin 7) :
    V r = selfRadialEven T V r + selfRadialOdd T V r := by
  unfold selfRadialEven selfRadialOdd
  rw [← smul_add, show (V r + T (V r)) + (V r - T (V r)) = V r + V r by abel,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The block costs add up with their original signs. -/
theorem self_odd_blocks (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (δ : Fin 6 → ℝ) (P : Fin 7 → 𝓛) (V : ℕ → Fin 7 → 𝓛)
    (hs : Summable (fun i => selfOddMass (V i)))
    (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i))) :
    let W := fun i => selfWeakTarget (V i)
    let E := fun i => selfRadialEven T (selfStrongTarget (V i))
    let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
    let H := fun U : ℕ → Fin 7 → 𝓛 => Summable (fun i => selfOddMass (U i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (U i))
    selfOddCost e δ P V = selfOddCost e δ P E + selfOddCost e δ P O + selfOddCost e δ P W ∧
      H E ∧ H O ∧ H W := by
  intro W E O H
  let S := fun i => selfStrongTarget (V i)
  let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
  obtain ⟨ht, ss, es, sw, ew⟩ := self_odd_add e δ P V S W
    (fun i => odd_blocks_target (V i)) hs he
    (fun i => self_odd_split_target e (selfREWeight δ) δ (h i) (V i) (V (i + 1)))
  obtain ⟨hp, se, ee, so, eo⟩ := self_odd_add e δ P S E O
    (fun i => odd_blocks_parity T (S i)) ss es
    (fun i => self_odd_split_parity e hm (selfREWeight δ) δ (h i) (S i) (S (i + 1)))
  exact ⟨ht.trans (congrArg (· + selfOddCost e δ P W) hp), ⟨se, ee⟩, ⟨so, eo⟩, sw, ew⟩

/-- Each of the three pieces stays in the given degree. -/
theorem self_odd_mem (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {j : ℕ} {V : Fin 7 → 𝓛} (hV : ∀ i, V i ∈ sphericalHarmonic 6 j) :
    let W := selfWeakTarget V
    let E := selfRadialEven T (selfStrongTarget V)
    let O := selfRadialOdd T (selfStrongTarget V)
    (∀ i, W i ∈ sphericalHarmonic 6 j) ∧
    (∀ i, E i ∈ sphericalHarmonic 6 j) ∧ (∀ i, O i ∈ sphericalHarmonic 6 j) ∧
    (∀ i, T (E i) = E i) ∧ (∀ i, T (O i) = -O i) ∧
    E (Fin.last 6) = 0 ∧ O (Fin.last 6) = 0 := by
  intro W E O
  have hs (i) : selfStrongTarget V i ∈ sphericalHarmonic 6 j := by
    unfold selfStrongTarget
    split
    · exact Submodule.zero_mem _
    · exact hV i
  have ht (i) := (self_flip_degree e hT h₀ hm j).1 _ (hs i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · unfold W selfWeakTarget
    split
    · exact hV i
    · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hs i) (ht i))
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hs i) (ht i))
  · unfold E selfRadialEven
    rw [map_smul, map_add, hT, add_comm]
  · unfold O selfRadialOdd
    rw [map_smul, map_sub, hT, ← neg_sub, smul_neg]
  · simp only [E, selfRadialEven, selfStrongTarget, ite_true, map_zero, add_zero, smul_zero]
  · simp only [O, selfRadialOdd, selfStrongTarget, ite_true, map_zero, sub_zero, smul_zero]

end HarmonicMap
