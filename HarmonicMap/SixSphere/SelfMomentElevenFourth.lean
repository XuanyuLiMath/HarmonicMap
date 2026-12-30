module

public import HarmonicMap.SixSphere.SelfMomentElevenFourthTrace
public import HarmonicMap.SixSphere.SelfMomentElevenOther
public import HarmonicMap.SixSphere.SelfMomentPairLow
public import HarmonicMap.SixSphere.SelfMomentPairSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth-degree linear coefficient

III.3E.6, `main.tex` lines 13487–13509. Split off the trace
of the angular-one center. The degree-four cost of the two
remaining terms uses (M.9) on their orthogonal sum.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The full fourth-degree coefficient F₄ of (M.11). -/
theorem self_moment_eleven_fourth (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b v : Fin 6 → ℝ) (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {o : ℝ} (ho : 0 ≤ o) (ho' : o ≤ 0.107)
    (U F : Fin 6 → 𝓛) (B : Fin 6 → ℝ)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (hUU : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (h₃ : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hf : ∀ i j, ⟪U j, F i⟫ = 0)
    {D m h : ℝ} (hd : 0 < D) (hm : 0 ≤ m)
    (hB : (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (hF : Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h)
    {N : Fin 7 → 𝓛} (hN : ∀ r, N r ∈ sphericalHarmonic 6 4) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    |selfMomentPair e 12 20 t d N C| ≤
      (0.268 + 8.21 * m * Real.sqrt (0.264 ^ 2 + h ^ 2)) * Real.sqrt (selfOddMass N) := by
  intro t d C
  let A : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => (o / Real.sqrt 6) • U i
  let P : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
    (B i / Real.sqrt 6) • U i + D⁻¹ • F i
  have he : C = A + P := by
    funext r
    induction r using Fin.lastCases with
    | last => simp only [Pi.add_apply, C, A, P, Fin.lastCases_last, add_zero]
    | cast i =>
      simp only [Pi.add_apply, C, A, P, Fin.lastCases_castSucc, add_div, add_smul, add_assoc]
  have hp (r) : P r ∈ sphericalHarmonic 6 3 := by
    induction r using Fin.lastCases with
    | last =>
      rw [show P (Fin.last 6) = 0 by simp only [P, Fin.lastCases_last]]
      exact Submodule.zero_mem _
    | cast i =>
      simp only [P, Fin.lastCases_castSucc]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hU i)) (Submodule.smul_mem _ _ (h₃ i))
  have ha : |selfMomentPair e 12 20 t d N A| ≤ 0.268 * Real.sqrt (selfOddMass N) :=
    self_moment_eleven_fourth_trace e b v hn ho ho' hU hu hUU hN
  have hq := (self_moment_pair_low e b v hn (Q := fun _ => 0)
    (fun _ => Submodule.zero_mem _) hp hN).2
  have hP : Real.sqrt (selfOddMass P) ≤ m * Real.sqrt (0.264 ^ 2 + h ^ 2) :=
    self_moment_eleven_other U F B hUU hf hd hm hB hF
  rw [he, self_moment_pair_add_right, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ha (hq.trans ?_))
  refine (mul_le_mul_of_nonneg_left hP
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8.21) (Real.sqrt_nonneg _))).trans_eq ?_
  ring

end HarmonicMap
