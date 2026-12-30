module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfAWProjection
import Mathlib.Tactic.FunProp

/-!
# Continuity of the higher angular interactions

III.4E.2, (AW3) of `main.tex`, lines 15225–15256. At each angular
degree the contraction is a finite sum of continuous linear images
of the strong projections. Pairing with the weak projection therefore
extends continuously to both poles.
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The normalized raising profile and the mixed term in (AW3) are continuous. -/
theorem self_wh_high_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => ⟪U z η, f (Fin.last 6)⟫)
    let Z := fun n j z => ∑ k, degreeStep 5 (n + 1) k (D j k z)
    let A := fun n z => (selfModeU n)⁻¹ • Z n n z
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Z n n z, V (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Z n (n + 2) z, V (n + 1) z⟫
    (∀ n i, ContinuousOn (D n i) (Icc (-1) 1)) →
      ∀ n, ContinuousOn (A n) (Icc (-1) 1) ∧ ContinuousOn (T n) (Icc (-1) 1) := by
  intro B a r U p g D V Z A C T hD n
  have hz (j : ℕ) : ContinuousOn (Z n j) (Icc (-1) 1) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (degreeStep 5 (n + 1) k).continuous.comp_continuousOn (hD j k)
  have hv : ContinuousOn (V (n + 1)) (Icc (-1) 1) :=
    (self_aw_projection hu e (f (Fin.last 6)) (n + 1)).1
  have hc (i : ℝ) : ContinuousOn (C i) (Icc (-1) 1) := by
    unfold C selfAWC selfAWU selfWRSixA selfWRU
    fun_prop
  exact ⟨(continuousOn_const (c := (selfModeU n)⁻¹)).smul (hz n),
    ((hc (-(n : ℝ))).mul ((hz n).inner (𝕜 := ℝ) hv)).add
      ((hc ((n : ℝ) + 6)).mul ((hz (n + 2)).inner (𝕜 := ℝ) hv))⟩

end HarmonicMap
