module

public import HarmonicMap.SixSphere.SelfWHStrongTail
public import HarmonicMap.Defs.CurrentOperator

/-!
# Continuity of the first angular interactions

III.4F.2–3 of `main.tex`, lines 15657–15905. The two contractions
from strong degrees zero and two and the first weak harmonic
extend continuously to both poles.
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Continuity of the three projected profiles in the low mixed term of (4C.4). -/
theorem self_wh_low_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (I (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => ⟪U z η, f (Fin.last 6)⟫)
    let Z := fun n j z => ∑ k, degreeStep 5 (n + 1) k (D j k z)
    ContinuousOn (Z 0 0) (Icc (-1) 1) ∧ ContinuousOn (Z 0 2) (Icc (-1) 1) ∧
      ContinuousOn (V 1) (Icc (-1) 1) := by
  intro I a r U p g D V Z
  have hd : ∀ n i, ContinuousOn (D n i) (Icc (-1) 1) := (self_wh_strong_tail hu e f).1
  have hz (j : ℕ) : ContinuousOn (Z 0 j) (Icc (-1) 1) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (degreeStep 5 1 k).continuous.comp_continuousOn (hd j k)
  exact ⟨hz 0, hz 2, (self_aw_projection hu e (f (Fin.last 6)) 1).1⟩

end HarmonicMap
