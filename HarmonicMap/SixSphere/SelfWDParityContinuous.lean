module

public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfWHReflect
import Mathlib.Tactic.Module

/-!
# Continuity of the two angular parity projections

III.4E.2–4 of `main.tex`. In each degree the antipodal reflection
of the opposite height contributes the sign of that degree. Taking
the half sum and half difference preserves continuity at both poles.
-/

open Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wd_parity_inverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (n : ℕ) {V W E O : H} (hv : V = E + O) (hw : W = (-1 : ℝ) ^ n • (E - O)) :
    E = (1 / 2 : ℝ) • (V + (-1 : ℝ) ^ n • W) ∧
    O = (1 / 2 : ℝ) • (V - (-1 : ℝ) ^ n • W) := by
  have h : (-1 : ℝ) ^ n • W = E - O := by
    rw [hw, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rw [hv, h]
  constructor <;> module

/-- Both parity components are continuous functions of signed height. -/
theorem self_wd_parity_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (n : ℕ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun z => harmonicProj 5 n (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 n (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)
    ContinuousOn E (Icc (-1) 1) ∧ ContinuousOn O (Icc (-1) 1) ∧
      ∀ z ∈ Icc (-1) 1, E z = (1 / 2 : ℝ) • (V z + (-1 : ℝ) ^ n • V (-z)) ∧
        O z = (1 / 2 : ℝ) • (V z - (-1 : ℝ) ^ n • V (-z)) := by
  intro I a a' ρ y E O V
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hy (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z
      ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))).inner ℝ contDiffOn_const
  have h (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      E z = (1 / 2 : ℝ) • (V z + (-1 : ℝ) ^ n • V (-z)) ∧
      O z = (1 / 2 : ℝ) • (V z - (-1 : ℝ) ^ n • V (-z)) := by
    obtain ⟨hv, hw, -⟩ := self_wh_reflect (hy z hz) (hy (-z) (hn hz)) n
    exact wd_parity_inverse n hv hw
  have cV : ContinuousOn V (Icc (-1) 1) := (self_aw_projection hu e a' n).1
  have cW : ContinuousOn (fun z => (-1 : ℝ) ^ n • V (-z)) (Icc (-1) 1) :=
    (cV.comp continuousOn_id.neg hn).const_smul ((-1 : ℝ) ^ n)
  exact ⟨((cV.add cW).const_smul (1 / 2 : ℝ)).congr (fun z hz => (h z hz).1),
    ((cV.sub cW).const_smul (1 / 2 : ℝ)).congr (fun z hz => (h z hz).2), h⟩

end HarmonicMap
