module

public import HarmonicMap.Defs.SelfWRWeight
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Tactic.FunProp

/-!
# Continuity of the first angular profiles under reflection

III.5A.1 of `main.tex`. Both signs of the radial reflection give continuous
matrix components and continuous weighted derivative energy at the poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Regularity of the first angular coefficients for an arbitrary reflection weight. -/
theorem self_ak_link_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z + c • M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z - c • D (-z))
    let S := fun z => selfAKSym (O z)
    let N := fun z => selfAKSkew (O z)
    let h := fun z => selfAKTrace (O z)
    ContinuousOn S (Icc (-1) 1) ∧ ContinuousOn N (Icc (-1) 1) ∧
      ContinuousOn h (Icc (-1) 1) ∧ ContinuousOn E (Icc (-1) 1) ∧
      ContinuousOn (fun z => (selfWRBc + 1.14 * (1 - z ^ 2)) * (‖E z‖ ^ 2 / 6)) (Icc (-1) 1) := by
  intro B a F M D O E S N h
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb (e.norm_eq_one _) (fun i => f i.castSucc)
  rw [show ⇑B' = B from funext hB] at hm
  obtain ⟨cM, cD, -⟩ := hm
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cO : ContinuousOn O (Icc (-1) 1) :=
    (cM.add ((cM.comp continuousOn_id.neg hn).const_smul c)).const_smul (1 / 2 : ℝ)
  have cE : ContinuousOn E (Icc (-1) 1) :=
    (cD.sub ((cD.comp continuousOn_id.neg hn).const_smul c)).const_smul (1 / 2 : ℝ)
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  refine ⟨?_, ?_, ?_, cE, by fun_prop⟩
  · unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn cO
  · unfold N
    rw [← hJ]
    exact J.continuous.comp_continuousOn cO
  · unfold h
    rw [← hC]
    exact C.continuous.comp_continuousOn cO

end HarmonicMap
