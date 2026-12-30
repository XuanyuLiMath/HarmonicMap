module

public import HarmonicMap.SixSphere.SelfAWProjection
public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.SixSphere.SelfPairLink

/-!
# The continuous angular profiles in (AW2)

III.4C.3 of `main.tex`. The weak projection and the two
contracted strong projections of the matched link extend to
the poles. The strong vector here is the displacement from ω.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Both degree-one raising and degree-three lowering have continuous normalized profiles. -/
theorem self_aw_two_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let w := fun t η => (⟪u (X t η), f (Fin.last 6)⟫ : ℝ)
    let y := fun t => ∫ η, w t η ∂σ
    let V := fun t => harmonicProj 5 2 (w t)
    let b := fun t (i : Fin 6) (η : 𝕋) => (⟪u (X t η), f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let q := fun (n : ℕ) t => ∑ i, degreeStep 5 2 i (harmonicProj 5 n (b t i))
    let L := fun t => (2 : ℝ) • q 1 t
    let D := fun t => (Real.sqrt 3 / 2)⁻¹ • q 3 t
    ContinuousOn V (Icc (-1) 1) ∧ ContinuousOn L (Icc (-1) 1) ∧
      ContinuousOn D (Icc (-1) 1) ∧ ContinuousOn y (Icc (-1) 1) := by
  intro B a X w y V b q L D
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  have hc (n : ℕ) : ContinuousOn (q n) (Icc (-1) 1) := by
    have hg := (self_pair_link hu B' a h (e.norm_eq_one _)
      (fun i => f i.castSucc) n).1
    rw [show ⇑B' = B from funext hB] at hg
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (degreeStep 5 2 i).continuous.comp_continuousOn (continuousOn_pi.mp hg i)
  exact ⟨(self_aw_projection hu e (f (Fin.last 6)) 2).1,
    (continuousOn_const (c := (2 : ℝ))).smul (hc 1),
    (continuousOn_const (c := (Real.sqrt 3 / 2)⁻¹)).smul (hc 3),
    (self_wr_regular hu e f).1⟩

end HarmonicMap
