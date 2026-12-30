module

public import HarmonicMap.SixSphere.SelfAngularL2Joint
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean

/-!
# Angular regularity of the matched displacement

III.5A.1, (5A.2) of `main.tex`. Reflection in height preserves the
closed cylinder, so both parity choices give continuous angular
slices and continuous families in angular L².
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem ak_link_family_joint (p : ℝ → 𝔽 → 𝔽) (c : ℝ)
    (hp : ContinuousOn (fun x : ℝ × 𝕋 => p x.1 x.2) 𝕂) :
    let q := fun z (w : 𝔽) => p z w - w
    let b := fun z w => (1 / 2 : ℝ) • (q z w + c • q (-z) w)
    (∀ z ∈ Icc (-1 : ℝ) 1, Continuous (fun η : 𝕋 => b z η)) ∧
      IsAngularL2Family (fun z η => b z η) := by
  intro q b
  have cw : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cq : ContinuousOn (fun x : ℝ × 𝕋 => q x.1 x.2) 𝕂 := hp.sub cw
  have hr : MapsTo (fun x : ℝ × 𝕋 => (-x.1, x.2)) 𝕂 𝕂 :=
    fun _ hx => ⟨⟨neg_le_neg hx.1.2, neg_le.mp hx.1.1⟩, hx.2⟩
  have cq' : ContinuousOn (fun x : ℝ × 𝕋 => q (-x.1) x.2) 𝕂 :=
    cq.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn hr
  let g := fun z (η : 𝕋) => b z η
  have cg : ContinuousOn g.uncurry 𝕂 :=
    (continuousOn_const (c := (1 / 2 : ℝ))).smul (cq.add ((continuousOn_const (c := c)).smul cq'))
  exact ⟨fun _ hz => self_aw_slice cg hz, self_angular_l2_joint cg⟩

/-- Combine the displacement at opposite heights before projecting to degree three. -/
theorem self_ak_link_family {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (w : 𝔽) => B (Real.sqrt (1 - z ^ 2) • w) + z • a
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪u (F z w), f i.castSucc⟫ : ℝ))
    let q := fun z (w : 𝔽) => p z w - w
    let b := fun z w => (1 / 2 : ℝ) • (q z w + c • q (-z) w)
    (∀ z ∈ Icc (-1 : ℝ) 1, Continuous (fun η : 𝕋 => b z η)) ∧
      IsAngularL2Family (fun z η => b z η) := by
  intro B a F p
  exact ak_link_family_joint p c (self_aw_coordinates hu e f).2

end HarmonicMap
