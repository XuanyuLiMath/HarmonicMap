module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfAWFiveProfiles
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfStrongFrame
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The two angular interactions from the weak column

III.4C.2 of `main.tex`, (4C.5). The second interaction carries
the radius factor from the source coordinate. The first uses the
strong projection of the target, with no such factor.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Disintegrate the two terms of (XY) before the error estimated by (XY1). -/
theorem self_aw_five_lift {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) (hT : T (e (Fin.last 6)) = 0)
    (j : 𝔽) {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let p := fun z η => P (u (X z η))
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let A := fun ξ => c (Z ξ) * w ξ * τ ξ + 2 * ⟪ξ, B j⟫ * w ξ * d (Z ξ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Y := fun z => ∫ η, y z η ∂σ
    let F := fun z => ∫ η, p z η ∂σ
    let g := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
    let J := fun z => c z * Y z * ⟪F z, j⟫
    let K := fun z => c z * (∫ η, (y z η - Y z) * ⟪p z η, j⟫ ∂σ)
    let L := fun z => 2 * r z * d z * ⟪harmonicProj 5 1 g, harmonicProj 5 1 (y z)⟫
    Integrable (fun ξ : 𝕊 => A ξ) μ ∧ Integrable J ν ∧ Integrable K ν ∧ Integrable L ν ∧
      (∫ ξ : 𝕊, A ξ ∂μ) = (∫ z, J z ∂ν) + (∫ z, K z ∂ν) + ∫ z, L z ∂ν := by
  intro B a P X y p Z w τ A ν r Y F g J K L
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous fun ξ : 𝕊 => Z ξ := continuous_subtype_val.inner continuous_const
  have cw : Continuous fun ξ : 𝕊 => w ξ := cu.inner continuous_const
  have ct : Continuous fun ξ : 𝕊 => τ ξ := cu.inner continuous_const
  have cg : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), B j⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have c₂ : Continuous fun _ : 𝕊 => (2 : ℝ) := continuous_const
  have ca : Continuous fun ξ : 𝕊 => A ξ :=
    (((hc.comp cz).mul cw).mul ct).add (((c₂.mul cg).mul cw).mul (hd.comp cz))
  have ia := integrable_sphere_of_continuous 6 _ ca
  obtain ⟨cy, cp⟩ := self_aw_coordinates hu e f
  have cd : ContinuousOn (fun t => 2 * r t * d t) (Icc (-1) 1) := by unfold r; fun_prop
  obtain ⟨iJ, iK, iL, he⟩ := self_aw_five_profiles a ha cy cp j hc.continuousOn cd
  refine ⟨ia, iJ, iK, iL, ?_⟩
  obtain ⟨B', Q, hB, hb, -, hQ, -, hz, -⟩ := self_angular_coordinates e
  have hf := (self_angular_fubini B' a hb ha Q hQ A ia).2
  rw [show ⇑B' = B from funext hB] at hf hz
  obtain ⟨-, -, -, hτ, hg⟩ := self_strong_frame e f T ht hT j
  refine hf.trans (Eq.trans ?_ he)
  apply integral_congr_ae
  refine ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun η => ?_)
  have h₁ : Z (X z η) = z := hz _ _
  have h₂ : ⟪X z η, B j⟫ = r z * g η := (hg η _ z).1
  have h₃ : τ (X z η) = ⟪p z η, j⟫ := hτ _
  change c (Z (X z η)) * y z η * τ (X z η) +
    2 * ⟪X z η, B j⟫ * y z η * d (Z (X z η)) =
    c z * y z η * ⟪p z η, j⟫ + 2 * r z * d z * g η * y z η
  rw [h₁, h₂, h₃]
  ring

end HarmonicMap
