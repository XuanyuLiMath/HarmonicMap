module

public import HarmonicMap.SixSphere.SelfWSSquare
public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfDeltaVariance
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.FunProp

/-!
# The weak spherical square on angular slices

III.4G.4 of `main.tex`. Apply the signed height formula to (AE),
retaining both the angular average and its variance.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The weak rotation and diagonal recombine on the original sphere. -/
theorem self_ws_square_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let p := fun t => (F t + F (-t)) / 2
    let O := fun t => (F t - F (-t)) / 2
    let V := fun t => (∫ η, y t η ^ 2 ∂σ) - F t ^ 2
    let U := fun t => (V t - V (-t)) / 4
    let C := fun z : ℝ => selfWRFourB β Y (z ^ 2)
    let D := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    (∫ ξ : 𝕊, (α * Z ξ * C (Z ξ) - D (Z ξ)) * w ξ ^ 2 ∂μ) =
      2 * α * (∫ z, z * C z * (p z * O z) ∂ν) + 2 * α * (∫ z, z * C z * U z ∂ν) -
        (∫ z, D z * F z ^ 2 ∂ν) - ∫ z, D z * V z ∂ν := by
  intro B a ν r X y F p O V U C D Z w
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hF : ContinuousOn F (Icc (-1) 1) := (self_wr_regular hu e f).1
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  rw [hB'] at hz
  have hX (t : ℝ) (η : 𝕋) : ⟪X t η, a⟫ = t := hz _ _
  have cv : ContinuousOn V (Icc (-1) 1) := (self_delta_variance hu e f).1
  let G := fun ξ => (α * Z ξ * C (Z ξ) - D (Z ξ)) * w ξ ^ 2
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous fun ξ : 𝕊 => Z ξ := continuous_subtype_val.inner continuous_const
  have cw : Continuous fun ξ : 𝕊 => w ξ := cu.inner continuous_const
  have cc : Continuous C := by unfold C selfWRFourB; fun_prop
  have cd : Continuous D := by unfold D selfWRSixD; fun_prop
  have cg : Continuous fun ξ : 𝕊 => G ξ :=
    (((continuous_const.mul cz).mul (cc.comp cz)).sub (cd.comp cz)).mul (cw.pow 2)
  have eg := (self_angular_fubini B' a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
  rw [hB'] at eg
  refine eg.trans (Eq.trans ?_ (self_ws_square a ha hF cv β Y α))
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (∫ η, G (X t η) ∂σ) = (α * t * C t - D t) * (V t + F t ^ 2)
  unfold V
  rw [sub_add_cancel, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only [G, Z, w, y]
  rw [hX]

end HarmonicMap
