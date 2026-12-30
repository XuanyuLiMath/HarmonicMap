module

public import HarmonicMap.SixSphere.SelfAWThreeRadial
public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak term of the adjacent correction on the matched link

III.4C.2 of `main.tex`, (4C.3). Split the full displacement mass
in (2B.2) before integrating. There is no radius factor on the
pairing with J.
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

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The weak adjacent series after the strong mass has been separated from (2B.2). -/
theorem self_aw_three_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {J : ℝ → 𝔽}
    (hJ : ContinuousOn J (Icc (-1) 1)) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let p := fun z η => P (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Q := fun z (η : 𝕋) => p z η - (η : 𝔽)
    let N := fun z η => ‖Q z η‖ ^ 2 + y z η ^ 2
    let W := fun z (η : 𝕋) => (⟪(η : 𝔽), J z⟫ : ℝ)
    let H := fun z => ∫ η, 1 / 2 * W z η * N z η ∂σ
    let S := fun z => ∫ η, 1 / 2 * W z η * ‖Q z η‖ ^ 2 ∂σ
    let V := fun n z => harmonicProj 5 n (y z)
    let A := fun n z => ⟪sphereMul 5 (J z) (V n z), V (n + 1) z⟫
    Integrable H ν ∧ Integrable S ν ∧ (∀ n, Integrable (A n) ν) ∧
      HasSum (fun n => ∫ z, A n z ∂ν) ((∫ z, H z ∂ν) - ∫ z, S z ∂ν) := by
  intro B a P X y p ν Q N W H S V A
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hy, hp⟩ := self_aw_coordinates hu e f
  have hv (n : ℕ) : ContinuousOn (V n) (Icc (-1) 1) :=
    (self_aw_projection hu e (f (Fin.last 6)) n).1
  obtain ⟨hi, it, hs⟩ := self_aw_three_radial a ha hy hv hJ
  have ce : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cj : ContinuousOn (fun q : ℝ × 𝕋 => J q.1) 𝕂 :=
    hJ.comp continuous_fst.continuousOn fun _ h => h.1
  have cw : ContinuousOn W.uncurry 𝕂 := ce.inner cj
  have cq : ContinuousOn Q.uncurry 𝕂 := hp.sub ce
  have cw' := (continuousOn_const (c := (1 / 2 : ℝ))).mul cw
  let L := fun z η => 1 / 2 * W z η * ‖Q z η‖ ^ 2
  have cl : ContinuousOn L.uncurry 𝕂 := cw'.mul (cq.norm.pow 2)
  have iS : Integrable S ν := self_pair_integrable a ha (self_aw_mean cl)
  let T := fun z => 1 / 2 * ∫ η, W z η * y z η ^ 2 ∂σ
  change Integrable T ν at it
  have h : (fun z => S z + T z) =ᵐ[ν] H := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have i₁ := integrable_sphere_of_continuous 5 _ (self_aw_slice cl hz')
    have i₂ : Integrable (fun η => W z η * y z η ^ 2) σ :=
      integrable_sphere_of_continuous 5 _
        ((self_aw_slice cw hz').mul ((self_aw_slice hy hz').pow 2))
    change (∫ η, L z η ∂σ) + 1 / 2 * (∫ η, W z η * y z η ^ 2 ∂σ) = H z
    rw [← integral_const_mul, ← integral_add i₁ (i₂.const_mul _)]
    apply integral_congr_ae
    refine ae_of_all _ fun η => ?_
    dsimp only [L, N]
    ring
  refine ⟨(iS.add it).congr h, iS, hi, ?_⟩
  rw [← integral_congr_ae h, integral_add iS it, add_sub_cancel_left]
  exact hs

end HarmonicMap
