module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfDeltaProduct
import HarmonicMap.Sphere.Isometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# The centered rotation pairing

III.4G.4 of `main.tex`, (4G.1). Removing the trace preserves the
strong angular mean. Its two height parities account for the
part of the rotation pairing used in (XO).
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

private theorem ws_rotation_mean {p : 𝕋 → 𝔽} (hp : Continuous p) (c : ℝ) :
    (∫ η, p η - c • (η : 𝔽) ∂σ) = ∫ η, p η ∂σ := by
  have i : Integrable (fun η : 𝕋 => c • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_subtype_val.const_smul c)
  have h : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  rw [integral_sub (integrable_sphere_of_continuous 5 _ hp) i, integral_smul, h,
    smul_zero, sub_zero]

private theorem ws_rotation_variance {p : 𝕋 → 𝔽} (hp : Continuous p)
    {b : 𝔽} (hb : (∫ η, p η ∂σ) = b) :
    (∫ η, ‖p η - b‖ ^ 2 ∂σ) = (∫ η, ‖p η‖ ^ 2 ∂σ) - ‖b‖ ^ 2 := by
  have i : Integrable (fun η => (⟪b, p η⟫ : ℝ)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.inner hp)
  have j : Integrable (fun η => ‖p η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hp.norm.pow 2)
  simp only [norm_sub_sq_real, real_inner_comm b]
  rw [integral_add (show Integrable (fun η => ‖p η‖ ^ 2 - 2 * ⟪b, p η⟫) σ from
      j.sub (i.const_mul _)) (integrable_const _), integral_sub j (i.const_mul _),
    integral_const_mul, integral_inner (integrable_sphere_of_continuous 5 _ hp), hb,
    real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
  ring

private theorem ws_rotation_pair {p q : 𝕋 → 𝔽} (hp : Continuous p) (hq : Continuous q)
    {b c : 𝔽} (hb : (∫ η, p η ∂σ) = b) (hc : (∫ η, q η ∂σ) = c) :
    let p' := fun η => p η - b
    let q' := fun η => q η - c
    (∫ η, ⟪(1 / 2 : ℝ) • (p η + q η), (1 / 2 : ℝ) • (p η - q η)⟫ ∂σ) =
      ⟪(2 : ℝ)⁻¹ • (b + c), (2 : ℝ)⁻¹ • (b - c)⟫ +
      ∫ η, ⟪(1 / 2 : ℝ) • (p' η + q' η), (1 / 2 : ℝ) • (p' η - q' η)⟫ ∂σ := by
  intro p' q'
  have h := self_delta_product hp hq
  have h' := self_delta_product (hp.sub (continuous_const (y := b)))
    (hq.sub (continuous_const (y := c)))
  dsimp only at h
  dsimp only [Pi.sub_apply] at h'
  unfold p' q'
  rw [h, h', ws_rotation_variance hp hb, ws_rotation_variance hq hc,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_comm b c, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private theorem ws_rotation_continuous {R : ℝ → 𝕋 → 𝔽} (hR : ContinuousOn R.uncurry 𝕂) :
    ContinuousOn (fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R z η + R (-z) η),
      (1 / 2 : ℝ) • (R z η - R (-z) η)⟫ ∂σ) (Icc (-1) 1) := by
  have hn : MapsTo (fun q : ℝ × 𝕋 => (-q.1, q.2)) 𝕂 𝕂 :=
    fun _ h => ⟨⟨neg_le_neg h.1.2, neg_le.mp h.1.1⟩, h.2⟩
  have h' := hR.comp' (continuous_fst.neg.prodMk continuous_snd).continuousOn hn
  exact self_aw_mean (g := fun z η => (⟪(1 / 2 : ℝ) • (R z η + R (-z) η),
    (1 / 2 : ℝ) • (R z η - R (-z) η)⟫ : ℝ))
    (((hR.add h').const_smul (1 / 2 : ℝ)).inner ((hR.sub h').const_smul (1 / 2 : ℝ)))

/-- Separate the strong angular average from the rotation term in (4G.1). -/
theorem self_ws_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let Rₜ := fun z (η : 𝕋) => P (u (X z η)) - F z • (η : 𝔽)
    let Sₜ := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (Rₜ z η + Rₜ (-z) η),
      (1 / 2 : ℝ) • (Rₜ z η - Rₜ (-z) η)⟫ ∂σ
    let F₀ := fun z => ∫ η, P (u (X z η)) ∂σ
    let U := fun z => (2 : ℝ)⁻¹ • (F₀ z + F₀ (-z))
    let V := fun z => (2 : ℝ)⁻¹ • (F₀ z - F₀ (-z))
    let R' := fun z η => Rₜ z η - F₀ z
    let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R' z η + R' (-z) η),
      (1 / 2 : ℝ) • (R' z η - R' (-z) η)⟫ ∂σ
    Integrable (fun z => z * m * S' z) ν ∧
      (∫ z, z * m * Sₜ z ∂ν) = m * (∫ z, z * ⟪U z, V z⟫ ∂ν) + ∫ z, z * m * S' z ∂ν := by
  intro B a ν r X Ω F P Rₜ Sₜ F₀ U V R' S'
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let p := fun z η => P (u (X z η))
  have cp : ContinuousOn p.uncurry 𝕂 := (self_aw_coordinates hu e f).2
  have c₀ : ContinuousOn F₀ (Icc (-1) 1) := self_aw_mean cp
  have cF : ContinuousOn F (Icc (-1) 1) := by
    obtain ⟨B', hB, h, -⟩ := self_angular_frame e
    obtain ⟨L, hL, -⟩ := self_angular_frame f
    have cu := (self_adjacent_continuous hu B' a h ha).1
    rw [show ⇑B' = B from funext hB] at cu
    have cΩ : Continuous Ω := (show ⇑L = Ω from funext hL) ▸ L.continuous
    exact self_aw_mean (g := fun z η => (⟪u (X z η), Ω (η : 𝔽)⟫ : ℝ))
      (cu.inner (cΩ.comp (continuous_subtype_val.comp continuous_snd)).continuousOn)
  have hfst : MapsTo (Prod.fst : ℝ × 𝕋 → ℝ) 𝕂 (Icc (-1) 1) := fun _ h => h.1
  have cr : ContinuousOn Rₜ.uncurry 𝕂 := cp.sub
    ((cF.comp continuous_fst.continuousOn hfst).smul
      (continuous_subtype_val.comp continuous_snd).continuousOn)
  have cr' : ContinuousOn R'.uncurry 𝕂 :=
    cr.sub (c₀.comp continuous_fst.continuousOn hfst)
  have iS : Integrable (fun z => z * m * S' z) ν := self_pair_integrable a ha
    ((continuousOn_id.mul continuousOn_const).mul (ws_rotation_continuous cr'))
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ h => ⟨neg_le_neg h.2, neg_le.mp h.1⟩
  have cn := c₀.comp' continuous_neg.continuousOn hn
  have cU : ContinuousOn U (Icc (-1) 1) := (c₀.add cn).const_smul (2 : ℝ)⁻¹
  have cV : ContinuousOn V (Icc (-1) 1) := (c₀.sub cn).const_smul (2 : ℝ)⁻¹
  have iM : Integrable (fun z => m * (z * ⟪U z, V z⟫)) ν := self_pair_integrable a ha
    (continuousOn_const.mul (continuousOn_id.mul (cU.inner (𝕜 := ℝ) cV)))
  refine ⟨iS, ?_⟩
  rw [← integral_const_mul, ← integral_add iM iS]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hz' := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
  have ht : Sₜ z = ⟪U z, V z⟫ + S' z := ws_rotation_pair
    (self_aw_slice cr hz') (self_aw_slice cr (hn hz'))
    (ws_rotation_mean (self_aw_slice cp hz') (F z))
    (ws_rotation_mean (self_aw_slice cp (hn hz')) (F (-z)))
  rw [ht]
  ring

end HarmonicMap
