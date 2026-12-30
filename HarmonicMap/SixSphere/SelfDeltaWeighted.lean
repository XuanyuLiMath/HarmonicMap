module

public import HarmonicMap.SixSphere.SelfDeltaVariance
public import HarmonicMap.SixSphere.SelfDeltaRotation
public import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# The signed term of (4B.4) in the angular comparison

III.4C.2 of `main.tex`. Integrate the decomposition on the
smooth link. The coefficient of each positive weak angular
degree changes from B to C.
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

/-- The weighted residual gives the strong term and the rotation shift in (4C.2). -/
theorem self_delta_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let U := fun (t : ℝ) (η : 𝔽) => u (B (Real.sqrt (1 - t ^ 2) • η) + t • a)
    let p := fun t η => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t η, f i.castSucc⟫ : ℝ))
    let y := fun t η => (⟪U t η, b⟫ : ℝ)
    let F := fun t => ∫ η : 𝕋, ⟪U t η, Ω η⟫ ∂σ
    let Y := fun t => ∫ η : 𝕋, y t η ∂σ
    let V := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - Y t ^ 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := ⟪b₀, b⟫
    let m := ⟪sphereAverage u, b⟫
    let v := m + 0.2 * β
    let W := fun z => (V z - V (-z)) / 4
    let H := fun z => (F (-z) - F z) / 2
    let Hₑ := fun z => 1 - (F z + F (-z)) / 2
    let Δ := fun z => H z - (Y z + Y (-z)) / 2 * ((Y z - Y (-z)) / 2) - Hₑ z * H z
    let R := fun (t : ℝ) (η : 𝕋) => p t η - F t • (η : 𝔽)
    let S := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R z η + R (-z) η),
      (1 / 2 : ℝ) • (R z η - R (-z) η)⟫ ∂σ
    let Bw := fun z : ℝ => selfWRFourB β (10 * v) (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β (10 * v) (z ^ 2)
    (∫ z, z * (β + 95 * m) * Δ z ∂ν) + (∫ z, z * Bw z * W z ∂ν) =
      (∫ z, z * (β + 95 * m) * S z ∂ν) + (∫ z, z * C z * W z ∂ν) ∧
    (∫ z, z * C z * W z ∂ν) = 1 / 2 * (∫ z, z * C z * V z ∂ν) := by
  intro B Ω a b U p y F Y V ν b₀ β m v W H Hₑ Δ R S Bw C
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hv, hs⟩ := self_delta_variance hu e f
  have hf : ContinuousOn F (Icc (-1) 1) := (self_gp_trace_weighted hu hA).1
  have hy : ContinuousOn Y (Icc (-1) 1) := (self_wr_regular hu e f).1
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hf' := hf.comp' continuous_neg.continuousOn hn
  have hy' := hy.comp' continuous_neg.continuousOn hn
  have hh : ContinuousOn H (Icc (-1) 1) := (hf'.sub hf).div_const 2
  have he : ContinuousOn Hₑ (Icc (-1) 1) := continuousOn_const.sub ((hf.add hf').div_const 2)
  have hd : ContinuousOn Δ (Icc (-1) 1) :=
    (hh.sub (((hy.add hy').div_const 2).mul ((hy.sub hy').div_const 2))).sub (he.mul hh)
  have h := self_delta_rotation (V := V) a ha hv hd β v
  have hi : (∫ z, z * (β + 95 * m) * S z ∂ν) =
      ∫ z, z * (β + 95 * m) * (Δ z - W z) ∂ν := by
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h' : Δ z - S z = W z := hs z (sub_pos.mp hz).le
    rw [← h', sub_sub_cancel]
  dsimp only at h
  rw [show v - 0.2 * β = m from add_sub_cancel_right _ _] at h
  rw [hi]
  exact h

end HarmonicMap
