module

public import HarmonicMap.SixSphere.SelfWSRadial
public import HarmonicMap.SixSphere.SelfAWFourProfiles
public import HarmonicMap.SixSphere.SelfAWMean
public import HarmonicMap.SixSphere.SelfStrongBasis

/-!
# Identifying both angular means

III.4G.4 of `main.tex`. Relate the trace in the strong comparison to the
coordinate pairing of (4C.4) and reassemble the two signs of height.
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

/-- The mixed radial identity with the shift in the strong trace left explicit. -/
theorem self_ws_radial_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α q : ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let Ω := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • f i.castSucc
    let F := fun z => ∫ η : 𝕋, ⟪U z η, Ω η⟫ ∂σ
    let G := fun z => ∫ η : 𝕋, ⟪(η : 𝔽), p z η⟫ ∂σ
    let y := fun z => ∫ η : 𝕋, ⟪U z η, b⟫ ∂σ
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun z : ℝ => selfWRSixA β Y (z ^ 2)
    let V := fun z : ℝ => selfWRU (z ^ 2)
    let f := fun z => (y z + y (-z)) / 2
    let O := fun z => (y z - y (-z)) / 2
    let H := fun z => (F (-z) - F z) / 2
    let Hₑ := fun z => q + (1 - (F z + F (-z)) / 2 - q)
    let D := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let C := fun z : ℝ => selfWRFourB β Y (z ^ 2)
    (-2) * α * (∫ z, r z * z * V z * y z ∂ν) + 2 * α * (∫ z, r z * z * V z * Hₑ z * O z ∂ν) +
      (∫ z, -D z * O z ^ 2 + 2 * α * z * C z * f z * O z +
        2 * r z * H z * (α * z * V z * f z - A z * O z) ∂ν) +
      2 * (∫ z, r z * A z * (1 - Hₑ z) * f z ∂ν) - (∫ z, D z * f z ^ 2 ∂ν) =
    (∫ z, 2 * r z * ((A z - α * z * V z) * (G z * y z)) ∂ν) - (∫ z, D z * y z ^ 2 ∂ν) +
      2 * α * (∫ z, z * C z * (f z * O z) ∂ν) := by
  intro B a b r U p Ω F G y ν A V f₀ O H Hₑ D C
  have hFG : F = G := by
    obtain ⟨J, hJ, -, hj⟩ := self_strong_basis f
    funext z
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have h := ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap (η : 𝔽) (U z η)
    rw [hj] at h
    change ⟪U z η, Ω η⟫ = ⟪(η : 𝔽), p z η⟫
    rw [real_inner_comm (Ω η)]
    exact (congrArg (fun v => (⟪v, U z η⟫ : ℝ)) (hJ η)).symm.trans h.symm
  obtain ⟨hg, hy, -, -⟩ := self_aw_four_profiles hu e f
  have cg : ContinuousOn G (Icc (-1) 1) := self_aw_mean hg
  have cy : ContinuousOn y (Icc (-1) 1) := self_aw_mean hy
  have hhe : Hₑ = fun z => 1 - (F z + F (-z)) / 2 := by
    funext z
    unfold Hₑ
    rw [add_comm, sub_add_cancel]
  rw [hhe]
  unfold H
  rw [hFG]
  exact self_ws_radial a (e.norm_eq_one _) cg cy β Y α

end HarmonicMap
