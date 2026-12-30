module

public import HarmonicMap.SixSphere.SelfXOProjected
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfXOHeight
import HarmonicMap.SixSphere.SelfXOEven
import HarmonicMap.SixSphere.SelfXOMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial even remainder of the strong angular mean

III.4D.1 and III.4D.3 of `main.tex`. The explicit polynomial
has precisely the first two even coefficients of the strong mean.
The remainder costs at most the full mass from even degree four on.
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

/-- The projection estimate for the actual vector average in (XO). -/
theorem self_xo_remainder {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let p := fun z η => P (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η, p z η ∂σ
    let Fₑ := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let m := P (sphereAverage u)
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m + (0.2 : ℝ) • b
    let Pq := fun z : ℝ => (2.625 * z ^ 2 - 0.575) • b + v
    let g := fun z => Fₑ z - Pq z
    (∫ z, ‖g z‖ ^ 2 ∂ν) ≤ ∑' i : ℕ, degreeMass u (2 * i + 4) := by
  intro B a P X p ν F Fₑ m b v Pq g
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cp := (self_aw_coordinates hu e f).2
  have cf : ContinuousOn F (Icc (-1) 1) := self_aw_mean cp
  have cr : ContinuousOn (fun z => F (-z)) (Icc (-1) 1) :=
    cf.comp continuousOn_id.neg fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have ce : ContinuousOn Fₑ (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ)⁻¹)).smul (cf.add cr)
  have cg : ContinuousOn g (Icc (-1) 1) := ce.sub (by unfold Pq; fun_prop)
  let L := fun (k : Fin 6) z => ∫ η, ⟪u (X z η), f k.castSucc⟫ ∂σ
  have hL (k : Fin 6) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : F z k = L k z := by
    have i : Integrable (p z) σ :=
      integrable_sphere_of_continuous 5 _ (self_aw_slice cp hz)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm i).symm
  refine self_xo_projected hu f a ha g cg (fun k => selfZonalCoeff ν (L k)) ?_
    (fun k => (self_xo_height hu e (f k.castSucc)).2.2)
  intro k
  let l := fun z => (L k z + L k (-z)) / 2
  have cl : ContinuousOn (L k) (Icc (-1) 1) := (self_xo_height hu e (f k.castSucc)).1
  have h := self_xo_moments hu e (f k.castSucc)
  have hm : (∫ z, l z ∂ν) = m k := h.1
  have hb : 14 * (∫ z, (z ^ 2 - 1 / 7) * l z ∂ν) = b k := h.2.1
  have he : (∫ z, (g z k) ^ 2 ∂ν) =
      ∫ z, (l z - ((∫ t, l t ∂ν) + 21 / 8 * (z ^ 2 - 1 / 7) *
        (14 * ∫ t, (t ^ 2 - 1 / 7) * l t ∂ν))) ^ 2 ∂ν := by
    rw [hm, hb]
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h₁ : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have h₂ : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg h₁.2, neg_le.mp h₁.1⟩
    simp only [g, Fₑ, Pq, v, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      l, hL k z h₁, hL k (-z) h₂]
    ring
  rw [he]
  exact self_xo_even a ha cl

end HarmonicMap
