module

public import HarmonicMap.SixSphere.SelfMomentBudget
public import HarmonicMap.SixSphere.SelfMomentScale
public import HarmonicMap.SixSphere.SelfG19Frame
public import HarmonicMap.SixSphere.SelfG17Size
import HarmonicMap.SixSphere.SelfG16Variance
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SelfDiagonal

/-!
# Normalization on the singular frame of the link

III.3E.2, `main.tex` lines 13202–13223. Compute the scale from
the strong coordinates used in III.2A.1. Use (G19) for the
two moments and (VS) for p in (M.3).
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔼

/-- The exact contraction, normalized budget and (M.3) on a smooth link. -/
theorem self_moment_normalized {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let R := 75 * Real.pi / 256
    let S := (Real.sqrt 6 / (7 * R)) •
      Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let p := 52 * ‖S‖ / 6.85
    let m := Real.sqrt v
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let a := P (sphereAverage u)
    let w := a + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    let β := Real.sqrt ((5 / 3) / g)
    let X := β * ‖P b‖
    let V := β * ‖w‖
    5 / 3 ≤ g → 0 < β ∧ β ^ 2 ≤ 1 ∧ 12 * X ^ 2 + 168 * V ^ 2 = 1 ∧
      0.545 * m ^ 2 + 0.09375 * X ^ 2 + 6.45 * (β * ‖a‖) ^ 2 < 0.03394 ∧
      m < 0.232 ∧ p ^ 2 ≤ 17 * m ^ 2 ∧ 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2 := by
  intro ℓ v b ρ R S p m P a w g β X V
  let D := sixHarmonics u x
  have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  obtain ⟨hx, h₇, -⟩ := frame_facts hF hs₀
  have hℓ : 0 ≤ ℓ := hx _
  have hV := self_g_sixteen_variance hs₀ h₇ hα (self_axis_sq hF hA) hℓ hl hv'.le
  have hd' : 0.29 * D.s * v < 0.01711 := by
    have h := mul_le_of_le_one_left (show 0 ≤ v from hv) hs₁
    linarith only [h, show v < 0.059 from hv']
  have hp : p ^ 2 ≤ 17 * D.s * v :=
    (self_g_seventeen_sm (α := α) hs₀.le hv hV (hV.trans_lt hd')).2.1
  have hp' : p ^ 2 ≤ 17 * m ^ 2 := by
    rw [show m ^ 2 = v from Real.sq_sqrt hv]
    linarith only [hp, mul_le_of_le_one_left (show 0 ≤ v from hv) hs₁]
  have hh := (self_g_nineteen_frame hu hF hs ht hα hA hA' hX h₆ hl hd hv hv'.le hZ hz' hze hw).2
  have hn₀ : 3 / 16 * ‖b‖ ^ 2 ≤ degreeMass u 2 := by
    have hz : D.z * D.q 2 = degreeMass u 2 / D.s := by
      change D.t / D.s * (degreeMass u 2 / D.t) = _
      field_simp
    have h : 3 / 16 * ‖b‖ ^ 2 ≤ D.s * (D.z * D.q 2) :=
      (self_g_seventeen_zonal hu.toIsSmoothLink e x hs₀ ht).1
    rwa [hz, mul_div_cancel₀ _ hs₀.ne'] at h
  have hU : 0 ≤ D.U := tsum_nonneg fun i => div_nonneg (hn _) ht₀.le
  have hQ := add_nonneg (sub_nonneg.mpr hn₀) (mul_nonneg ht₀.le hU)
  have hb := self_moment_budget f (sphereAverage u) b hs₀ hs₁ hℓ hQ hh
  refine self_moment_scale (Real.sqrt_nonneg _) hp' a (P b) ?_
  rw [show m ^ 2 = v from Real.sq_sqrt hv]
  exact hb

end HarmonicMap
