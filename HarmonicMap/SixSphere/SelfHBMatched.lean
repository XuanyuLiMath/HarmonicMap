module

public import HarmonicMap.SixSphere.SelfHBOddLink
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfAKLinkFamily
public import HarmonicMap.SixSphere.SelfOCLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Matching both odd pairings involving degree two

III.5D.3 of `main.tex`. Use the same multiplier and isometric
coordinate throughout, then write the lowering vector as an
angular integral.
-/

open MeasureTheory Set
open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))
local notation "𝓗" => (sphericalHarmonic 5 2 : Type)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hb_matched_sum {g τ H A K I J W p F Q : ℝ}
    (hh : |J| ≤ (13.5 * g + 2.40) * H + 1.44 * g * A + (19 + 41 * τ) * K)
    (hq : W + 2.40 * H - (3.26 + 5.76 * p ^ 2) * F ≤ Q + I) :
    W + |J| ≤ Q + I + (3.26 + 5.76 * p ^ 2) * F +
      (13.5 * g * H + 1.44 * g * A) + (19 + 41 * τ) * K := by
  linarith only [hh, hq]

/-- Both (OC1) and (OC2) on the original link with the multiplier of (AK1). -/
theorem self_hb_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (b v : 𝔽) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * (75 * Real.pi / 256))) •
      diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let K := (54 : ℝ) • S₀
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let G := fun t => degreePart 5 2 (F t)
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A := fun t => ∫ η : 𝕋, selfAKTheta K η * ⟪W t, G t η⟫ ∂σ
    let U := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) •
      (∫ η : 𝕋, ⟪(η : 𝔽), F t η⟫ • (η : 𝔽) ∂σ) - ∫ η : 𝕋, F t η ∂σ)
    let I := fun t => 2 * r t * A t - Real.sqrt 5 / 3 * V t * ⟪W t, U t⟫
    let P₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (x t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let W₂ := fun t => selfOCZ (r t) * ‖P₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        (M t - ‖P₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
    let R := fun t => X t - (1 / t) • x t
    let Q := fun t => selfHBForm true p (r t) (x t) (R t)
    let B₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => F t η k)
    let T₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => D t η k)
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let N := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I₃ := fun t => selfPairRaw 2 t (J t) (N t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (B₃ t) (X t) (T₃ t)
    let M₃ := fun t => ∑ k, ‖B₃ t k‖ ^ 2
    let E := fun t => ((∑ k, ‖X t k‖ ^ 2) + (12 - 24 * s t) * M t) / s t
    p ≤ 1 →
    Integrable W₂ ν ∧ Integrable M ν ∧ Integrable Q ν ∧ Integrable I ν ∧
      Integrable I₃ ν ∧ Integrable M₃ ν ∧ Integrable E ν ∧
      (∫ t, W₂ t ∂ν) + |∫ t, I₃ t ∂ν| ≤ (∫ t, Q t ∂ν) + (∫ t, I t ∂ν) +
        (3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖W t‖ ^ 2 ∂ν) +
        (13.5 * g * (∫ t, M t ∂ν) + 1.44 * g * (∫ t, E t ∂ν)) +
        (19 + 41 * τ) * (∫ t, M₃ t ∂ν) := by
  intro m S₀ p K B a r Z q d F D x X G H W ν s V A U I P₂ U₂ M W₂ R Q B₃ T₃ τ g J N I₃ M₃ E hp
  obtain ⟨-, -, -, -, w, hw, ht, hk⟩ := self_ak_matched_scale α
  have he : K = diagonal w := hw
  have hK : Kᵀ = K := by rw [he, diagonal_transpose]
  have ht' : K.trace = 0 := by rw [he, ht]
  have hk' : ‖K‖ ≤ 7.114 * p := by rw [he]; exact hk
  obtain ⟨L, hl⟩ := self_oc_isometry
  obtain ⟨iw, im, iq, ii, hi⟩ := self_hb_odd_link hu hA K hK ht' hp hk' hl
  obtain ⟨i₃, -, im₃, ie, h₃⟩ := self_oc_link hu e f b v
  let y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨x t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
  let I' := fun t => 2 * r t * A t -
    Real.sqrt 5 / 3 * V t * ⟪W t, L.toContinuousLinearMap.adjoint (y t)⟫
  have hI : I' =ᵐ[ν] I := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t h
    have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hu' : L.toContinuousLinearMap.adjoint (y t) = U t :=
      self_oc_coordinate hl ((self_ak_link_family hu e f (-1)).1 t ht)
    unfold I' I
    rw [hu']
  refine ⟨iw, im, iq, ii.congr hI, i₃, im₃, ie, ?_⟩
  rw [← integral_congr_ae hI]
  exact hb_matched_sum h₃ hi

end HarmonicMap
