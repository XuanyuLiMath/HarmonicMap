module

public import HarmonicMap.SixSphere.SelfHDPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic reserve on the smooth link

III.5B.4 of `main.tex`. The fourth-mode cost on the right
cancels pointwise. The remaining change to the integrand has zero mean.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hd_cubic_collect {Y V R I U T E P F Q : ℝ}
    (h : Y ≤ (V + R) + (I + U) + T + E + F) :
    Y ≤ Q + (I + U) + T + P + F + ((V + R - Q) + (E - P)) := by
  linarith only [h]

/-- (HT2) and (HT3) with the original derivative and the unmodified adjacent pairing. -/
theorem self_hd_cubic_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool) (b v : 𝔽) {a₀ : ℝ} :
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    τ ≤ 1 → g ≤ a₀ →
    let c : ℝ := if odd then 1 else -1
    let δ : ℝ := if odd then 0 else 1
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let X := fun i t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (63.75 * (1 + 0.10 * t ^ 2) * r t) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let P := fun t => selfPairRaw 3 t (J t) (M t) (selfPairDOne b v t) (selfPairD b v t)
      (selfPairP b v t) (x 3 t) (x 4 t) (X 3 t) (X 4 t)
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let N := fun t => ∑ k, ‖x 3 t k‖ ^ 2
    let Q := fun t => W t * (∑ k, ‖X 3 t k‖ ^ 2)
    let L := fun t => ‖(selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x 3 t k))‖ ^ 2
    let C := fun t => if odd then 150 * L t + 100 * (N t - L t) else 155 * N t
    let V₀ := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let D₀ := fun t => r t * (39.6812 - 9.8865 * t ^ 2)
    let A := fun t : ℝ => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * t ^ 2)
    let κ := fun t : ℝ => 1 + 0.10 * t ^ 2
    let lam := fun t => 5.1 * κ t ^ 2 - 4.5 * 0.68 * κ t
    let I := fun t => 16 * A t + 2 * lam t - D₀ t + V₀ t / 4 - (12.75 * r t + 15.13)
    let U := fun t => 16 * A t - 8 * lam t - D₀ t - (12.75 * r t + 9.73)
    let K := fun t => 114.3 - 171.5 * r t + 143 * s t
    let T := fun t => (K t + 7.68 * τ / s t) * (∑ k, ‖x 4 t k‖ ^ 2)
    ∃ H : ℝ → ℝ, Integrable H ν ∧ (∫ t, H t ∂ν) = 0 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, r t * C t + δ * (19 + 41 * τ) * N t ≤
        Q t + (I t * L t + U t * (N t - L t)) + T t + P t + δ * (36 * a₀) * N t + H t := by
  intro τ g hτ ha c δ B a r Z q d F D x X ν J M P s W N Q L C V₀ D₀ A κ lam I U K T
  let E := fun t => selfPairLeft 3 t δ (J t) (M t) (selfPairDOne b v t) (selfPairD b v t)
    (selfPairP b v t) (x 3 t) (x 4 t) (X 3 t)
  let Y := fun t => X 3 t - (δ / t) • x 3 t
  let G := fun t => δ * ((5 * selfWRBc + 7 * 1.14 * s t) * N t)
  let R := fun t => W t * (∑ k, ‖Y t k‖ ^ 2)
  let H := fun t => ((G t + R t) - Q t) + (E t - P t)
  have h : Integrable H ν ∧ (∫ t, H t ∂ν) = 0 := self_hd_pair hu e f odd b v
  refine ⟨H, h.1, h.2, fun t ht => ?_⟩
  have hs : 0 < s t := by
    unfold s
    nlinarith only [ht.1, ht.2]
  have hr : 0 < r t := Real.sqrt_pos.2 hs
  have hr' : r t ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg t))
  have hr₂ : r t ^ 2 = s t := Real.sq_sqrt hs.le
  have hz : t ^ 2 = 1 - r t ^ 2 := by rw [hr₂]; unfold s; ring
  have hx (i k) : x i t k ∈ sphericalHarmonic 5 i := harmonicProj_mem _ _ _
  have hh := self_hd_cubic b v odd hr hr' hz (hx 3) (hx 4) (X 3 t) hτ ha
  dsimp only at hh
  rw [← hz, hr₂] at hh
  exact hd_cubic_collect (Q := Q t) (P := P t) hh

end HarmonicMap
