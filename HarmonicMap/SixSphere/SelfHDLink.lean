module

public import HarmonicMap.SixSphere.SelfHDCubicLink
public import HarmonicMap.SixSphere.SelfHDTransfer
public import HarmonicMap.SixSphere.SelfHDPoint
public import HarmonicMap.SixSphere.SelfHBRegular
public import HarmonicMap.Defs.SelfHR
import Mathlib.Tactic.Linarith

/-!
# The high-mode comparison on the link

III.5B.2–4 of `main.tex`. Combine (HT) and (HT2) before
integrating. Their fourth-mode costs agree at each interior latitude.
Only a function of integral zero remains from the three radial transfers.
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

private theorem hd_combine {A B C K M P Q R S T U V W X Y : ℝ}
    (hc : A ≤ B + C + K + P + M + Q) (hh : K + R ≤ S + T + U + (V + W + X)) :
    A + R ≤ (B + C) + (S + T) + (P + (V + W + Y)) + M + U + (Q + (X - Y)) := by
  linarith only [hc, hh]

/-- The high estimate with the spherical series and the original pairings.
The last term integrates to zero for either parity. -/
theorem self_hd_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool) (b v : 𝔽)
    {a₀ K₀ : ℝ} (hk : K₀ ≤ 7.114) :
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
    let S := fun t => ∑' i, selfHRDensity u e f c i t
    ∃ R : ℝ → ℝ, Integrable R ν ∧ (∫ t, R t ∂ν) = 0 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ p q' : 𝓑,
      (∀ k, ⇑(p k) =ᵐ[σ] fun η : 𝕋 => F t η k) ∧
      (∀ k, ⇑(q' k) =ᵐ[σ] fun η : 𝕋 => D t η k) ∧
      let y := p - x 0 t - x 1 t - x 2 t - x 3 t
      let Y := q' - X 0 t - X 1 t - X 2 t - X 3 t
      ∃ H : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt H) {0}ᶜ ∧
        (∀ k, ⇑(y k) =ᵐ[σ] fun η => H η k) ∧
        (∀ n k, harmonicProj 5 n (fun η => H η k) = if n < 4 then 0 else x n t k) ∧
        let m := ∑ k, ‖y k‖ ^ 2
        let V := ∑ k, ‖Y k‖ ^ 2
        let E := ∫ η : 𝕋, gradNormSq (homExt H) η ∂σ
        let Z₀ := ∫ η : 𝕋, ⟪H η, currentOperator H η⟫ ∂σ
        let d₁ := selfPairDOne b v t
        let e' := EuclideanSpace.basisFun (Fin 6) ℝ
        let I₀ := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt H) η (e' i), e' i⟫ : ℝ)) * ⟪H η, d₁⟫ ∂σ
        let G := selfPairI (M t + selfPairP b v t - (8 : ℝ) • d₁) y y -
          2 * t * selfPairI (selfPairD b v t) Y y
        let L₄ := (selfModeV 4)⁻¹ • ∑ l, degreeStep 5 3 l (x 4 t l)
        let T := 12 * lam t * ‖L₄‖ ^ 2 + 100 * r t * (∑ l, ‖x 4 t l‖ ^ 2) +
          160 * r t * (∑ l, ‖x 5 t l‖ ^ 2)
        let A₀ := A t * (E - 5 * m) + lam t * (Z₀ - 5 * m) -
          (D₀ t + Real.sqrt 20 * K₀ * r t + 17.43) * m
        r t * C t + δ * (19 + 41 * τ) * N t + T ≤
          (Q t + (I t * L t + U t * (N t - L t))) + (A₀ + W t * V) +
          (P t + (1 / 2 * selfModeProduct (J t) y y + 2 * I₀ + G)) +
          δ * (36 * a₀) * N t + τ * S t + R t := by
  intro τ g hτ ha c δ B a r Z q d F D x X ν J M P s W N Q L C V₀ D₀ A κ lam I U S
  obtain ⟨p, q', hp, hq, iG, iG', hg⟩ := self_hd_transfer hu e f c b v
  obtain ⟨R₀, iR, hz, hc⟩ := self_hd_cubic_link hu e f odd b v hτ ha
  let y := p - x 0 - x 1 - x 2 - x 3
  let Y := q' - X 0 - X 1 - X 2 - X 3
  let d₁ := selfPairDOne b v
  let D₁ := selfPairD b v
  let G := fun t => selfPairI (M t + selfPairP b v t - (8 : ℝ) • d₁ t) (y t) (y t) -
    2 * t * selfPairI (D₁ t) (Y t) (y t)
  let G' := fun t => selfPairI (M t - (5 : ℝ) • d₁ t) (y t) (y t) -
    t * selfModeInteraction 0 (-(D₁ t)) (D₁ t) (y t) (Y t)
  have i : Integrable G ν := iG
  have i' : Integrable G' ν := iG'
  have he : (∫ t, G' t ∂ν) = ∫ t, G t ∂ν := hg
  have isub : Integrable (fun t => G' t - G t) ν := i'.sub i
  refine ⟨fun t => R₀ t + (G' t - G t), iR.add (i'.sub i), ?_, fun t ht => ?_⟩
  · rw [integral_add iR isub, integral_sub i' i, hz, he, sub_self, zero_add]
  have ht' := Ioo_subset_Icc_self ht
  have hf : ContDiffOn ℝ ∞ (homExt (F t)) {0}ᶜ := self_hb_regular hu e f c t ht'
  obtain ⟨H, hh, hy, hproj, hb⟩ :=
    self_hd_point (D := D t) (X := q' t) b v ht hk hf (hp t ht') (hq t ht')
  refine ⟨p t, q' t, hp t ht', hq t ht', H, hh, hy, hproj, ?_⟩
  exact hd_combine (Y := G t) (hc t ht) hb

end HarmonicMap
