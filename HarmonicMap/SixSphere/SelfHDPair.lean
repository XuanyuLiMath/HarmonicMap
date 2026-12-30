module

public import HarmonicMap.SixSphere.SelfHDKinetic
public import HarmonicMap.SixSphere.SelfPairHTTwo
public import HarmonicMap.SixSphere.SelfHDCubic
import Mathlib.Tactic.FunProp

/-!
# The cubic transfer on the link

III.5B.4 of `main.tex`. After adjusting the derivative
and transferring the cubic pairing, the combined change integrates to zero.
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

/-- Two changes to the integrand in (HT2) with zero total integral. -/
theorem self_hd_pair {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool) (b v : 𝔽) :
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
    let E := fun t => selfPairLeft 3 t δ (J t) (M t) (selfPairDOne b v t) (selfPairD b v t)
      (selfPairP b v t) (x 3 t) (x 4 t) (X 3 t)
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let N := fun t => ∑ k, ‖x 3 t k‖ ^ 2
    let L := fun t => X 3 t - (δ / t) • x 3 t
    let Q := fun t => W t * (∑ k, ‖X 3 t k‖ ^ 2)
    let G := fun t => δ * ((5 * selfWRBc + 7 * 1.14 * s t) * N t)
    let R := fun t => W t * (∑ k, ‖L t k‖ ^ 2)
    let H := fun t => ((G t + R t) - Q t) + (E t - P t)
    Integrable H ν ∧ (∫ t, H t ∂ν) = 0 := by
  intro c δ B a r Z q d F D x X ν J M P E s W N L Q G R H
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by unfold M r; fun_prop
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f c 3
  obtain ⟨cy, cY, dy⟩ := self_ec_profile hu e f c 4
  obtain ⟨ip, ie, -, -, h, -⟩ :=
    self_pair_ht_two a (e.norm_eq_one _) 3 δ b v hJ hM cx cy cX cY dx dy
  have iP : Integrable P ν := ip
  have iE : Integrable E ν := ie
  have he : (∫ t, E t ∂ν) = ∫ t, P t ∂ν := h
  let U := fun t => G t + R t - Q t
  have hk : Integrable U ν ∧ (∫ t, U t ∂ν) = 0 := self_hd_kinetic hu e f odd 3
  refine ⟨hk.1.add (iE.sub iP), ?_⟩
  change (∫ t, U t + (E t - P t) ∂ν) = 0
  have isub : Integrable (fun t => E t - P t) ν := iE.sub iP
  rw [integral_add hk.1 isub, hk.2, integral_sub iE iP, he, sub_self, zero_add]

end HarmonicMap
