module

public import HarmonicMap.SixSphere.SelfLAZeroIntegral
public import HarmonicMap.SixSphere.SelfLAProfile
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfAKMatched

/-!
# The first even interaction of a smooth link

III.6A.3–4 of `main.tex`. Use the signed displacement in the same
frame as the two sources in (6A.1).
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Integral splitting of the average against degree one, with the original sign of (EC6). -/
theorem self_la_zero_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) (b v : 𝔽) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let q := fun z w => π₀ (u (Z z w)) - w
    let d := fun z w => π₀ (conformalField u a (Z z w))
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
    let y := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let P := fun t => selfPairRaw 0 t (J t) (selfLAM b v t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x 0 t) (x 1 t) (y 0 t) (y 1 t)
    let L := fun t => selfLAZeroLow b v (F t) t h₀ S₀
    let H := fun t => selfLAZeroHigh b v (F t) (X t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t))
    Integrable P ν ∧ Integrable L ν ∧ Integrable H ν ∧
      (∫ t, P t ∂ν) = (∫ t, L t ∂ν) + ∫ t, H t ∂ν := by
  intro ι a r Z π₀ q d G D M₁ O V N F X x y M₀ m S₀ h₀ ν J P L H
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  obtain ⟨hx, hX, hdx⟩ := self_ec_profile hu e f 1 0
  obtain ⟨hy, hY, hdy⟩ := self_ec_profile hu e f 1 1
  refine self_la_zero_integral a (e.norm_eq_one _) b v h₀ S₀ hs ht F X O
    hx hy hX hY hdx hdy ?_
  intro t ht
  obtain ⟨h₁, h₂, h₃, -⟩ := self_la_profile hu e f t ht
  exact ⟨h₁, h₂, h₃⟩

end HarmonicMap
