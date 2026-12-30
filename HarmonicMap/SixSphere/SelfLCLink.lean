module

public import HarmonicMap.SixSphere.SelfLCIntegral
public import HarmonicMap.SixSphere.SelfLCLowering
public import HarmonicMap.SixSphere.SelfLBLink
public import HarmonicMap.SixSphere.SelfSCProfiles

/-!
# The low sources of a smooth link

III.6A.1 and III.6A.5 of `main.tex`. The polynomial part of
the mean is the same in both shifts. Substitute the two
lowering identities and the signed trace of the linear frame.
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

/-- Equation (EV9) at the actual link, including both integrable residuals. -/
theorem self_lc_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let q₀ := fun t w => J (u (Z t w)) - w
    let U₀ := fun t w => (1 / 2 : ℝ) • (q₀ t w + (1 : ℝ) • q₀ (-t) w)
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let d := fun t w => J (conformalField u a (Z t w))
    let U₁ := fun t w => (1 / 2 : ℝ) • (d t w - (1 : ℝ) • d (-t) w)
    let y := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U₀ t η k)
    let z := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U₁ t η k)
    let v := m + (0.2 : ℝ) • b
    let M₀ := 75 * Real.pi / 256
    let m₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m₀)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let W := fun t => 2 * Real.sqrt (s t) *
      (∫ η : 𝕋, selfAKTheta ((54 : ℝ) • S) η * ⟪F t, degreePart 5 2 (U₀ t) η⟫ ∂σ)
    let A := fun t => selfLBFixed b v h₀ S t (y t)
    let R := fun t => selfLCPure (y t) (z t)
    let L := fun t => selfLCLow b v h₀ S t (y t)
    let K := fun t => selfLCHigh S (F t - P t) t (y t)
    Integrable R ν ∧ Integrable L ν ∧ Integrable K ν ∧
      14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) + (∫ t, A t ∂ν) +
        (∫ t, W t ∂ν) = (∫ t, R t ∂ν) + (∫ t, selfLCCost b v t ∂ν) +
          (∫ t, L t ∂ν) + (∫ t, K t ∂ν) := by
  intro B a ν s Z J m b V G N H F X C I Y D P q₀ U₀ U T d U₁ y z v M₀ m₀ S h₀ W A R L K
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  obtain ⟨hy, hz, hd⟩ := self_ec_profile hu e f 1 2
  obtain ⟨hF, -, hY, hD, -⟩ := self_sc_profiles hu e f
  have iA := (self_lb_link hu e f α b v).2.2.1
  have hP : P = selfLCMean b v := funext (self_lc_mean b m)
  unfold U K
  rw [hP]
  exact self_lc_integral a (e.norm_eq_one _) b v h₀ S hs ht U₀ z hF hY hD hy hz hd
    (self_lc_lowering hu e f) iA

end HarmonicMap
