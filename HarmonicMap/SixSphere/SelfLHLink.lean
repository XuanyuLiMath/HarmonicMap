module

public import HarmonicMap.SixSphere.SelfLHThree
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfLEMean
public import HarmonicMap.SixSphere.SelfAKMatched

/-!
# The second high-mean estimate for the smooth link

III.6B.1 of `main.tex`. Use the angular degree-two projection
of the even slice and the odd part of its conformal derivative.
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

/-- Equation (EV3) with the same quadratic and high mean as in the even bound. -/
theorem self_lh_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (F t η), f i.castSucc⟫ : ℝ) ∂σ)
    let A := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let P := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Y := fun t => A t - P t
    |∫ t, selfLCHigh S₀ (Y t) t (B t) ∂ρ| ≤
      1.406 * p ^ 2 / τ * (∫ t, ‖Y t‖ ^ 2 ∂ρ) + τ * selfLHCost ρ B T := by
  intro ι a M₀ m S₀ p F ρ r π₀ m₁ b q G d D B T V A P Y
  obtain ⟨hs, hz, -⟩ := self_ak_matched_scale α
  obtain ⟨hy, ho⟩ := self_le_mean hu e f
  obtain ⟨hb, ht, hd⟩ := self_ec_profile hu e f 1 2
  have he (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : B (-t) = B t := by
    have hg : G (-t) = G t := by
      funext w
      unfold G
      rw [neg_neg, one_smul, one_smul, add_comm (q (-t) w)]
    unfold B
    rw [hg]
  exact self_lh_three a (e.norm_eq_one _) S₀ hs hz hτ hy hb ht
    (fun _ _ => harmonicProj_mem _ _ _) (fun _ _ => harmonicProj_mem _ _ _) he hd ho

end HarmonicMap
