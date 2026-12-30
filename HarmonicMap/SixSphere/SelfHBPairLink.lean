module

public import HarmonicMap.SixSphere.SelfOSPairIntegral
public import HarmonicMap.SixSphere.SelfHBPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# All higher terms in the signed angular pairing

III.4G.4 of `main.tex`. Use the degree-two costs of III.5D.1
and the tail of III.5B.1. The first harmonic still has its
original sign.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hb_pair_triangle (x y : ℝ) : |x| ≤ |y| + |x - y| := by
  rw [add_comm]
  simpa only [sub_add_cancel] using abs_add_le (x - y) y

/-- (4G.1) with the charges in (HB) and the charge at and above degree three. -/
theorem self_hb_pair_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α m : ℝ} (hd : |α * m| ≤ 2.13) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let F := fun z => ∫ η : 𝕋, ⟪u (Z z η), Ω (η : 𝔽)⟫ ∂σ
    let Fs := fun z => ∫ η : 𝕋, p z η ∂σ
    let R' := fun z (η : 𝕋) => p z η - F z • (η : 𝔽) - Fs z
    let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R' z η + R' (-z) η),
      (1 / 2 : ℝ) • (R' z η - R' (-z) η)⟫ ∂σ
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let H := fun t => (selfAKSym (O t) * (selfAKSym (A t))ᵀ).trace +
      (selfAKSkew (O t) * (selfAKSkew (A t))ᵀ).trace
    let b := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let c := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let B := fun n t k => harmonicProj 5 n (fun η : 𝕋 => b t η k)
    let X := fun n t k => harmonicProj 5 n (fun η : 𝕋 => c t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let δ := α * m
    let I := fun t => 2 * δ * t * H t
    let U := fun t => t ^ 2 * ∑ i, ‖B 2 t i‖ ^ 2
    let V := fun t => ∑ i, ‖X 2 t i‖ ^ 2
    let Y := fun t => ∑' i : ℕ, ∑ k, ‖B (i + 3) t k‖ ^ 2
    let W := fun t => ∑' i : ℕ, ∑ k, ‖X (i + 3) t k‖ ^ 2
    Integrable I ν ∧ Integrable U ν ∧ Integrable V ν ∧ Integrable Y ν ∧ Integrable W ν ∧
      |2 * α * (∫ t, t * m * S' t ∂ν) - (∫ t, I t ∂ν)| ≤
        10.81 * (∫ t, U t ∂ν) + 0.42 * (∫ t, V t ∂ν) +
          2.13 * ((∫ t, Y t ∂ν) + ∫ t, W t ∂ν) := by
  intro ι a r Z P p q Ω F Fs R' S' A₀ O A H b c B X ν δ I U V Y W
  obtain ⟨ii, -, iy, iw, hi⟩ := self_os_pair_integral hu e f hd
  have cb : ContinuousOn (B 2) (Icc (-1) 1) := (self_ec_profile hu e f (-1) 2).1
  have cx : ContinuousOn (X 2) (Icc (-1) 1) := (self_ec_profile hu e f 1 2).1
  obtain ⟨iu, iv, hj⟩ := self_hb_pair a (e.norm_eq_one _) cb cx hd
  refine ⟨ii, iu, iv, iy, iw, ?_⟩
  refine le_trans ?_ (add_le_add hj hi)
  exact hb_pair_triangle _ _

end HarmonicMap
