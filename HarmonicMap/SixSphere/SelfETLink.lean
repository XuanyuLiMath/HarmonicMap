module

public import HarmonicMap.SixSphere.SelfETIntegral
public import HarmonicMap.SixSphere.SelfOSWeakTrace
public import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The even first mode of the original link

III.5H.1 of `main.tex`. Express the integrated form (ET) in
the same frame as (EC2), (FI25) and the weak comparison.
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

/-- Exact accounting of the even linear charges on the strong target. -/
theorem self_et_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (S₀ : 𝕄) (h₀ p l R β hB g : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let A := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (X z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (X z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (A z + A (-z))
    let D := fun z => (1 / 2 : ℝ) • (D₁ z - D₁ (-z))
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let K := fun z => ∫ η, ⟪u (X z η), Ω (η : 𝔽)⟫ ∂σ
    let F := fun z => 1 - (K z + K (-z)) / 2 - h₀
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun z => selfAKSym (O z)
    let T := fun z => S z - S₀
    let N := fun z => selfAKSkew (O z)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let C₁ := fun z => selfAKEvenBound (T z) (N z) (H z) p (r z)
    let V := fun z => (6.3536 + 1.14 * (1 - z ^ 2)) *
      (‖selfAKSym (D z)‖ ^ 2 + ‖selfAKSkew (D z)‖ ^ 2 + selfAKTrace (D z) ^ 2)
    let P := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - (37 - 10 * p) * l +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let Y := fun z => ‖T z‖ ^ 2
    let Z := fun z => z ^ 2 * ‖N z‖ ^ 2
    let M := fun z => ‖O z‖ ^ 2 / 6
    let E := fun z => 0.494 * p ^ 2 * Real.sqrt g * ‖P z‖ ^ 2
    let U := fun z => selfETForm (O z) (D z) S₀ h₀ p l R β (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
    let J := fun z => (1 - z ^ 2) / selfWRSixW (z ^ 2) * F z ^ 2
    Integrable U ρ ∧ Integrable E ρ ∧
      (∫ z, U z ∂ρ) = (∫ z, V z + C₁ z ∂ρ) + (∫ z, C z * F z ^ 2 ∂ρ) -
        1.04 * Q * (∫ z, F z ^ 2 ∂ρ) - 14 * R * (∫ z, J z ∂ρ) -
        (5 + 4 * β) * (∫ z, Y z ∂ρ) - 2.92 * (∫ z, Z z ∂ρ) -
        hB * (∫ z, M z ∂ρ) - ∫ z, E z ∂ρ := by
  intro B a X A D₁ O D Ω K F
  obtain ⟨B', hc, hb, -⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = B from funext hc] at hm
  obtain ⟨cA, cD, -⟩ := hm
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have co : ContinuousOn O (Icc (-1) 1) :=
    (cA.add (cA.comp continuousOn_id.neg hn)).const_smul (1 / 2 : ℝ)
  have cd : ContinuousOn D (Icc (-1) 1) :=
    (cD.sub (cD.comp continuousOn_id.neg hn)).const_smul (1 / 2 : ℝ)
  refine self_et_integral a ha S₀ h₀ p l R β hB g (F := F) co cd ?_
  intro z hz
  exact congrArg (fun y => y - h₀) (self_os_weak_trace hu e f z hz).2

end HarmonicMap
