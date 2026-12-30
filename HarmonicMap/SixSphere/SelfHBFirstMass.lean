module

public import HarmonicMap.SixSphere.SelfOCFourMass

/-!
# First angular mass in the even round sector

III.5D.3 and III.5H.1 of `main.tex`. The angular linear parts of the odd
displacement and its even weighted derivative have matrices O and E.
Their squared masses equal one sixth of the squared Frobenius norms.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Identify the two degree-one masses in the strong coordinate comparison. -/
theorem self_hb_first_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 1 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 1 (fun η : 𝕋 => D t η k)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    ∀ t ∈ Ioo (-1 : ℝ) 1, (∑ k, ‖x t k‖ ^ 2) = ‖O t‖ ^ 2 / 6 ∧
      (∑ k, ‖X t k‖ ^ 2) = ‖E t‖ ^ 2 / 6 := by
  intro B a r Z q d F D x X A₀ D₀ O E t ht
  obtain ⟨hx, hX⟩ := self_oc_five_linear hu e f t (Ioo_subset_Icc_self ht)
  exact ⟨(self_oc_four_mass (O t) (V := x t) hx).symm,
    (self_oc_four_mass (E t) (V := X t) hX).symm⟩

end HarmonicMap
