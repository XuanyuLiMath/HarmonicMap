module

public import HarmonicMap.SixSphere.SelfTrialTransfer
public import HarmonicMap.SixSphere.SelfTrialDensity
public import HarmonicMap.SixSphere.SelfTrialEvaluated

/-!
# The exact comparison before the mean corrections

III.2A.3–4, `main.tex` lines 10604–10818, (W7). The same matched
partial isometry enters all seven test columns. The angular integral
contains all four parts of the difference, with the constant multiple
of the squared weak singular value kept outside the integral.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The exact formula (W7), with the strong and weak components split in the
matched frame, and the strict negative upper bound for the comparison value. -/
theorem self_w_seven {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : ℝ)
    (hα : firstHarmonic u (e (Fin.last 6)) = α • f (Fin.last 6)) :
    ∃ T : 𝔼 →L[ℝ] 𝔼,
      (∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) ∧
      (∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc) ∧
      T (e (Fin.last 6)) = 0 ∧ T.adjoint (f (Fin.last 6)) = 0 ∧
      (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
      (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) ∧
      (∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2) ∧
      (∀ ξ, ⟪T ξ, f (Fin.last 6)⟫ = 0) ∧
      let e₇ := e (Fin.last 6)
      let a : ℝ := 0.68
      let d : ℝ := 1.69
      let m := Real.sqrt 1.1
      let Λ : ℝ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
      let β := α * Λ / (9 / 4 * m)
      let k := fun ξ : 𝔼 => 1 + 0.10 * ⟪ξ, e₇⟫ ^ 2
      let v := fun ξ => k ξ • T ξ
      let b := f (Fin.last 6)
      let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
      let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
      let V := arrayColumn (d := 6) u v 0 b
      let P := arrayColumn (d := 6) u u 0 b
      let F := conformalField u e₇
      let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
      let h := hShift 6
      let H := shiftedJacobiForm h u
      let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
      let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
      let G := ∫ ξ : 𝕊, ‖F ξ‖ ^ 2 ∂μ
      let c := d ^ 2 / 11
      let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
      let V₇ := d * (13.5 + 6 * Λ / 1.1)
      let H₀ := 396203 / 5600 - 9226893 / 409600 * Real.pi
      let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), e₇⟫ : ℝ))
      let Ξ := fun t : ℝ =>
        let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
        let s := 1 - t ^ 2
        let ρ := Real.sqrt s
        let ξ := fun w => B (ρ • w) + t • e₇
        let U := fun w => u (ξ w)
        let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
        let p := fun w => P₀ (U w)
        let q := fun w => p w - w
        let g := fun w => (⟪w, p w⟫ : ℝ)
        let v := fun w => p w - g w • w
        let y₀ := fun w => y (ξ w)
        let P := fun w => (⟪fderiv ℝ (homExt U) w (v w), b⟫ : ℝ)
        let κ := 1 + 0.10 * t ^ 2
        let J₀ := s * (5.25 * κ ^ 2 - 4 * 0.10 * t ^ 2 * κ + 4 * 0.10 ^ 2 * t ^ 2 * s)
        let A := 5 / 4 * C₀ + 1.14 * (1 - 7 * t ^ 2)
        let B₁ := 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * s
        let D₀ := ρ * (39.6812 - 9.8865 * t ^ 2)
        let U₀ := 26.25 * κ + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
        let W₀ := -2 * 2.25 * a * 0.10 / (4 + 0.10)
        let V := -5 * A - 6.25 * c - D₀ + 5 * J₀ - 21 * κ ^ 2 + 22.5 * a * κ
        let lam := 5.1 * κ ^ 2 - 4.5 * a * κ
        ∫ η : 𝕋, (B₁ * ‖P₀ (F (ξ η))‖ ^ 2 +
          A * (gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2) +
          lam * ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫ -
          D₀ * ‖q η‖ ^ 2 + 5.1 * J₀ * ‖v η‖ ^ 2) +
          (B₁ * ⟪F (ξ η), b⟫ ^ 2 + A * gradNormSq (homExt y₀) η +
            3 * c * gradNormSq (homExt y) (ξ η) + V * y₀ η ^ 2) -
          α ^ 2 * ((5 + 26.25 * t ^ 2) * y₀ η ^ 2) -
          2 * α * (ρ * t * (U₀ * g η * y₀ η + W₀ * P η)) ∂σ
      Integrable Ξ ν ∧ 0 ≤ S ∧ H₀ < -0.0188 ∧ H₀ - S =
        (∫ t, Ξ t ∂ν) + α ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25)) := by
  obtain ⟨T, ht, ht', he, hf, he', hf', hn, ho, hs, hS⟩ := self_trial_evaluated hu e f α hα
  refine ⟨T, ht, ht', he, hf, he', hf', hn, ho, ?_⟩
  intro e₇ a d m Λ β k v b Z A V P F W h H S y G c C₀ V₇ H₀ ν Ξ
  obtain ⟨hi, hd⟩ := self_trial_density hu.toIsSmoothLink hu.harmonic e₇ b
    (e.norm_eq_one _) T a d α
  obtain ⟨hj, hh⟩ := self_trial_transfer hu.toIsSmoothLink e f T ht ht' he he' α hi
  obtain ⟨-, -, -, -, hc, hlt⟩ := self_trial_comparison
  refine ⟨hj, hs, lt_of_eq_of_lt hc.symm hlt, ?_⟩
  exact (congrArg₂ (fun x y : ℝ => x - y) hc.symm hS).trans
    (hd.trans (congrArg (· + α ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25))) hh))

end HarmonicMap
