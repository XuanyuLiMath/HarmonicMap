module

public import HarmonicMap.SixSphere.SelfAxes
public import HarmonicMap.SixSphere.SelfAngularMatched
public import HarmonicMap.SixSphere.SelfStrongBasis

/-!
# The spread constraint in matched coordinates

III.2B.3, `main.tex` lines 11154–11178. The first moments are those
of the actual displacement. In particular, the spread matrix is
the one in the displacement budget.
-/

open MeasureTheory Metric Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The final line of (AX5), with both angular tests scaled by the spread matrix. -/
theorem self_axes_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => P (U t w)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let M := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    let Y := fun t => ∫ η : 𝕋, r t * ⟪Q t η, H η⟫ ∂σ
    let Z := fun t => ∫ η : 𝕋, r t * (θ η * N t η) ∂σ
    Tᵀ = T ∧ T.trace = 0 ∧ Integrable Y ν ∧ Integrable Z ν ∧
      54 * M * ‖T‖ ^ 2 + Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, Z t ∂ν) = 0 := by
  intro B a a' P
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨C, -, h', hadj⟩ := self_strong_basis f
  have hb : ⇑B' = B := funext hB
  have hc : ⇑C.toContinuousLinearMap.adjoint = P := hadj
  have hx := self_axes hu B' C a h (e.norm_eq_one _) a' h' (f.norm_eq_one _)
    (fun i : Fin 6 => α i.castSucc)
  rw [hb, hc] at hx
  have hm := (self_angular_matched hu hA).2.2
  exact hx (fun i j => (hm i j).1) (fun i j => (hm i j).2.2.1)

end HarmonicMap
