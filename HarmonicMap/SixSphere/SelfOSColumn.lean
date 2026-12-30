module

public import HarmonicMap.SixSphere.SelfCylTable
public import HarmonicMap.SixSphere.SelfCylLow
public import HarmonicMap.SixSphere.SelfCylReindex
public import HarmonicMap.SixSphere.SelfCylStartRate
import Mathlib.Tactic.Linarith

/-!
# The first angular column of the even part

III.5F.3 of `main.tex`. The whole first column is charged
to the mixed quadratic and the even degrees above two.
The constant and all odd rows vanish.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- First angular mass in the even antipodal sector. -/
theorem self_os_column {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let U := ‖(2 : ℝ)⁻¹ • (P 2 - T (P 2))‖ ^ 2
    let Y := fun j : ℕ => ‖P (2 * j + 4)‖ ^ 2
    (∀ j, P (2 * j + 1) = 0) →
      Summable Y ∧ (∫ t, ‖V 1 t‖ ^ 2 ∂ν) ≤ U + ∑' j, Y j := by
  intro I a F V ν P U Y hodd
  obtain ⟨p, q, -, -, hm, -, -, -, hn, hr, hz, -, he, -, hP, hT', ho, se, -⟩ :=
    self_cyl_table hy e hT h₀ hM
  obtain ⟨-, h₁⟩ := self_cyl_quadratic (φ := P 2) (p := p 2) (hP 2) (hT' 2) (ho 2)
  have hU : U = ‖p 2 1‖ ^ 2 := congrArg (fun v : 𝓛 => ‖v‖ ^ 2) h₁
  have sy : Summable Y := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ se
    intro j
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [self_cyl_lambda_even j])
  have hb (j : ℕ) : ‖p (2 * j + 4) 1‖ ^ 2 ≤ Y j := by
    let k := 2 * j + 4
    change ‖p k 1‖ ^ 2 ≤ ‖P k‖ ^ 2
    have hh : ‖P k‖ ^ 2 =
        ‖p k 0‖ ^ 2 + ‖p k 1‖ ^ 2 + ‖p k 2‖ ^ 2 + ‖p k 3‖ ^ 2 + q k := hr k
    linarith only [hh, hn k, sq_nonneg ‖p k 0‖, sq_nonneg ‖p k 2‖, sq_nonneg ‖p k 3‖]
  have h := self_cyl_reindex_even (hm 1).summable sy (fun j => (he _ (hodd j)).1 1) hb
  rw [hz 0 1 (by decide), zero_add, ← hU] at h
  exact ⟨sy, (hm 1).tsum_eq.symm.le.trans h⟩

end HarmonicMap
