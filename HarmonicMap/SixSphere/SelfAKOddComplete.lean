module

public import HarmonicMap.SixSphere.SelfAKOddIntegral
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfAKLinkFamily
public import HarmonicMap.SixSphere.SelfAKLinkProfiles
import Mathlib.Tactic.Ring

/-!
# The odd first mode with the full shifted cubic

III.5A.1 of `main.tex`. The derivative of the odd part is even. Use all three orthogonal
components to recover the unscaled derivative in the strong density.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_odd_frame_energy (E : 𝕄) (B : ℝ) :
    B * ‖selfAKSym E‖ ^ 2 + B * ‖selfAKSkew E‖ ^ 2 + B * selfAKTrace E ^ 2 =
      B * (‖E‖ ^ 2 / 6) := by
  rw [(self_ak_frame E).2.2.2.2]
  ring

/-- The odd comparison with the shifted cubic of weight 155. -/
theorem self_ak_odd_complete {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    p < 1 →
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z + D (-z))
    let S := fun z => selfAKSym (O z)
    let N := fun z => selfAKSkew (O z)
    let h := fun z => selfAKTrace (O z)
    let DS := fun z => selfAKSym (E z)
    let DN := fun z => selfAKSkew (E z)
    let H := fun z => selfAKTrace (E z)
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (B (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let b := fun z w => (1 / 2 : ℝ) • (q z w + (-1 : ℝ) • q (-z) w)
    let T := (54 : ℝ) • S₀
    let K := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let U := fun z => K z * (‖E z‖ ^ 2 / 6)
    let G := fun z => K z * ‖DS z - selfAKShift z • S z‖ ^ 2 +
      K z * ‖DN z - selfAKShift z • N z‖ ^ 2 + K z * H z ^ 2 +
      selfAKOddBound p (S z) (N z) (h z) z
    let D₁ := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let A := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let J := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (A z) η, selfAKLinear (A z) η⟫ ∂σ
    let B₃ := fun z => degreePart 5 3 (b z)
    let C := fun z => selfAKCubic T (A z) (S z) (-t z / 4)
    let E₃ := fun z => ∫ η : 𝕋, 155 * ‖B₃ z η‖ ^ 2 + 2 * ⟪C z η, B₃ z η⟫ ∂σ
    let Q := fun z => ∫ η : 𝕋, 155 * ‖B₃ z η + (155 : ℝ)⁻¹ • C z η‖ ^ 2 ∂σ
    let V := fun z => U z + D₁ z + r z * (J z + E₃ z)
    Integrable G ρ ∧ Integrable (fun z => r z * Q z) ρ ∧ Integrable V ρ ∧
    (∫ z, G z ∂ρ) + (∫ z, r z * Q z ∂ρ) ≤ ∫ z, V z ∂ρ := by
  intro B a M₀ m S₀ p hp F M D O E S N h DS DN H ρ r q b T K U G D₁ t A J B₃ C E₃ Q V
  obtain ⟨iG, iF, hg⟩ := self_ak_matched hu e f α hp
  let F₀ := fun z => K z * ‖DS z‖ ^ 2 + K z * ‖DN z‖ ^ 2 + K z * H z ^ 2 +
    selfAKOddRaw T (S z) (N z) (h z) z
  have he : F₀ = fun z => U z + selfAKOddRaw T (S z) (N z) (h z) z := by
    funext z
    exact congrArg (· + selfAKOddRaw T (S z) (N z) (h z) z) (ak_odd_frame_energy (E z) (K z))
  change Integrable F₀ ρ at iF
  change (∫ z, G z ∂ρ) ≤ ∫ z, F₀ z ∂ρ at hg
  rw [he] at iF hg
  obtain ⟨-, cb⟩ := self_ak_link_family hu e f (-1)
  obtain ⟨cS, cN, ch, -, cU⟩ := self_ak_link_profiles hu e f (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] at cS cN ch cU
  obtain ⟨iQ, iV, hv⟩ := self_ak_odd_integral a (e.norm_eq_one _) T b cb S N h cS cN ch U cU iF
  exact ⟨iG, iQ, iV, (add_le_add_left hg _).trans hv⟩

end HarmonicMap
