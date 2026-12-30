module

public import HarmonicMap.SixSphere.SelfAWTwoLink
public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfAWTwoLinear
import HarmonicMap.SixSphere.SelfAWTwoMatrix
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAxesMatched

/-!
# The first harmonic charges of (AW2)

III.4C.3 and III.5A.1 of `main.tex`. Identify the odd difference and
centered even sum with the symmetric parts of the moment matrices.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two first-mode squares in (AW2) agree with their matrix expressions. -/
theorem self_os_two_point {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let κ := 54 * ‖S₀‖
    let θ₀ := NormedSpace.normalize (harmonicProj 5 2 θ)
    let L₂ := fun z => (2 : ℝ) • Zh 1 1 z
    let Sv := fun z => (1 / 2 : ℝ) • (L₂ z - L₂ (-z))
    let R₁ := fun z => (1 / 2 : ℝ) • (L₂ z + L₂ (-z)) - (κ / 54) • θ₀
    let A₀ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (p₀ z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (A₀ z - A₀ (-z))
    let A := fun z => (1 / 2 : ℝ) • (A₀ z + A₀ (-z))
    ∀ t ∈ Icc (-1 : ℝ) 1, ‖Sv t‖ ^ 2 = ‖selfAKSym (O t)‖ ^ 2 ∧
      ‖R₁ t‖ ^ 2 = ‖selfAKSym (A t) - S₀‖ ^ 2 := by
  intro M₀ ρ₀ S₀ n G r u₀ p₀ B θ Zh κ θ₀ L₂ Sv R₁ A₀ O A t ht
  let P := fun X : 𝕄 => harmonicProj 5 2 (fun η : 𝕋 =>
    Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin X η⟫)
  let T := fun z => selfAKSym (A₀ z)
  have h (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      (T z)ᵀ = T z ∧ (T z).trace = 0 ∧ L₂ z = P (T z) := by
    let q := fun w : 𝔽 => p₀ z w - w
    have cq : Continuous fun η : 𝕋 => q η :=
      (self_aw_slice (self_aw_coordinates hu e f).2 hz).sub continuous_subtype_val
    exact self_aw_two_linear (b := q) cq
  obtain ⟨hs, hz, hp⟩ := h t ht
  obtain ⟨hs', hz', hp'⟩ := h (-t) ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  obtain ⟨L, _, _, hL, -⟩ := self_ak_frame_maps
  have hO : selfAKSym (O t) = (1 / 2 : ℝ) • (T t - T (-t)) := by
    simp only [O, T, ← hL, map_smul, map_sub]
  have hE : selfAKSym (A t) = (1 / 2 : ℝ) • (T t + T (-t)) := by
    simp only [A, T, ← hL, map_smul, map_add]
  constructor
  · unfold Sv
    rw [hp, hp', hO]
    exact congrArg (fun x : ℝ => x ^ 2) (by
      simpa only [smul_add, sub_eq_add_neg, neg_smul, smul_neg] using
        (self_aw_two_matrix (T t) (T (-t)) hs hz hs' hz' (1 / 2) (-(1 / 2))).2)
  · obtain ⟨hs₀, ht₀, -⟩ := self_axes_matched hu hA
    have hc : (κ / 54) • θ₀ = P S₀ := (self_aw_two_link hu hA).1
    unfold R₁
    rw [hp, hp', hc, hE, self_aw_two_center (T t) (T (-t)) S₀ hs hz hs' hz' hs₀ ht₀]

end HarmonicMap
