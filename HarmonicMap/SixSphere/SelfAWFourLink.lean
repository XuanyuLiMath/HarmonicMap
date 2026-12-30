module

public import HarmonicMap.SixSphere.SelfAWFourProfiles
public import HarmonicMap.SixSphere.SelfAWFourSlice
import HarmonicMap.SixSphere.SelfAWFourRaw
import Mathlib.Tactic.Linarith

/-!
# The mixed series on the given link

III.4C.2, (4C.4) of `main.tex`. At each height separate
the angular average from the mixed terms in (AE) and (W7).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The mixed summand at angular degree n+1, with the radial factor kept outside. -/
theorem self_aw_four_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α z : ℝ) (hz : z ^ 2 ≤ 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z (η : 𝕋) => (⟪(η : 𝔽), p z η⟫ : ℝ)
    let y := fun z (η : 𝕋) => (⟪U z η, b⟫ : ℝ)
    let D := fun z (η : 𝕋) =>
      (⟪fderiv ℝ (homExt (U z)) η (p z η - g z η • (η : 𝔽)), b⟫ : ℝ)
    let b₁ := fun z (i : Fin 6) (η : 𝕋) => (⟪U z η, f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let Q := fun n m z => ∑ i, degreeStep 5 (n + 1) i (harmonicProj 5 m (b₁ z i))
    let V := fun n z => harmonicProj 5 (n + 1) (y z)
    let C := fun i z => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Q n n z, V n z⟫ +
      C ((n : ℝ) + 6) z * ⟪Q n (n + 2) z, V n z⟫
    let K := 0.45 * β + 1.5 * (Y / 10)
    let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
    let N := fun z : ℝ => (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - z ^ 2)
    let c := fun z => selfWRSixA β Y (z ^ 2) - α * z * selfWRU (z ^ 2)
    let M := fun z => (∫ η, g z η ∂σ) * (∫ η, y z η ∂σ)
    let R := fun z => ∫ η, r z *
      (selfWRSixA β Y (z ^ 2) * g z η * y z η - 4 * N z * K * D z η) ∂σ
    let L := fun z => ∫ η, r z * z * (selfWRU (z ^ 2) * g z η * y z η + W * D z η) ∂σ
    Summable (fun n => T n z) ∧
      2 * R z - 2 * α * L z = 2 * r z * (c z * M z + ∑' n, T n z) := by
  intro B a b r U p g y D b₁ Q V C T K W N c M R L
  obtain ⟨hg, hy, hD, hs⟩ := self_aw_four_profiles hu e f
  obtain ⟨A, -, -, hA⟩ := self_strong_basis f
  have h := self_aw_four_slice (hs z hz) b A.toContinuousLinearMap.adjoint β Y α z
  rw [hA] at h
  have ht : HasSum (fun n => T n z)
      (c z * ((∫ η, g z η * y z η ∂σ) - M z) +
        (-4 * N z * K - α * z * W) * (∫ η, D z η ∂σ)) := h
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  exact self_aw_four_raw (self_aw_slice hg hz') (self_aw_slice hy hz')
    (self_aw_slice hD hz') (r z) (selfWRSixA β Y (z ^ 2)) (N z) K (selfWRU (z ^ 2)) W α z

end HarmonicMap
