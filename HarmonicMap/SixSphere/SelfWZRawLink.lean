module

public import HarmonicMap.SixSphere.SelfWZRaw
public import HarmonicMap.SixSphere.SelfWJExpansion
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAWMean

/-!
# The original adjacent and first-mode pairings

III.4G.4 of `main.tex`. Match the multiplier of (2B.2) and the actual first
angular projection of the strong coordinates with the two signed summands.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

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

/-- Replace the shifted sources by the original terms in (4C.3) and (4C.5). -/
theorem self_wz_raw_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔽) (β Y α : ℝ) :
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let p := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i z => harmonicProj 5 1 (fun η : 𝕋 => p z η i - (η : 𝔽) i)
    let c := fun z => 62.5 * (α * z - w z)
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ + (c z * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let U := fun z => c z * ⟪V z, ∑ i, (j i : ℝ) • B i z⟫
    let x₀ := fun t : ℝ => t ^ 2
    let s₀ := fun t => 1 - x₀ t
    let q₀ := fun t => x₀ t - 1 / 7
    let Pq₀ := fun t => m + (21 / 8 * q₀ t) • b
    let W₀ := fun t => (30.15375 - 3.2385 * s₀ t - 0.14025 * (s₀ t) ^ 2) •
      (s₀ t • m + (1 - 1.25 * s₀ t) • b)
    let E₀ := fun t => (2 : ℝ) • W₀ t + (62.4 : ℝ) • Pq₀ t +
      (45 * (-1 + 9.4 * x₀ t - 7.2 * x₀ t ^ 2)) • b
    let M₀ := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L₀ := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d₀ := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let P₀ := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J₀ := fun t => E₀ t - (10 : ℝ) • d₀ t + P₀ t - M₀ t • j + L₀ t • j
    let A := fun z => ⟪sphereMul 5 (J₀ z) (harmonicProj 5 0 (fun η : 𝕋 => y z η)), V z⟫
    let D := fun z => ∑ i : Fin 6, (j i : ℝ) • harmonicProj 5 1 (fun η : 𝕋 => p z η i)
    ∀ᵐ z ∂ν, T z + U z = A z + c z * ⟪V z, D z⟫ + 2 * r z * d z * ⟪X j, V z⟫ := by
  intro v G n ν r h K Λ w d j J X u₀ y V y₀ p B c T U x₀ s₀ q₀ Pq₀ W₀ E₀ M₀ L₀ d₀ P₀ J₀ A D
  obtain ⟨hy, hp⟩ := self_aw_coordinates hu e f
  filter_upwards [(self_angular_poles n (e.norm_eq_one _)).1] with z hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
  have hJ : J₀ z = J z := self_wj_expansion m b z hz'
  have cy : Continuous (fun η : 𝕋 => y z η) := self_aw_slice hy hz'
  have cp : Continuous (fun η : 𝕋 => p z η) := self_aw_slice hp hz'
  unfold A
  rw [hJ]
  exact self_wz_raw _ cp _ cy j (J z) (c z) (2 * r z * d z)

end HarmonicMap
