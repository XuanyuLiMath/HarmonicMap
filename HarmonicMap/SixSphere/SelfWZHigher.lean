module

public import HarmonicMap.SixSphere.SelfWZAngular
public import HarmonicMap.SixSphere.SelfWZCost
public import HarmonicMap.SixSphere.SelfWZSum
public import HarmonicMap.SixSphere.SelfWHHighTotal
public import HarmonicMap.SixSphere.SelfCylSeparate
public import HarmonicMap.SixSphere.SelfWDRadial
public import HarmonicMap.SixSphere.SelfWDFrame
public import HarmonicMap.SixSphere.SelfWJRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eliminating higher weak angular harmonics

III.4G.4 of `main.tex`. Apply Section 4E.1 and (WH12) in the same frame.
Use the higher rotations and the corresponding part of (RE11).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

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

/-- Higher weak terms with the actual angular profiles, before (4F.1). -/
theorem self_wz_higher {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i) (hl : d₀ (Fin.last 6) ^ 2 ≤ 0.10) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let α := d₀ (Fin.last 6)
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let R := selfWRSixR β Y
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let G₁ := fun z => selfWDHO (z ^ 2) s * ‖E z‖ ^ 2 + selfWDHE (z ^ 2) * ‖O z‖ ^ 2
    let V₁ := fun z => harmonicProj 5 1 (fun η : 𝕋 =>
      (⟪conformalField u n (G (r z • (η : 𝔽)) + z • n), f (Fin.last 6)⟫ : ℝ))
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let Cc := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let k := fun z => 2 * α * z * Cc z
    let T₁ := fun z => (Bc z + selfWRSigma / s₀ z) * ‖V₁ z‖ ^ 2 +
      (selfWRPotential z + 5 * (Ac z + selfWRSigma / s₀ z) - Wc z - 2.625 - 2.15) * ‖V z‖ ^ 2 +
      k z * ⟪E z, O z⟫
    let E₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let E₃ := fun z => harmonicProj 5 3 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₃ := fun z => harmonicProj 5 3 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let G₂ := fun z => (12 / r z ^ 2 - 11.26) * ‖E₂ z‖ ^ 2
    let G₃ := fun z => (8 / r z ^ 2 - 2) * ‖O₂ z‖ ^ 2
    let V₄ := fun z => ∑' i : ℕ, ‖harmonicProj 5 (i + 4) (fun η : 𝕋 => y z η)‖ ^ 2
    let H₄ := s * ((∫ z, G₂ z ∂ν) + ∫ z, G₃ z ∂ν) + 36 * s * (∫ z, ‖E₃ z‖ ^ 2 ∂ν) +
      14 * s * (∫ z, ‖O₃ z‖ ^ 2 ∂ν) + 34 * s * (∫ z, V₄ z ∂ν)
    let ξ₀ := fun z (η : 𝕋) => G (r z • (η : 𝔽)) + z • n
    let a' := f (Fin.last 6)
    let w₀ := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Dc := fun t (η : 𝕋) => (⟪conformalField u n (ξ₀ t η), a'⟫ : ℝ)
    let Gc := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let Hc := fun t (η : 𝕋) => gradNormSq (homExt w₀) (ξ₀ t η)
    let Mc := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Rc := fun z => ∫ η, Bc z * Dc z η ^ 2 + Ac z * Gc z η + selfWRSigma * Hc z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let Lc := fun z => selfWRForm z (∫ η, Dc z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let Pc := fun z => (Wc z + 2.625 + 2.15) * Mc z
    let Jc := fun z => k z * ((Mc z - Mc (-z)) / 4)
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
    let Y₁ := fun z => ∫ η : 𝕋, y z η ∂σ
    let C₁ := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y₁ z) ^ 2 ∂σ)
    let V₀ := fun i z => harmonicProj 5 i (fun η : 𝕋 => y z η)
    let Z₁ := fun z => 8.62 * p * r z * ‖V z‖ ^ 2
    let J₁ := fun z => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J z⟫ * y z η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J z) (V₀ 0 z), V z⟫
    let x := fun z : ℝ => z ^ 2
    let l := α ^ 2
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let A₂ := fun z => r z * ((qE z + 37 * p ^ 2) * ‖E₂ z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O₂ z‖ ^ 2)
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let Ah := fun n z => (selfModeU n)⁻¹ • Zh n n z
    let Th := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Zh n n z, V₀ (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Zh n (n + 2) z, V₀ (n + 1) z⟫
    let Mh := fun n z => ∑ i : Fin 6, ‖B n i z‖ ^ 2
    let Sh := fun z => 4.42 * r z * ‖Ah 2 z‖ ^ 2 + 5.6 * ‖Ah 3 z‖ ^ 2 +
      2 * Mh 2 z + 2 * Mh 3 z + 15.3 * (∑' i, Mh (i + 4) z)
    let c := fun z => 62.5 * (α * z - w z)
    let Jh := fun z => ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η : 𝕋 => p₀ z η i)
    let Kh := fun z => c z * (∫ η : 𝕋, (y z η - y₀ z) * ⟪p₀ z η, j⟫ ∂σ)
    let Th₀ := fun z => 2 * r z * (∑' n, Th n z) - 2 * r z * Th 0 z - 2 * r z * Th 1 z
    let Kh₀ := fun z => Kh z - c z * ⟪V₀ 1 z, Jh z⟫
    p ≤ 1 →
    (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    Integrable G₂ ν → Integrable G₃ ν →
    Integrable Th₀ ν ∧ Integrable Kh₀ ν ∧ Integrable Sh ν ∧
    (∫ z, T₁ z ∂ν) - (∫ z, Z₁ z ∂ν) - (∫ z, G₁ z ∂ν) - H₄ + (∫ z, A₂ z ∂ν) ≤
    (∫ z, Rc z ∂ν) - (∫ z, Lc z ∂ν) - (∫ z, Pc z ∂ν) + (∫ z, Jc z ∂ν) +
      (∫ z, C₁ z ∂ν) + (∫ z, Sh z ∂ν) + (∫ z, Th₀ z ∂ν) + (∫ z, Kh₀ z ∂ν) +
      ∫ z, J₁ z ∂ν := by
  intro M₀ ρ₀ S₀ p α n B₀ π₀ β Y m b v G ν r h K w j J u₀ y V E O y₀ s R p₀ B C G₁ V₁ s₀ Bc Ac
    Wc Cc k T₁ E₂ O₂ E₃ O₃ G₂ G₃ V₄ H₄ ξ₀ a' w₀ Dc Gc Hc Mc Rc Lc Pc Jc θ Y₁ C₁ V₀ Z₁ J₁ x l qE
    qO A₂ Zh Ah Th Mh Sh c Jh Kh Th₀ Kh₀ hp hb i₂ i₃
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp' : p ^ 2 ≤ 1 := by nlinarith only [hp, hp₀]
  have hs : 0 ≤ s := by unfold s; positivity
  have hf := self_wd_frame f B₀ (sphereAverage u) hb
  have hr : (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 + R ≤ 1 - 1.63 * α ^ 2 :=
    hf.trans (sub_le_sub (min_le_of_left_le (sub_le_self _ (by positivity))) le_rfl)
  obtain ⟨it, ik, is, -, iD, hh⟩ := self_wh_high_total hu e f b m β Y α hl hr
  obtain ⟨-, -, -, -, hd⟩ := self_wd_radial hu e f m b β Y α p hl hp' hf
  have ha := self_wz_angular hu hA β Y α hp iD
  have hc := (self_cyl_separate hu e f hs i₂ i₃).2.2
  have hw := (self_wz_cost hu e f d₀).2.2.2
  exact ⟨it, ik, is, self_wz_sum ha hh hd hw hc⟩

end HarmonicMap
