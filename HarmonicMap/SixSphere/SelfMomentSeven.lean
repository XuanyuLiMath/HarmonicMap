module

public import HarmonicMap.SixSphere.SelfMomentSevenAxes
public import HarmonicMap.SixSphere.SelfMomentSevenMean
public import HarmonicMap.SixSphere.SelfMomentSevenLinear
public import HarmonicMap.SixSphere.SelfMomentSevenCubic
public import HarmonicMap.SixSphere.SelfMomentSevenCollect
import HarmonicMap.Sphere.ProjectionParity
import Mathlib.Tactic.Ring

/-!
# The leading terms in the rescaled moment identity

III.3E.4, `main.tex` lines 13309–13339. Compute the three edges
with the same singular frame, including the factor on the even
argument of each edge.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Formula (M.7) for the actual first two projections and the two cubic centers. -/
theorem self_moment_seven {u : 𝔼 → 𝔼} (hu₀ : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (t d b B : Fin 6 → ℝ) (o D β : ℝ) (Z : Fin 7 → 𝓛) (U F : Fin 6 → 𝓛)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hF : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hf : ∀ i j, ⟪U j, F i⟫ = 0) (hB : ∑ i, B i = 0) :
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M := fun i : Fin 6 => α i.castSucc - ρ
    let a := fun i : Fin 6 => β * ⟪sphereAverage u, f i.castSucc⟫
    let w := fun i => β * b i
    let c := 7 * Real.sqrt (32 / 2079) / 16
    (-(β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
      selfMomentPair e 8 0 t d Z (J 1) + selfMomentPair e (-10) 9 t d Z C)) =
      ∑ i, (ρ * t i * (22 * a i / 7 + 4 * w i / 7) -
        2 * t i * M i * a i + d i * (ρ + M i) * a i +
        c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * w i)) := by
  intro J C ρ M a w c
  obtain ⟨L, hL, hl, hll, hv⟩ := self_moment_seven_axes hu₀ hA
  let q := fun r => ⟪sphereAverage u, f r⟫
  have hq (i) : ⇑(J 0 i) =ᵐ[μ] fun _ => q i := by
    unfold J q
    rw [harmonicProj_inner_const 0 hu₀.contDiffOn]
    filter_upwards [eta_ae (u := u) 0 (f i), harmonicPart_zero hu₀] with ξ h₁ h₂
    rw [h₁, h₂]
  have hC (j : Fin 6) : C j.castSucc = ((o + B j) / Real.sqrt 6) • U j + D⁻¹ • F j := by
    simp only [C, Fin.lastCases_castSucc]
  have h₁ := self_moment_seven_mean e t d q α (J 0) (J 1) L hq hl hll hv
  have h₂ := self_moment_seven_linear e t d b α Z (J 1) L U hZ hz hL hl hll hv hU hu
  have h₃ := self_moment_seven_cubic e t d b B o D Z C L U F hZ hz hL hl hC hU hu ho hF hf
  have h := self_moment_seven_collect (fun i : Fin 6 => α i.castSucc)
    (fun i : Fin 6 => q i.castSucc) b B t d o c hB
  rw [h₁, h₂, h₃, ← mul_neg, h, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [a, w, ρ, M, q]
  ring

end HarmonicMap
