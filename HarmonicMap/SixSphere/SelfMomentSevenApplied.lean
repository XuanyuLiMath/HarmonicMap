module

public import HarmonicMap.SixSphere.SelfMomentSeven
public import HarmonicMap.SixSphere.SelfMomentSevenZonal
public import HarmonicMap.SixSphere.SelfMomentTwoSplit
public import HarmonicMap.SixSphere.SelfEvenMoment
import HarmonicMap.SixSphere.SelfEvenEntryFlip

/-!
# Leading moment terms for the strong block of a smooth link

III.3E.4, `main.tex` lines 13309–13339. Derive the zonal input
from the signed cost itself. The two directions use the contracted
moments, and the parity sum has a single factor β.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The angular quadratic, signed cost and (M.7) with the prescribed directions. -/
theorem self_moment_seven_applied {u : 𝔼 → 𝔼} (hu₀ : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (B : Fin 6 → ℝ) (o D β : ℝ) (U F : Fin 6 → 𝓛)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hF : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hf : ∀ i j, ⟪U j, F i⟫ = 0) (hB : ∑ i, B i = 0) :
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let E := selfRadialEven T (J 2)
    let V := selfStrongTarget E
    let u₀ := selfStrongTarget (J 0)
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let a₀ := fun r => ⟪sphereAverage u, f r⟫
    let b₁ := fun r => ⟪b₀, f r⟫
    let b := fun i : Fin 6 => b₁ i.castSucc
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M := fun i : Fin 6 => α i.castSucc - ρ
    let a := fun i : Fin 6 => β * ⟪sphereAverage u, f i.castSucc⟫
    let w := fun i => β * b i
    let c := 7 * Real.sqrt (32 / 2079) / 16
    let v := fun i => a i + 0.2 * w i
    let t := fun i => 0.6 * w i + 8 * v i
    let d := fun i => -0.5 * w i
    ∃ G : Fin 7 → 𝓛, (∀ r, G r ∈ sphericalHarmonic 6 2) ∧
      (∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) ∧
      (∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc = selfEvenCore e V r i j) ∧
      (∀ r, ⇑(V r - G r) =ᵐ[sphereMeasure 𝔼] fun ξ =>
        21 / 8 * selfStrongMoment b₁ r * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)) ∧
      (∀ r, selfStrongMoment b₁ r = 0 → V r - G r = 0) ∧
      selfOddMass G = selfEvenAngularMass e V ∧
      let Z := V - G
      (-(β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
        selfMomentPair e 8 0 t d Z (J 1) + selfMomentPair e (-10) 9 t d Z C)) =
        ∑ i, (ρ * t i * (22 * a i / 7 + 4 * w i / 7) -
          2 * t i * M i * a i + d i * (ρ + M i) * a i +
          c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * w i)) ∧
      let ℓ := x (Fin.last 6)
      let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
      let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
      let R := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) u₀
      let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
      let X := Real.sqrt (∑ r, selfStrongMoment b₁ r ^ 2)
      let Q := Real.sqrt (selfOddMass G)
      let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 +
        (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, selfStrongMoment a₀ r ^ 2) -
          23 / 14 * (∑ r, selfStrongMoment a₀ r * selfStrongMoment b₁ r)
      selfMomentCost e x u₀ V (selfStrongMoment a₀) (selfStrongMoment b₁) =
        P + (23.4 - 51.1 * m) * Q ^ 2 - 5.9 * m * X * Q -
        2 * (∑ r, ⟪R r, G r⟫) := by
  intro J E V u₀ b₀ a₀ b₁ b C ρ M a w c v t d
  have hJ (r) : J 2 r ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
  obtain ⟨-, he, -, he', -⟩ := self_even_radial e hT h₀ hm hJ
  have hz (r) := self_even_entry_even e hT h₀ hm (he r) (he' r)
  have h := self_even_moment hu₀ e f hT h₀ hm
  obtain ⟨ha, hb, -⟩ := self_even_moment_split e (J 0) E a₀ b₁
    (fun r => (h r).1) (fun r => (h r).2)
  have hV := (self_even_target_mem 2 E he).1
  have hV' := (self_even_target_support e E hz).1
  obtain ⟨G, hg, hd, hG, hZ, h₀', hn, hcost⟩ :=
    self_moment_seven_zonal e V hV hV' hs u₀ _ _ ha hb
  refine ⟨G, hg, hd, hG, hZ, h₀', hn, ?_, hcost⟩
  refine self_moment_seven hu₀ hA t d b B o D β (V - G) U F ?_ ?_ hU hu ho hF hf hB
  · intro j
    simpa only [Pi.sub_apply, selfStrongMoment, Fin.castSucc_ne_last, ite_false, b]
      using hZ j.castSucc
  · exact h₀' _ (by simp [selfStrongMoment])

end HarmonicMap
