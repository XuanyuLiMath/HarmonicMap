module

public import HarmonicMap.SixSphere.SelfMomentWeakApplied
public import HarmonicMap.SixSphere.SelfMomentPairTail
public import HarmonicMap.SixSphere.SelfMomentPairEven
public import HarmonicMap.SixSphere.SelfMomentPairCenter
public import HarmonicMap.SixSphere.SelfMomentPairCollect
import HarmonicMap.SixSphere.SelfMomentFourProfile

/-!
# Three remaining strong degrees

III.3E.5–6, `main.tex` lines 13404–13455. Use the weak reserve
and discard the even angular degrees of the strong cubic. The
remaining translated cubic is the reflection-even component of
the strong rows minus the full center C from (M.4).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Restrict the signed comparison to the strong reflection-even components. -/
theorem self_moment_pair_retain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (U F : Fin 6 → 𝓛) (o D : ℝ) (B : Fin 6 → ℝ)
    (h₃ : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hU : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hf : ∀ i, T (F i) = F i)
    (b v : Fin 6 → ℝ) (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {β m : ℝ} (hβ : 0 ≤ β) (hβ' : β ^ 2 ≤ 1) (hm₀ : 0 ≤ m) (hm' : m ≤ 0.232)
    (S Y R : ℝ) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let r := Fin.last 6
    let E := fun j => selfStrongTarget (selfRadialEven T (J j))
    let n := degreeMass u
    let V := selfWeakTarget (selfRadialEven T (J 2))
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e r⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b₁ := fun i => ⟪b₀, f i⟫
    let W := fun i : Fin 6 => J 3 i.castSucc - ((o + B i) / Real.sqrt 6) • U i - D⁻¹ • F i
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    2 * selfEvenAngularMass e V + 0.038 * (∑ i, selfWeakMoment b₁ i ^ 2) ≤ Y →
    β ^ 2 * (selfMomentTail m n + 6.72 * selfOddMass (selfRadialOdd T (J 2)) + (S + Y)) +
      (10 * (∑ i, ‖W i‖ ^ 2) + 6 * (1 - m) * ‖J 3 r‖ ^ 2 +
        18.8 * n 5 + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7))) ≤ R →
    β ^ 2 * S + 10 * selfOddMass (E 3 - C) + (16.1 + 6 * m) * (β ^ 2 * selfOddMass (E 4)) -
      β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
        selfMomentPair e 8 0 t d (E 2) (J 1) + selfMomentPair e (-10) 9 t d (E 2) (E 3) +
        selfMomentPair e 12 20 t d (E 4) (E 3)) ≤ R + 0.023 * α r ^ 2 := by
  intro t d J r E n V b₀ b₁ W C hS hc
  have hJ (k i) : J k i ∈ sphericalHarmonic 6 k := harmonicProj_mem _ _ _
  have hO (k) := (self_moment_pair_degree e hT h₀ hm (hJ k)).2.1
  have he := self_moment_pair_even e b v hn hβ hm₀ (hO 2) (hO 3) (hO 4)
  have ht := self_moment_pair_tail hu hharm hA hT h₀ hm b v m hβ hβ' hn
  have hw := self_moment_weak_applied hu hA hs hT h₀ hm U hU ho b v hn hβ hm₀ hm' Y hS
  have hC : (∑ i, ‖W i‖ ^ 2) =
      selfOddMass (E 3 - C) + selfOddMass (selfStrongTarget (selfRadialOdd T (J 3))) :=
    self_moment_pair_center T (J 3) U F o D B (self_moment_four_profile e hT h₀ hm h₃ hU) hf
  rw [self_moment_pair_mass (selfRadialOdd T (J 2)), hC] at hc
  exact self_moment_pair_collect hc ht he hw

end HarmonicMap
