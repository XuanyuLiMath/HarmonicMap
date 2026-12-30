module

public import HarmonicMap.SixSphere.SelfRESix
public import HarmonicMap.SixSphere.SelfMomentFourComplete
public import HarmonicMap.SixSphere.SelfOddStrongTail
import Mathlib.Tactic.Linarith

/-!
# The retained strong cubic and all odd tails

III.3E.3, `main.tex` lines 13223–13258. Combine the displaced
angular-three square with (RE6) before the angular-one translation.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Stated once for its uses here and in `SelfRETwelve`. -/
theorem self_moment_four_collect_common {A B C D E L X Y : ℝ}
    (hc : A ≤ B - C) (hd : B + D + E ≤ X) (ht : X - C + L ≤ Y) :
    A + D + E + L ≤ Y := by linarith only [hc, hd, ht]

/-- The strengthened (RE12), with the angular-three square still present. -/
theorem self_moment_four_tail (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (horth : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (P : Fin 7 → 𝓛) (F : Fin 6 → 𝓛) (a : Fin 6 → ℝ) (c : ℝ)
    (V : ℕ → Fin 7 → 𝓛) (hV : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + 3))
    (hz : V 0 (Fin.last 6) = 0) (ho : ∀ i, T (V 0 i) = V 0 i)
    (hN : Summable (fun i => selfOddMass (V i)))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i)))
    (J : Submodule ℝ 𝓛) [J.HasOrthogonalProjection]
    (hJ : J ≤ sphericalHarmonic 6 5) (hL : ∀ ψ ∈ J, dirStep 6 4 (e (Fin.last 6)) ψ = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let k := (99 : ℝ) / 128
    let S := ∑ i, a i
    let t := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - t)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let Di := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let A := fun i j => ⟪U j, V 0 i⟫
    let R := fun i => V 0 i - ∑ j, A i j • U j
    let T₃ := fun i j : Fin 6 => A i.castSucc j - (if i = j then c * k * a i else 0)
    let C := (∑ i, ‖F i‖ ^ 2) / D +
      c ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
        k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
    let N := ∑ r, ‖J.starProjection (V 1 r)‖ ^ 2
    (∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i) →
    (∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i) →
    (∀ i j, ⟪U j, F i⟫ = 0) →
    11.68 * (∑ i, ∑ j, T₃ i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T₃ i i) - C +
      D * (∑ i : Fin 6, ‖R i.castSucc - D⁻¹ • F i‖ ^ 2) +
      18.8 * (selfOddMass (V 1) - N) + 30 * N +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (V (i + 2))) ≤
      selfOddCost e δ P V := by
  intro ℓ v δ k S t b η d D Di A R T₃ C N ha hp hF
  have hv₂ := hv.symm.trans_lt hv'
  have hm' : m ≤ 0.243 := le_of_sq_le_sq (by linarith only [hv₂]) (by norm_num)
  obtain ⟨h₁, h₂, -, ht, -⟩ := self_re_spread hs hl hv'
  rw [hv] at h₂
  have hc := self_moment_four_complete (V 0) P U F hz hm₀ hv₂ h₁ h₂ ha ht c k hp hF
  have hd := self_re_six e hT h₀ hm hs hl hv' hm₀ hv hU hu horth
    (V 0) (V 1) (hV 0) hz (hV 1) ho J hJ hL
  have hlb := self_odd_strong_tail e hs hl hv' hm₀ hm' hv P V hV hN hE
  dsimp only at hc hlb
  rw [← hv] at hc hlb
  exact self_moment_four_collect_common hc hd hlb

end HarmonicMap
