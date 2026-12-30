module

public import HarmonicMap.SixSphere.SelfMomentSevenApplied
public import HarmonicMap.SixSphere.SelfMomentPairDegree
import HarmonicMap.SixSphere.SelfEvenMoment
import HarmonicMap.SixSphere.SelfMomentSevenAxes
import Mathlib.Tactic.Linarith
import HarmonicMap.SixSphere.SelfMomentElevenQuadratic
import HarmonicMap.SixSphere.SelfMomentTen
import HarmonicMap.SixSphere.SelfMomentThirteenScaled
import HarmonicMap.SixSphere.SelfRESpread
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strict strong comparison on the smooth link

III.3E.4–7, `main.tex` lines 13309–13605. Use the same
quadratic split in the signed leading identity and all three
linear charges. The four low pairings give a strict lower
bound that contradicts the retained upper estimate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The strong modes exceed the available cost including the weak charge. -/
theorem self_moment_ten_link {u : 𝔼 → 𝔼} (hu₀ : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (B : Fin 6 → ℝ) (o β : ℝ) (U F : Fin 6 → 𝓛)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hF : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hf : ∀ i j, ⟪U j, F i⟫ = 0) (hB : ∑ i, B i = 0)
    (hβ : 0 ≤ β) (hs₀ : 1 / 1.044 ≤ firstHarmonicMass u) (hs₁ : firstHarmonicMass u ≤ 1)
    (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6) :
    let ℓ := x (Fin.last 6)
    let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
    let D := 16.70 - 20.1 * m - 37.7 * m ^ 2
    let h := Real.sqrt (0.708 + 5.50 * m + 114.24 * m ^ 2) / D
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
    let v := fun i => a i + 0.2 * w i
    let t := fun i => 0.6 * w i + 8 * v i
    let d := fun i => -0.5 * w i
    let K := selfStrongTarget (selfRadialEven T (J 3))
    let N := selfStrongTarget (selfRadialEven T (J 4))
    let S := selfMomentCost e x u₀ V (selfStrongMoment a₀) (selfStrongMoment b₁)
    let N₀ := ∑ i, M i ^ 2
    m ≤ 0.232 → 10 < D →
    12 * (∑ i, w i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 →
    1.052 < ρ → ρ < 1.074 → 0.0965 < o → o < 0.107 →
    (∑ i, M i) = 0 → 1.86 ^ 2 * N₀ ≤ 7 * m ^ 2 → (∀ i, |M i| ≤ 1.30 * m) →
    (∑ i, (M i ^ 2 - N₀ / 6) ^ 2) ≤ (1.51 * m ^ 2) ^ 2 →
    (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * m ^ 2 →
    Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h →
    (∃ k : ℝ, 0.430 < k ∧ k < 0.455 ∧ (∑ i, (B i - k * M i) ^ 2) ≤ (0.80 * m ^ 2) ^ 2) →
    0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * m ^ 2 - 1.01 * ℓ) * m ^ 2 + 0.023 * ℓ <
      β ^ 2 * S + 10 * selfOddMass (K - C) + (16.1 + 6 * m) * (β ^ 2 * selfOddMass N) -
        β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
          selfMomentPair e 8 0 t d V (J 1) + selfMomentPair e (-10) 9 t d V K +
          selfMomentPair e 12 20 t d N K) := by
  intro ℓ m D h J E V u₀ b₀ a₀ b₁ b C ρ M a w v t d K N S N₀ hm' hd hn hρ hρ' ho₀ ho₁
    hM hN hM' hN' hB' hF' hk
  obtain ⟨k, hk₀, hk₁, hk⟩ := hk
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hd₀ : 0 < D := lt_trans (by norm_num) hd
  have hh : 0 ≤ h := div_nonneg (Real.sqrt_nonneg _) hd₀.le
  have ho' : 0 ≤ o := le_trans (by norm_num) ho₀.le
  have hm₂ : m ^ 2 = spread x - (1 - ℓ) ^ 2 / 6 := Real.sq_sqrt hv
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  obtain ⟨hδ, hδ₂, -⟩ := self_re_spread hs hl' (by
    rw [← hm₂]
    nlinarith only [hm₀, hm'])
  rw [← hm₂] at hδ₂
  have hα' (i : Fin 6) : α i.castSucc ^ 2 = firstHarmonicMass u * ((7 - ℓ) / 6 + δ i) := by
    unfold δ
    rw [hα]
    ring
  have hm₁ (j : ℕ) := (self_moment_pair_degree e hT h₀ hm
    (j := j) (V := J j) (fun _ => harmonicProj_mem _ _ _)).1
  obtain ⟨G, hG, hG₀, -, hZ, hZ₀, -, h₇, hS⟩ :=
    self_moment_seven_applied hu₀ hA hs hT h₀ hm B o D β U F hU hu ho hF hf hB
  obtain ⟨L, -, hL, -, hL'⟩ := self_moment_seven_axes hu₀ hA
  have hconst (r : Fin 6) : ⇑(u₀ r.castSucc) =ᵐ[μ] fun _ => a₀ r.castSucc := by
    simpa only [u₀, selfStrongTarget, Fin.castSucc_ne_last, ite_false]
      using (self_even_moment hu₀ e f hT h₀ hm r.castSucc).1
  let Z := V - G
  have hz : Z (Fin.last 6) = 0 := hZ₀ _ (by simp [selfStrongMoment])
  have hg : G (Fin.last 6) = 0 := by
    have h₁ := (sub_eq_zero.mp (show V (Fin.last 6) - G (Fin.last 6) = 0 from hz)).symm
    exact h₁.trans (by simp [V, selfStrongTarget])
  have hZ' (j : Fin 6) : ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) := by
    simpa only [Z, Pi.sub_apply, selfStrongMoment, Fin.castSucc_ne_last, ite_false, b]
      using hZ j.castSucc
  obtain ⟨hX, hlead⟩ := self_moment_thirteen_scaled a₀ b₁ β M B hβ hm₀ hm' hl hl'
    hρ hρ' ho₀ ho₁ hk₀ hk₁ hM' hk hn
  have hq := self_moment_eleven_quadratic e u₀ G (J 1) L (fun i => a₀ i.castSucc)
    (fun i => α i.castSucc) δ w v β hconst hL (fun i => hL' i.castSucc) hG hG₀ hg
    hs₀ hs₁ hρ.le hl hl' hm₀ hm' hδ hδ₂ hα' (fun _ => rfl)
    U F B hu hF hd₀ hh hF' hn (o := o) (by rw [abs_of_nonneg ho']; exact ho₁.le) hB hB'
    hM hN hN'
  have hc := self_moment_ten e b v G Z (J 1) K N hG (hm₁ 3) (hm₁ 4) hZ' hz
    hβ hm₀ hm' ho' ho₁.le U F B hU hu ho hF hf hB' S _ _ _ _ _ hd hF' hn hX hS h₇ hq
  rw [show G + Z = V by unfold Z; rw [add_comm, sub_add_cancel]] at hc
  exact hlead.trans_le hc

end HarmonicMap
