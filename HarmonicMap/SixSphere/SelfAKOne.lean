module

public import HarmonicMap.SixSphere.SelfAKIBPMatrix
public import HarmonicMap.SixSphere.SelfAKOddHeight
public import HarmonicMap.SixSphere.SelfAKCombine
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp

/-!
# The radially odd first mode

III.5A.2 of `main.tex`. Combine the exact angular comparison with integration by
parts in the two matrix profiles. The trace keeps its original derivative.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- (AK1) with the full weight B and the exact angular cost of the cubic shift.
S and N need only vanish at the equator. H is the unchanged derivative term's input. -/
theorem self_ak_one (a : 𝔼) (ha : ‖a‖ = 1) (u : Fin 6 → ℝ) (hu : (diagonal u).trace = 0)
    {S N DS DN : ℝ → 𝕄} {h H : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1))
    (cDS : ContinuousOn DS (Icc (-1) 1)) (cDN : ContinuousOn DN (Icc (-1) 1))
    (cH : ContinuousOn H (Icc (-1) 1))
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, (S z)ᵀ = S z)
    (hs₀ : ∀ z ∈ Icc (-1 : ℝ) 1, (S z).trace = 0)
    (hn : ∀ z ∈ Icc (-1 : ℝ) 1, (N z)ᵀ = -N z)
    (hsz : S 0 = 0) (hnz : N 0 = 0)
    (hdS : ∀ i j, ∀ z ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => S t i j) (DS z i j / (1 - z ^ 2)) z)
    (hdN : ∀ i j, ∀ z ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => N t i j) (DN z i j / (1 - z ^ 2)) z)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal u‖ ≤ 7.114 * p) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let F := fun z => B z * ‖DS z‖ ^ 2 + B z * ‖DN z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddRaw (diagonal u) (S z) (N z) (h z) z
    let G := fun z => B z * ‖DS z - selfAKShift z • S z‖ ^ 2 +
      B z * ‖DN z - selfAKShift z • N z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddBound p (S z) (N z) (h z) z
    Integrable G ρ ∧ Integrable F ρ ∧ (∫ z, G z ∂ρ) ≤ ∫ z, F z ∂ρ := by
  intro ρ B F G
  have c {A : ℝ → 𝕄} (hc : ContinuousOn A (Icc (-1) 1)) (i j : Fin 6) :
      ContinuousOn (fun z => A z i j) (Icc (-1) 1) :=
    (continuous_id.matrix_elem i j).comp_continuousOn hc
  have i₁ := self_ak_ibp_matrix a ha (c cS) (c cDS) hsz hdS
  have i₂ := self_ak_ibp_matrix a ha (c cN) (c cDN) hnz hdN
  obtain ⟨cA, cR⟩ := self_ak_odd_continuous u hu cS cN ch hs hs₀ hn p
  have cB : ContinuousOn B (Icc (-1) 1) := by unfold B; fun_prop
  exact self_ak_combine a ha
    (fun z => B z * ‖DS z‖ ^ 2) (fun z => selfAKGain z * ‖S z‖ ^ 2)
    (fun z => B z * ‖DS z - selfAKShift z • S z‖ ^ 2)
    (fun z => B z * ‖DN z‖ ^ 2) (fun z => selfAKGain z * ‖N z‖ ^ 2)
    (fun z => B z * ‖DN z - selfAKShift z • N z‖ ^ 2) (fun z => B z * H z ^ 2)
    _ _ i₁ i₂ (cB.mul (cH.pow 2)) cA cR fun z hz =>
      self_ak_odd_height u hu (S z) (N z) (hs z hz) (hs₀ z hz) (hn z hz) hp hp' hk hz (h z)

end HarmonicMap
