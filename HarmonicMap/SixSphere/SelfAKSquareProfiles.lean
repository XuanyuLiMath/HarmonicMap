module

public import HarmonicMap.Defs.SelfAKSquare
public import HarmonicMap.Defs.SelfAngularL2
public import HarmonicMap.SixSphere.SelfAKLowerProfile
public import HarmonicMap.SixSphere.SelfAKEvenSquare
import Mathlib.Tactic.Choose

/-!
# Continuous matrices for the two shifted cubics

III.5A.1 of `main.tex`. The orthogonal projections are uniquely determined by tested
pairings. Use the same two matrices in the energy and both shifted terms.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- Lowering projections of the two cubic fields with a common height parameter. -/
theorem self_ak_square_profiles (v : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    {p : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (b : ℝ → 𝔽 → 𝔽) (hb : ∀ z ∈ Icc (-1 : ℝ) 1, Continuous (fun η : 𝕋 => b z η))
    (cb : IsAngularL2Family (fun z η => b z η))
    (S N : ℝ → 𝕄) (h t : ℝ → ℝ)
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1))
    (hs : ∀ z ∈ Icc (-1) 1, (S z)ᵀ = S z)
    (hs₀ : ∀ z ∈ Icc (-1) 1, (S z).trace = 0)
    (hn : ∀ z ∈ Icc (-1) 1, (N z)ᵀ = -N z)
    (ht : ∀ z ∈ Icc (-1) 1, 0 ≤ t z ∧ t z ≤ 26.775) :
    let T := (54 : ℝ) • v
    let A := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let W := fun z => T - (t z / 2) • S z
    let J := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (A z) η, selfAKLinear (A z) η⟫ ∂σ
    let a := Real.sqrt 3 * (1 / 2)
    let B := fun z => degreePart 5 3 (b z)
    let P := fun z => selfAKProduct T (A z)
    ∃ X Y : ℝ → 𝕄, ContinuousOn X (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      ∀ z ∈ Icc (-1) 1, (X z)ᵀ = X z ∧ (X z).trace = 0 ∧ (Y z)ᵀ = Y z ∧ (Y z).trace = 0 ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪B z η - selfAKLower (X z) η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪P z η - selfAKLower (Y z) η, selfAKLower U η⟫ ∂σ) = 0) ∧
      selfAKEvenTerms v (S z) (N z) (h z) p (t z) +
        (selfAKLowerSquare (X z) (Y z) (W z) a + selfAKComplementSquare (B z) (P z) (X z) (Y z)) +
        ‖Y z‖ ^ 2 / 300 ≤ 54 * ‖v‖ ^ 2 + J z + selfAKCubicEnergy (B z) (P z) (X z) (W z) a := by
  intro T A W J a B P
  have hex (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : ∃ X Y : 𝕄,
      Xᵀ = X ∧ X.trace = 0 ∧ Yᵀ = Y ∧ Y.trace = 0 ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪B z η - selfAKLower X η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪P z η - selfAKLower Y η, selfAKLower U η⟫ ∂σ) = 0) ∧
      selfAKEvenTerms v (S z) (N z) (h z) p (t z) +
        (selfAKLowerSquare X Y (W z) a + selfAKComplementSquare (B z) (P z) X Y) +
        ‖Y‖ ^ 2 / 300 ≤ 54 * ‖v‖ ^ 2 + J z + selfAKCubicEnergy (B z) (P z) X (W z) a := by
    obtain ⟨X, Y, hx, hx₀, hy, hy₀, -, -, hB, hP, -, -, -, -, -, he⟩ :=
      self_ak_even_square (b z) (hb z hz) v (S z) (N z) hv hv₀ (hs z hz) (hs₀ z hz)
        (hn z hz) hk (ht z hz).1 (ht z hz).2 (h z)
    exact ⟨X, Y, hx, hx₀, hy, hy₀, hB, hP, he⟩
  choose! X Y hxy using hex
  have cA : ContinuousOn A (Icc (-1) 1) :=
    (cS.add cN).sub ((ch.div_const _).smul continuousOn_const)
  let F := fun z (w : 𝔽) => selfAKTheta T w • selfAKLinear (A z) w
  have hF (z : ℝ) (_ : z ∈ Icc (-1 : ℝ) 1) : Continuous (fun η : 𝕋 => F z η) :=
    (self_ak_product_field T (A z)).comp continuous_subtype_val
  refine ⟨X, Y, ?_, ?_, hxy⟩
  · exact self_ak_lower_profile hb (self_angular_l2_projection (F := b) cb 3).1
      (fun z hz => (hxy z hz).1) (fun z hz => (hxy z hz).2.1)
      (fun z hz => (hxy z hz).2.2.2.2.1)
  · exact self_ak_lower_profile (F := F) hF (self_angular_l2_product T cA).1
      (fun z hz => (hxy z hz).2.2.1) (fun z hz => (hxy z hz).2.2.2.1)
      (fun z hz => (hxy z hz).2.2.2.2.2.1)

end HarmonicMap
