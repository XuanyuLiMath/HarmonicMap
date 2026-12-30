module

public import HarmonicMap.SixSphere.SelfHTHighMass
public import HarmonicMap.SixSphere.SelfHTHighCurrent
public import HarmonicMap.SixSphere.SelfHTModeRotation
public import HarmonicMap.SixSphere.SelfHTHighSum
import Mathlib.Tactic.Ring

/-!
# The ordinary angular potential in (HT)

III.5B.2 of `main.tex`. Apply the spectral bounds to the smooth tail, including
the full cost of the quadratic multiplier on the high harmonics.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The angular form pays the multiplier and leaves the lowering reserve on degree four. -/
theorem self_ht_high {r K₀ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : K₀ ≤ 7.114)
    {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0) :
    let b := fun n k => harmonicProj 5 n (fun η => B η k)
    let L := (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (b 4 k)
    let Y := ∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    let R := ∫ η : 𝕋, ⟪B η, currentOperator B η⟫ ∂σ
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let K := 114.3 - 171.5 * r + 143 * s
    (K + 72.4 * s) * Y + (12 * lam * ‖L‖ ^ 2 + 100 * r * ∑ k, ‖b 4 k‖ ^ 2) +
      160 * r * (∑ k, ‖b 5 k‖ ^ 2) ≤
      A * (E - 5 * Y) + lam * (R - 5 * Y) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * Y := by
  intro b L Y E R s x k lam A D₀ K
  let c := fun n k => harmonicProj 5 n (fun η => currentOperator B η k)
  let P := fun n => ‖(selfModeU (n + 4))⁻¹ • ∑ k, degreeStep 5 (n + 5) k (b (n + 4) k)‖ ^ 2
  let Q := fun n => ‖(selfModeV (n + 4))⁻¹ • ∑ k, degreeStep 5 (n + 3) k (b (n + 4) k)‖ ^ 2
  let M := fun n => ∑ k, ‖b (n + 4) k‖ ^ 2
  let C := fun n => ∑ k, ⟪c (n + 4) k, b (n + 4) k⟫
  have hm (n) : 0 ≤ M n := sum_nonneg fun _ _ => sq_nonneg _
  have hpl (n) : P n + Q n ≤ M n := (self_ht_mode_rotation (n + 3) hB).1
  have hc (n : ℕ) : C n = M n + ((n : ℝ) + 7) * Q n - ((n : ℝ) + 5) * P n := by
    have h : C n = M n + (((n + 3 : ℕ) : ℝ) + 4) * Q n -
        (((n + 3 : ℕ) : ℝ) + 2) * P n := (self_ht_mode_rotation (n + 3) hB).2
    rw [h]
    push_cast
    ring
  obtain ⟨hM, hE⟩ := self_ht_high_mass hB hb
  exact self_ht_high_sum hr hr' hk hm hpl (fun _ => sq_nonneg _) hc hM
    (self_ht_high_current hB hb) hE

end HarmonicMap
