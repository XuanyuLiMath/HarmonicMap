module

public import HarmonicMap.SixSphere.SelfMomentFourRetain

/-!
# Comparison with the translated odd cost

III.3E.3, `main.tex` lines 13247–13280. Include the common even
cost and express the tail in terms of the original degree masses.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Reassemble the odd terms using the norm identity of the translated cubic. -/
theorem self_moment_centered_cost (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : ℕ → Fin 7 → 𝓛)
    (n : ℕ → ℝ) (hn : ∀ i, selfOddMass (V i) = n (2 * i + 3))
    {m D A B N Z w Rₑ K : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232) (hD : 10 ≤ D) :
    let H := fun P : ℕ → Fin 7 → 𝓛 =>
      Summable (fun i => selfOddMass (P i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (P i))
    let W := fun i => selfWeakTarget (V i)
    let E := fun i => selfRadialEven T (selfStrongTarget (V i))
    let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
    let φ := V 0 (Fin.last 6)
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    let q := (2 : ℝ)⁻¹ • (φ - T φ)
    let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - m) * ‖q‖ ^ 2 + 6 * m * Z
    let L := fun P : ℕ → Fin 7 → 𝓛 =>
      ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (P (i + 2))
    let R := fun P : ℕ → Fin 7 → 𝓛 =>
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (P (i + 2))
    H E → H O → H W →
    w = A + B + selfOddMass (O 0) →
    Rₑ + (11.68 * A + D * B + 18.8 * (selfOddMass (E 1) - N) + 30 * N + 0.60 * L E) +
      (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) + R O) +
      (Rw + 0.671 * (34 * selfOddMass (W 1) + R W)) ≤ K →
    0 ≤ A → 0 ≤ B → 0 ≤ N → 0 ≤ Z →
    Rₑ + (10 * w + 6 * (1 - m) * ‖φ‖ ^ 2 +
      18.8 * n 5 + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7))) ≤ K := by
  intro H W E O φ p q Rw L R hE hO hW hw hK ha hb hN hz
  have h₁ : selfOddMass (V 1) = n 5 := hn 1
  have h₂ : L V = ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7) := by
    refine tsum_congr fun i => ?_
    exact congrArg (sphericalEigenvalue 6 (2 * i + 7) * ·) (hn (i + 2))
  rw [hw, ← h₁, ← h₂]
  rw [add_assoc Rₑ, add_assoc Rₑ] at hK
  exact (add_le_add le_rfl (self_moment_four_retain T V hm hm' hD ha hb hN hz hE hO hW)).trans hK

end HarmonicMap
