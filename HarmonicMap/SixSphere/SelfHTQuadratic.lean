module

public import HarmonicMap.SixSphere.SelfWJDecomposition
public import HarmonicMap.SixSphere.SelfHTLowPairs
public import HarmonicMap.SixSphere.SelfWJTail
import Mathlib.Tactic.Linarith

/-!
# The remaining quadratic multiplier in (AX5)

III.5B.1 of `main.tex`. Keep the constant to quadratic pairing, the
degree-one diagonal and its pairing with degree three. The latter
two enter (5A.1) and its cubic squares.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ht_remainder (y : 𝓛) (i : ℕ) (hi : i = 0 ∨ i = 2) :
    let X := fun k => (sphericalHarmonic 5 k).starProjection y
    (sphericalHarmonic 5 i).starProjection (y - X 0 - X 2) = 0 := by
  intro X
  have hp (k : ℕ) : (sphericalHarmonic 5 i).starProjection (X k) =
      if i = k then X i else 0 := by
    have hk : X k ∈ sphericalHarmonic 5 k := Submodule.starProjection_apply_mem _ _
    split
    · next h =>
        subst k
        exact Submodule.starProjection_eq_self_iff.mpr hk
    · next h =>
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        exact fun x hx => sphericalHarmonic_orthogonalFamily 5 h ⟨x, hx⟩ ⟨X k, hk⟩
  simp only [map_sub, hp]
  rcases hi with rfl | rfl <;> simp [X]

private theorem ht_zero_pair (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (y : 𝓛) :
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    D y y = D (y - X 0) (y - X 0) + 2 * D (X 0) (X 2) := by
  intro D X
  have hx (i) : X i ∈ sphericalHarmonic 5 i := Submodule.starProjection_apply_mem _ _
  have he (a b : 𝓛) : D a b = ⟪(self_multiplier_memLp T a).toLp _, b⟫ :=
    (inner_eq_integral_of_aeeq _ _ (self_multiplier_memLp T a).coeFn_toLp
      Filter.EventuallyEq.rfl).symm
  have h (a b c : 𝓛) : D a (b - c) = D a b - D a c := by
    rw [he, he, he, inner_sub_right]
  have h' (a b : 𝓛) : D a b = D b a := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => mul_right_comm _ _ _
  have h₀ : D (X 0) (X 0) = 0 := by
    apply abs_nonpos_iff.mp
    exact (self_multiplier_equal T hs ht hn 0 (hx 0) (hx 0)).trans (by simp)
  have hz : D (X 0) (y - X 0 - X 2) = 0 :=
    self_wj_band T 0 (hx 0) _ fun j hj => ht_remainder y j (by omega)
  rw [h, h, h₀] at hz
  rw [h, h' (y - X 0) y, h, h' (y - X 0) (X 0), h, h₀, h' y (X 0)]
  linarith only [hz]

/-- All angular pairings of the strong quadratic multiplier before scaling by r. -/
theorem self_ht_quadratic (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (y : 𝓛) :
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let R := y - X 0 - X 1 - X 2 - X 3
    k * (D (X 1) (X 1) + 2 * D (X 1) (X 3) + 2 * D (X 0) (X 2)) ≤
      k * D y y + 11.5 * p * ‖X 2‖ ^ 2 + 12.75 * p * ‖X 3‖ ^ 2 +
      100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 + Real.sqrt 20 * k * ‖R‖ ^ 2 := by
  intro D X R
  have hx (i) : X i ∈ sphericalHarmonic 5 i := Submodule.starProjection_apply_mem _ _
  have h₁ := self_ht_low_pairs T hs ht hn hk hk' hp hp' hx
  have h₂ : -D R R ≤ Real.sqrt 20 * ‖R‖ ^ 2 :=
    (neg_le_abs _).trans (self_wj_tail T hs ht hn R)
  have h₀ := ht_zero_pair T hs ht hn y
  have he := self_wj_decomposition T y
  dsimp only at h₀ h₁ he
  unfold D
  rw [h₀, he]
  unfold D at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hk]

end HarmonicMap
