module

public import HarmonicMap.SixSphere.SelfG18MixedPair
public import HarmonicMap.SixSphere.SelfG18OtherPair
public import HarmonicMap.SixSphere.SelfG18Parity
public import HarmonicMap.SixSphere.SelfG18Skew

/-!
# Combining the two quadratic inputs

III.1.26, `main.tex` lines 10158–10240. The signed pairings add
before taking the absolute value of the skew term. Keep the
two savings from (EM2) and the mean on the mixed input.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6

private theorem adjacent_sum {ℓ H B N N₄ E E₄ M M₄ U V X Y Y₁ Y₂ F F₁ F₂ R R₁ R₂ : ℝ}
    (hB : 0 ≤ B) (hn : N = E + M) (hn' : N₄ = E₄ + M₄)
    (hx : X = U + V) (hr : R = R₁ + R₂) (hy : Y = Y₁ + Y₂) (hf : F = F₁ + F₂)
    (h₁ : (0.55 + 2.41 * ℓ) * E +
      (2.16 + 21.182886) * Y₁ + 0.893 * B * (22 / 18 * |F₁|) ≤
        (7.029 - 10 * H - 0.417) * E + 6.08 * U +
          0.061047 * (4 / 11) * (E - U) -
          0.30 * (13 / 44) * 10 * (4 / 11 * R₁) +
          (12 * H + 5.1) * E₄)
    (h₂ : (4.41 - 2.19 * B + 2.84 * ℓ) * M +
      (2.16 + 21.182886) * Y₂ + 0.893 * B * (22 / 18 * |F₂|) ≤
        (7.029 - 10 * H - 0.417) * M + 6.08 * V +
          0.061047 * (4 / 11) * (M - V) -
          0.30 * (13 / 44) * 10 * (4 / 11 * R₂) +
          (12 * H + 5.1) * M₄ + 0.200 * M + 1.2 * 0.672741 * V) :
    (0.55 + 2.41 * ℓ) * (N - M) + (4.41 - 2.19 * B + 2.84 * ℓ) * M +
      (2.16 + 21.182886) * Y + 0.893 * B * (22 / 18 * |F|) ≤
        (7.029 - 10 * H - 0.417) * N + 6.08 * X +
          0.061047 * (4 / 11) * (N - X) -
          0.30 * (13 / 44) * 10 * (4 / 11 * R) +
          (12 * H + 5.1) * N₄ + 0.200 * M + 1.2 * 0.672741 * V := by
  rw [hn, hn', hx, hr, hy, hf]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (abs_add_le F₁ F₂) hB]

/-- The comparison with both quadratic contributions retained. -/
theorem self_g_eighteen_adjacent (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if k = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x k ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x k) ^ 2 / 6)
    (hv' : spread x - (1 - x k) ^ 2 / 6 ≤ 0.059)
    {p q : Fin 7 → 𝓛} (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hq : ∀ a, q a ∈ sphericalHarmonic 6 4)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b i k = 0) {H : ℝ} (hH : 0.5166 ≤ H)
    {Z : ℝ} (hH' : H ≤ 0.572 - 0.096 * (0.388 - Z)) (hZ : Z ≤ 0.388)
    (he : ∀ i h l, h ≠ l → h ≠ k → l ≠ k →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135)) :
    let y := (7 - x k) / 6
    let r := fun i => if i = k then (0 : ℝ) else x i - y
    let κ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886 : ℝ)
    let z := fun i => x i + κ * r i
    let O := fun i => (2 : ℝ)⁻¹ • (p i - T (p i))
    let M := ∑ i, ‖O i‖ ^ 2
    let V := 9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (O a)‖ ^ 2
    let N := ∑ a, ‖p a‖ ^ 2
    let N₄ := ∑ a, ‖q a‖ ^ 2
    let W := fun w : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - z i)
    let B := Real.sqrt ((spread x - (1 - x k) ^ 2 / 6) / 0.059)
    let F := Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫
    (0.55 + 2.41 * x k) * (N - M) + (4.41 - 2.19 * B + 2.84 * x k) * M +
      (2.16 + 21.182886) * (∑ a, ⟪Q (p a), q a⟫) + 0.893 * B * (22 / 18 * |F|) ≤
        (7.029 - 10 * H - 0.417) * N + 6.08 * W x +
          0.061047 * (4 / 11) * (N - W x) -
          0.30 * (13 / 44) * 10 * (4 / 11 * W (fun i => -r i)) +
          (12 * H + 5.1) * N₄ + 0.200 * M + 1.2 * 0.672741 * V := by
  intro y r κ z O M V N N₄ W Q B F
  have ht := self_flip_degree e hT h₀ hm
  let E := fun φ => (2 : ℝ)⁻¹ • (φ + T φ)
  let D := fun φ => (2 : ℝ)⁻¹ • (φ - T φ)
  have hE (j) (φ : 𝓛) (hφ : φ ∈ sphericalHarmonic 6 j) : E φ ∈ sphericalHarmonic 6 j :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ ((ht j).1 _ hφ))
  have hD (j) (φ : 𝓛) (hφ : φ ∈ sphericalHarmonic 6 j) : D φ ∈ sphericalHarmonic 6 j :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hφ ((ht j).1 _ hφ))
  have h₁ := self_g_eighteen_other_pair e hx ha hs hX h₆ hl hd hv hv'
    (p := fun i => E (p i)) (q := fun i => E (q i))
    (fun a => hE 2 _ (hp a)) (fun a => hE 4 _ (hq a)) hb hb' hb₇ hH hH' hZ he
  have h₂ := self_g_eighteen_mixed_pair e hx ha hs hX h₆ hl hd hv hv'
    (p := O) (q := fun i => D (q i))
    (fun a => hD 2 _ (hp a)) (fun a => hD 4 _ (hq a)) hb hb' hb₇ hH
    (by linarith only [hH', hZ])
    (fun a => self_reflection_mixed e h₀ (fun j => (ht j).2.2) (p a))
  have hQ : ∀ φ, T (Q φ) = Q (T φ) := self_reflection_quadratic e k hm _
  have hF := self_g_eighteen_skew e T hm hb hb₇ p q
  have hW := self_g_eighteen_parity_weight e T (ht 1).2.2 p
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  exact adjacent_sum hB (self_g_eighteen_parity_mass T p) (self_g_eighteen_parity_mass T q)
    (hW x) (hW (fun i => -r i)) (self_g_eighteen_parity_pair T Q hQ p q) hF h₁ h₂

end HarmonicMap
