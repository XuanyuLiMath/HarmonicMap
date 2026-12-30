module

public import HarmonicMap.SixSphere.SelfG18Orthogonal
public import HarmonicMap.SixSphere.SelfG18Edge
public import HarmonicMap.SixSphere.SelfG18EdgeSupport
public import HarmonicMap.SixSphere.SelfG18Chord

/-!
# Raising the full mixed input

III.1.26, `main.tex` lines 10191–10209. The degree-four estimate
on each coordinate pair sums without cross terms. Express the
weight by the mixed slice mass, including zero components.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6


private theorem mixed_single (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {P : Fin 6 → 𝓛}
    (hs : ∀ i c d, ¬ ((c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc)) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (P i)) = 0) (i : Fin 6) :
    dirStep 6 0 (e k) (dirStep 6 1 (e i.castSucc) (∑ j, P j)) =
      dirStep 6 0 (e k) (dirStep 6 1 (e i.castSucc) (P i)) := by
  simp only [map_sum]
  refine sum_eq_single_of_mem i (mem_univ _) fun j _ hji => hs j _ _ ?_
  simp only [Fin.castSucc_ne_last i, false_and, or_false]
  simp [Ne.symm hji]

private theorem mixed_chord (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {P : Fin 6 → 𝓛} (hp : ∀ i, P i ∈ sphericalHarmonic 6 2)
    (hs : ∀ i c d, ¬ ((c = i.castSucc ∧ d = k) ∨ (c = k ∧ d = i.castSucc)) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (P i)) = 0)
    {ℓ : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) {r : Fin 6 → ℝ}
    (hr : ∀ i, |r i| ≤ 0.587)
    (c : Fin 7 → ℝ) (hc : ∑ i, c i = 0) (hc' : ∑ i, c i ^ 2 ≤ 1.638)
    (h₇ : c k = 1 - ℓ)
    (hd : ∀ i : Fin 6, c i.castSucc =
      -(1 - ℓ) / 6 - (1 + 12 * (9 / 22) * 0.30 / (2.16 + 21.182886)) * r i)
    (i : Fin 6)
    (h₀ : (sphericalHarmonic 6 0).starProjection
      (quadraticOp (fun a => sphereMul 6 (e a)) c (P i)) = 0) :
    ‖(sphericalHarmonic 6 4).starProjection
      (quadraticOp (fun a => sphereMul 6 (e a)) c (P i))‖ ^ 2 ≤
      (0.0472 + 0.0182 * (r i + 0.587)) *
        (63 * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i.castSucc) (∑ j, P j))‖ ^ 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := self_g_eighteen_edge_support e i (hp i) (hs i)
  have hmass : 63 * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i.castSucc) (∑ j, P j))‖ ^ 2 =
      ‖P i‖ ^ 2 := (congrArg (fun z : 𝓛 => 63 * ‖z‖ ^ 2) (mixed_single e hs i)).trans h₃
  have hbd : 2 * 1.638 / 143 + (16 / 143 - 8 / 121) * (c i.castSucc ^ 2 + c k ^ 2) / 2 +
      (8 / 143 - 8 / 121) * c i.castSucc * c k ≤ 0.0472 + 0.0182 * (r i + 0.587) := by
    rw [hd i, h₇]
    exact self_g_eighteen_chord hl hl' (abs_le.mp (hr i)).1 (abs_le.mp (hr i)).2
  exact ((self_g_eighteen_edge e i (hp i) h₁ h₂ c hc hc' h₀).trans
    (mul_le_mul_of_nonneg_right hbd (sq_nonneg _))).trans_eq
      (congrArg ((0.0472 + 0.0182 * (r i + 0.587)) * ·) hmass.symm)

/-- Squared raising norm bounded by the deviation chord times the slice masses. -/
theorem self_g_eighteen_raising (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ c d, (c = k ↔ d = k) → dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) = 0)
    {ℓ : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) {r : Fin 6 → ℝ}
    (hr : ∀ i, |r i| ≤ 0.587)
    (c : Fin 7 → ℝ) (hc : ∑ i, c i = 0) (hc' : ∑ i, c i ^ 2 ≤ 1.638)
    (h₇ : c k = 1 - ℓ)
    (hd : ∀ i : Fin 6, c i.castSucc =
      -(1 - ℓ) / 6 - (1 + 12 * (9 / 22) * 0.30 / (2.16 + 21.182886)) * r i) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let A := fun i : Fin 6 => 63 * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i.castSucc) φ)‖ ^ 2
    ‖(sphericalHarmonic 6 4).starProjection (Q φ)‖ ^ 2 ≤
      ∑ i, (0.0472 + 0.0182 * (r i + 0.587)) * A i := by
  intro Q A
  obtain ⟨P, hp, hs, hsum⟩ := self_g_eighteen_split e hφ hm
  obtain ⟨-, h₀, h4⟩ := self_g_eighteen_orthogonal hp hs c
  unfold A
  rw [← hsum, h4 4]
  exact sum_le_sum fun i _ => mixed_chord e hp hs hl hl' hr c hc hc' h₇ hd i (h₀ i)

end HarmonicMap
