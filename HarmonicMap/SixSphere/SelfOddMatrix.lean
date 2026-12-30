module

public import HarmonicMap.SixSphere.SelfOddBlock
public import HarmonicMap.SixSphere.SelfOddCross
public import HarmonicMap.SixSphere.SelfOddScalar
public import HarmonicMap.SixSphere.SelfOddSlice
public import HarmonicMap.SixSphere.SelfOddVanish

/-!
# Cubics odd in the last coordinate

III.3B.1, `main.tex` lines 12163–12193. The trace split of the
lowered cubic gives the two masses for the first matrix of (3B.1).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

local notation "L" => Fin.last 6

private theorem odd_matrix_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Fin 7 → Fin 7 → Fin 7 → E)
    (hs : ∀ i j k, F i j k = F j i k) (ht : ∀ i j k, F i j k = F i k j)
    (htr : ∀ i, ∑ j, F i j j = 0)
    (h₁ : ∀ i j k : Fin 6, F i.castSucc j.castSucc k.castSucc = 0)
    (h₂ : ∀ i : Fin 6, F i.castSucc L L = 0)
    (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) {m U q : ℝ}
    (hm : 0 ≤ m) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    (hu : (∑ i, ∑ j, ∑ k, ‖F i j k‖ ^ 2) = 2 / 231 * U)
    (hq : 13 * (2 / 231 * q) = 6 * (∑ i, selfREWeight δ i * (∑ j, ∑ k, ‖F i j k‖ ^ 2))) :
    let A := fun i j : Fin 6 => F i.castSucc j.castSucc L
    let z := F L L L
    let B := fun i j => A i j + (if i = j then (6 : ℝ)⁻¹ • z else 0)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a ^ 2 = 231 / 2 * (3 / 2 * ‖z‖ ^ 2) ∧
      b ^ 2 = 231 / 2 * (3 * (∑ i, ∑ j, ‖B i j‖ ^ 2)) ∧ U = a ^ 2 + b ^ 2 ∧
      q ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 := by
  let S := fun i => ∑ j, ∑ k, ‖F i j k‖ ^ 2
  intro A z B
  obtain ⟨h, hl, he⟩ := self_odd_block F hs ht htr h₁ h₂ δ hd
  obtain ⟨hwa, hwb⟩ := self_odd_cross B z δ hδ hm hb
  have hn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine self_odd_scalar_data hm hn (sq_nonneg ‖z‖) hwa hwb (hu.symm.trans h) ?_
  refine hq.trans (congrArg (6 * ·) ((self_odd_weights S δ).trans ?_))
  exact congrArg₂ (· - ·)
    (congrArg (11.5 * ·) (congrArg₂ (· - ·) hl (congrArg (· / 7) h)))
    (congrArg (18 * ·) he)

/-- **(3B.1)** with both squared masses in terms of the lowered cubic. -/
theorem self_odd_matrix_data (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = -φ)
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm : 0 ≤ m) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    let A := fun i j : Fin 6 => F i.castSucc j.castSucc L
    let z := F L L L
    let B := fun i j => A i j + (if i = j then (6 : ℝ)⁻¹ • z else 0)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a ^ 2 = 231 / 2 * (3 / 2 * ‖z‖ ^ 2) ∧
      b ^ 2 = 231 / 2 * (3 * (∑ i, ∑ j, ‖B i j‖ ^ 2)) ∧ ‖φ‖ ^ 2 = a ^ 2 + b ^ 2 ∧
      ⟪Q φ, φ⟫ ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 := by
  intro Q
  let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
  obtain ⟨h₁, h₂⟩ := self_odd_vanish e h₀ hd ho
  obtain ⟨hu, hq⟩ := self_odd_slice e hφ (self_re_weight e hs).1
  obtain ⟨h, ht, htr⟩ := self_odd_symmetry e hφ
  exact odd_matrix_aux F h ht htr h₁ h₂ δ hs hm hδ hb hu hq

/-- **(3B.1)** on a cubic with even angular parity. -/
theorem self_odd_matrix (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = -φ)
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm : 0 ≤ m) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ‖φ‖ ^ 2 = a ^ 2 + b ^ 2 ∧
      ⟪Q φ, φ⟫ ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 := by
  obtain ⟨a, b, ha, hb', -, -, hu, he⟩ := self_odd_matrix_data e h₀ hd hφ ho hs hm hδ hb
  exact ⟨a, b, ha, hb', hu, he⟩

end HarmonicMap
