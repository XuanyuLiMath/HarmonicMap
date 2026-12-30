module

public import HarmonicMap.SixSphere.SelfOddMatrix
import HarmonicMap.SixSphere.SelfOddEvenBlock
import HarmonicMap.SixSphere.SelfOddEvenCross
import HarmonicMap.SixSphere.SelfOddEvenScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cubics even in the last coordinate

III.3B.1, `main.tex` lines 12163–12199. In the second matrix of (3B.1)
the two masses come from the trace and trace-free parts of the strong
cubic. Keeping the signed trace pairing gives the more precise
degree-one diagonal used in (RE6).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "L" => Fin.last 6

private theorem odd_even_lower {δ : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) (f : Fin 6 → ℝ) (hf : ∀ i, 0 ≤ f i) :
    -(2.416 * m) * (∑ i, f i) ≤ ∑ i, δ i * f i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hf i)
  have h : δ i ^ 2 ≤ (2.416 * m) ^ 2 := by linarith only [hb i, sq_nonneg m]
  exact (abs_le_of_sq_le_sq' h (by positivity)).1

private theorem odd_even_matrix_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Fin 7 → Fin 7 → Fin 7 → E)
    (hs : ∀ i j k, F i j k = F j i k) (ht : ∀ i j k, F i j k = F i k j)
    (htr : ∀ i, ∑ j, F i j j = 0)
    (h₁ : ∀ i j : Fin 6, F i.castSucc j.castSucc L = 0)
    (h₂ : F L L L = 0) (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) {m U q : ℝ}
    (hm : 0 ≤ m) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    (hu : (∑ i, ∑ j, ∑ k, ‖F i j k‖ ^ 2) = 2 / 231 * U)
    (hq : 13 * (2 / 231 * q) = 6 * (∑ i, selfREWeight δ i * (∑ j, ∑ k, ‖F i j k‖ ^ 2))) :
    let z := fun i : Fin 6 => F i.castSucc L L
    let R := ∑ i, δ i * ‖z i‖ ^ 2
    let a := Real.sqrt (231 / 2 * (27 / 8 * (∑ i, ‖z i‖ ^ 2)))
    let b := Real.sqrt (U - a ^ 2)
    U = a ^ 2 + b ^ 2 ∧
    q ≤ 2.39 * a ^ 2 - 38 / 13 * (231 / 2 * (27 / 8 * R)) +
      2 * 2.61 * m * a * b + (20.1 * m - 0.757) * b ^ 2 ∧
    q ≤ (2.39 + 7.07 * m) * a ^ 2 + 2 * 2.61 * m * a * b + (20.1 * m - 0.757) * b ^ 2 := by
  intro z R a b
  let S := fun i => ∑ j, ∑ k, ‖F i j k‖ ^ 2
  let A := fun i j k : Fin 6 => F i.castSucc j.castSucc k.castSucc
  let K := fun i j k : Fin 6 => (if i = j then z k else 0) +
    (if i = k then z j else 0) + (if j = k then z i else 0)
  let B := fun i j k => A i j k + (8 : ℝ)⁻¹ • K i j k
  let N := ∑ i, ∑ j, ∑ k, ‖B i j k‖ ^ 2
  let Z := ∑ i, ‖z i‖ ^ 2
  let d := ∑ i, δ i * (∑ j, ∑ k, ‖B i j k‖ ^ 2)
  let c := ∑ i, δ i * (∑ k, ⟪B i i k, z k⟫)
  obtain ⟨hsB, htB, htrB, h, hl, he⟩ := self_odd_even_block F hs ht htr h₁ h₂ δ hd
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hd' : -(2.416 * m) * N ≤ d :=
    odd_even_lower hm hb (fun i => ∑ j, ∑ k, ‖B i j k‖ ^ 2)
      (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hc : c ^ 2 ≤ N * (5.25 * m ^ 2 * Z) :=
    self_odd_even_cross B hsB htB htrB z δ hd hδ hb
  have hU : 2 / 231 * U = N + 27 / 8 * Z := hu.symm.trans h
  have hq' : 13 * (2 / 231 * q) =
      6 * (11.5 * (2 * Z - (N + 27 / 8 * Z) / 7) - 18 * (d - c / 2 + 19 / 16 * R)) := by
    refine hq.trans (congrArg (6 * ·) ((self_odd_weights S δ).trans ?_))
    exact congrArg₂ (· - ·)
      (congrArg (11.5 * ·) (congrArg₂ (· - ·) hl (congrArg (· / 7) h)))
      (congrArg (18 * ·) he)
  have ha : a ^ 2 = 231 / 2 * (27 / 8 * Z) := Real.sq_sqrt (by positivity)
  have hb' : b = Real.sqrt (231 / 2 * N) :=
    congrArg Real.sqrt (show U - a ^ 2 = 231 / 2 * N by linarith only [hU, ha])
  rw [hb']
  obtain ⟨hu', hsharp⟩ := self_odd_even_scalar hm hN hZ hd' hc hU hq'
  refine ⟨hu', hsharp, hsharp.trans ?_⟩
  have hR : -(2.416 * m) * Z ≤ R :=
    odd_even_lower hm hb (fun i => ‖z i‖ ^ 2) (fun _ => sq_nonneg _)
  have hdiag : 2.39 * a ^ 2 - 38 / 13 * (231 / 2 * (27 / 8 * R)) ≤
      (2.39 + 7.07 * m) * a ^ 2 := by
    rw [ha]
    linarith only [hR, mul_nonneg hm hZ]
  exact add_le_add (add_le_add hdiag le_rfl) le_rfl

/-- **(3B.1)** on a cubic with odd angular parity, including the signed diagonal. -/
theorem self_odd_even_matrix (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = φ)
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm : 0 ≤ m) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    let z := fun i : Fin 6 => F i.castSucc L L
    let R := ∑ i, δ i * ‖z i‖ ^ 2
    let a := Real.sqrt (231 / 2 * (27 / 8 * (∑ i, ‖z i‖ ^ 2)))
    let b := Real.sqrt (‖φ‖ ^ 2 - a ^ 2)
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    ‖φ‖ ^ 2 = a ^ 2 + b ^ 2 ∧
    ⟪Q φ, φ⟫ ≤ 2.39 * a ^ 2 - 38 / 13 * (231 / 2 * (27 / 8 * R)) +
      2 * 2.61 * m * a * b + (20.1 * m - 0.757) * b ^ 2 ∧
    ⟪Q φ, φ⟫ ≤ (2.39 + 7.07 * m) * a ^ 2 + 2 * 2.61 * m * a * b +
      (20.1 * m - 0.757) * b ^ 2 := by
  intro F z R a b Q
  obtain ⟨h₁, h₂⟩ := self_odd_vanish_even e h₀ hd ho
  obtain ⟨hu, hq⟩ := self_odd_slice e hφ (self_re_weight e hs).1
  obtain ⟨h, ht, htr⟩ := self_odd_symmetry e hφ
  exact odd_even_matrix_aux F h ht htr h₁ h₂ δ hs hm hδ hb hu hq

end HarmonicMap
