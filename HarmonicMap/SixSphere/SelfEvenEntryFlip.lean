module

public import HarmonicMap.SixSphere.SelfEvenEntry
public import HarmonicMap.SixSphere.SelfFrameReflection
import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reflection signs of quadratic entries

III.3C.3, `main.tex` lines 12528–12538. The last reflection negates
exactly the entries with one index on the last axis. Its odd and even
eigenspaces therefore occupy disjoint parts of the quadratic matrix.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem even_entry_factor (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) (c : ℝ)
    (h : dirStep 6 0 (e j) (dirStep 6 1 (e i) ψ) =
      c • dirStep 6 0 (e j) (dirStep 6 1 (e i) φ)) :
    selfEvenEntry e ψ i j = c * selfEvenEntry e φ i j := by
  let C := fun u => dirStep 6 0 (e j) (dirStep 6 1 (e i) u)
  have h₁ : ⇑(C φ) =ᵐ[μ] fun _ => selfEvenEntry e φ i j / Real.sqrt (63 / 2) :=
    (self_even_entry e hφ i j).1
  have h₂ : ⇑(c • C φ) =ᵐ[μ] fun _ => selfEvenEntry e ψ i j / Real.sqrt (63 / 2) := by
    unfold C
    rw [← h]
    exact (self_even_entry e hψ i j).1
  apply (div_left_inj₀ (by positivity : Real.sqrt (63 / 2) ≠ 0)).mp
  rw [mul_div_assoc]
  apply (Filter.eventually_const (f := ae μ)).mp
  filter_upwards [h₁, h₂, Lp.coeFn_smul c (C φ)] with ξ hφ' hψ' hc
  rw [← hψ', hc, Pi.smul_apply, smul_eq_mul, hφ']

variable (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
  (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
  (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
    (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
  {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)

include hT h₀ hm hφ

/-- The last reflection acts on a normalized entry by the product of the two signs. -/
theorem self_even_entry_flip (i j : Fin 7) :
    selfEvenEntry e (T φ) i j =
      (if i = Fin.last 6 ↔ j = Fin.last 6 then 1 else -1) * selfEvenEntry e φ i j := by
  have hd := self_flip_degree e hT h₀ hm
  refine even_entry_factor e hφ ((hd 2).1 φ hφ) i j _ ?_
  have hs := self_reflection_slice e (Fin.last 6) h₀ (fun l => (hd l).2.2) φ i j
  dsimp only at hs
  rw [hs]
  split <;> simp

/-- A reflection-odd quadratic has only mixed entries. -/
theorem self_even_entry_odd (ho : T φ = -φ) (i j : Fin 7)
    (hij : i = Fin.last 6 ↔ j = Fin.last 6) : selfEvenEntry e φ i j = 0 := by
  have h := self_even_entry_flip e hT h₀ hm hφ i j
  rw [ite_eq_left hij, one_mul] at h
  have hn := even_entry_factor e hφ ((self_flip_degree e hT h₀ hm 2).1 φ hφ) i j (-1)
    (by rw [ho, map_neg, map_neg, neg_one_smul])
  linarith only [h, hn]

/-- A reflection-even quadratic has zero mixed entries. -/
theorem self_even_entry_even (he : T φ = φ) (i j : Fin 7)
    (hij : ¬ (i = Fin.last 6 ↔ j = Fin.last 6)) : selfEvenEntry e φ i j = 0 := by
  have h := self_even_entry_flip e hT h₀ hm hφ i j
  rw [ite_eq_right hij, he] at h
  linarith only [h]

end HarmonicMap
