module

public import HarmonicMap.SixSphere.SelfModeOrthogonal
import Mathlib.Tactic.Positivity

/-!
# Orthogonal angular modes on the five-sphere

III.2C.1, `main.tex` lines 11214–11248. At vector degree i + 1
the scalar raising coordinate has degree i + 2 and the lowering
coordinate has degree i. The remaining component is tangential.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The three components with their normalized scalar coordinates and norm decomposition. -/
theorem self_mode_split (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 (i + 1)) :
    let p := ∑ a, degreeStep 5 (i + 2) a (b a)
    let q := ∑ a, degreeStep 5 i a (b a)
    let u := Real.sqrt (((i.succ : ℝ) + 1) / (2 * (i.succ : ℝ) + 6))
    let v := Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))
    let φ := u⁻¹ • p
    let ψ := v⁻¹ • q
    let A := fun a => u⁻¹ • degreeStep 5 (i + 1) a φ
    let L := fun a => v⁻¹ • degreeStep 5 (i + 1) a ψ
    let N := fun a => b a - (A a + L a)
    φ ∈ sphericalHarmonic 5 (i + 2) ∧ ψ ∈ sphericalHarmonic 5 i ∧
      u • φ = p ∧ v • ψ = q ∧
      (∀ a, A a ∈ sphericalHarmonic 5 (i + 1)) ∧
      (∀ a, L a ∈ sphericalHarmonic 5 (i + 1)) ∧
      (∀ a, N a ∈ sphericalHarmonic 5 (i + 1)) ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (A a)) = p ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (L a)) = q ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (N a)) = 0 ∧
      (∑ a, ⟪A a, L a⟫) = 0 ∧ (∑ a, ⟪A a, N a⟫) = 0 ∧ (∑ a, ⟪L a, N a⟫) = 0 ∧
      (∑ a, ‖A a‖ ^ 2) = ‖φ‖ ^ 2 ∧ (∑ a, ‖L a‖ ^ 2) = ‖ψ‖ ^ 2 ∧
      (∑ a, ‖b a‖ ^ 2) = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ a, ‖N a‖ ^ 2 := by
  intro p q u v φ ψ A L N
  have hu : 0 < ((i.succ : ℝ) + 1) / (2 * (i.succ : ℝ) + 6) := by positivity
  have hv : 0 < ((i : ℝ) + 4) / (2 * i + 4) := by positivity
  obtain ⟨hφ, hp, hA, h₁, hA'⟩ :=
    self_mode_project hu (fun _ hf => self_mode_raising (i + 1) hf) b
  obtain ⟨hψ, hq, hL, h₂, hL'⟩ :=
    self_mode_project hv (fun _ hf => self_mode_lowering i hf) b
  have hN (a : Fin 6) : N a ∈ sphericalHarmonic 5 (i + 1) :=
    Submodule.sub_mem _ (hb a) (Submodule.add_mem _ (hA a) (hL a))
  have h₃ : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (N a)) = 0 := by
    change (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (A a)) = p at h₁
    change (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (L a)) = q at h₂
    have he : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = p + q :=
      self_mode_neighbours i hb
    simp only [N, map_sub, map_add, sum_sub_distrib, sum_add_distrib, he, h₁, h₂, sub_self]
  have hal : (∑ a, ⟪A a, L a⟫) = 0 := by
    have ho := (sphere_harmonicLadder (d := 5)
      (e := EuclideanSpace.single (0 : Fin 6) 1) (by simp)).orthogonal
    have hq' : q ∈ sphericalHarmonic 5 i :=
      Submodule.sum_mem _ fun a _ => degreeStep_mem i a (b a)
    have he : ⟪φ, q⟫ = (0 : ℝ) := ho (i + 2) i (by omega) φ hφ q hq'
    have hl : ∀ a, L a ∈ sphericalHarmonic 5 (i + 1) := hL
    change (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (L a)) = q at h₂
    unfold A
    rw [self_mode_pair hl, h₂, he, mul_zero]
  have han : (∑ a, ⟪A a, N a⟫) = 0 := self_mode_tangent hN h₃ φ _
  have hln : (∑ a, ⟪L a, N a⟫) = 0 := self_mode_tangent hN h₃ ψ _
  refine ⟨hφ, hψ, hp, hq, hA, hL, hN, h₁, h₂, h₃, hal, han, hln, hA', hL', ?_⟩
  have h := self_mode_pythagoras A L N hal han hln
  have he (a : Fin 6) : A a + L a + N a = b a := by
    unfold N
    rw [add_comm (A a + L a), sub_add_cancel]
  simp_rw [he] at h
  exact h.trans (congrArg (fun t => t + ∑ a, ‖N a‖ ^ 2) (congrArg₂ (· + ·) hA' hL'))

end HarmonicMap
