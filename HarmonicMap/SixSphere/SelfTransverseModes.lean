module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeSplit
import HarmonicMap.SixSphere.SelfModeZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three angular components in every degree

III.2C.1 and III.2C.3, `main.tex` lines 11214–11248 and 11380–11440.
The normalized raising, tangential and lowering coordinates split
the squared norm. At degree zero only the raising coordinate remains.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem transverse_recombine {V : Type*} [AddCommGroup V] (b A L : V) :
    b = A + (b - (A + L)) + L := by
  rw [add_right_comm A, add_comm (A + L), sub_add_cancel]

/-- Decompose one vector harmonic into the three components used by (TM). -/
theorem self_transverse_modes {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) :
    ∃ (φ ψ : 𝓛) (N : Fin 6 → 𝓛),
      φ ∈ sphericalHarmonic 5 (i + 1) ∧ ψ ∈ sphericalHarmonic 5 (i - 1) ∧
      (i = 0 → ψ = 0) ∧ (∀ k, N k ∈ sphericalHarmonic 5 i) ∧ selfModeContract N = 0 ∧
      b = selfModeEmbed i (selfModeU i) φ + N + selfModeEmbed i (selfModeV i) ψ ∧
      (∑ k, ‖b k‖ ^ 2) = ‖φ‖ ^ 2 + (∑ k, ‖N k‖ ^ 2) + ‖ψ‖ ^ 2 := by
  cases i with
  | zero =>
    let p := ∑ k, degreeStep 5 1 k (b k)
    obtain ⟨hp, _, he, hm⟩ := self_mode_zero hb
    have hu : (selfModeU 0)⁻¹ ^ 2 = 6 := by
      rw [inv_pow, selfModeU, Real.sq_sqrt (by norm_num)]
      norm_num
    refine ⟨(selfModeU 0)⁻¹ • p, 0, 0, Submodule.smul_mem _ _ hp,
      Submodule.zero_mem _, fun _ => rfl, fun _ => Submodule.zero_mem _, ?_, ?_, ?_⟩
    · simp [selfModeContract]
    · funext k
      simp only [Pi.add_apply, selfModeEmbed, map_zero, smul_zero,
        add_zero, map_smul, smul_smul, ← sq, hu]
      exact (he k).symm
    · simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu]
      exact hm
  | succ i =>
    let v := Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))
    have hv : selfModeV (i + 1) = v := by
      unfold selfModeV v
      push_cast
      congr 1
      ring
    let φ := (selfModeU (i + 1))⁻¹ • ∑ k, degreeStep 5 (i + 2) k (b k)
    let ψ := v⁻¹ • ∑ k, degreeStep 5 i k (b k)
    let A := selfModeEmbed (i + 1) (selfModeU (i + 1)) φ
    let L := selfModeEmbed (i + 1) v ψ
    let N := b - (A + L)
    obtain ⟨hφ, hψ, _, _, _, _, hN, _, _, hz, _, _, _, _, _, hm⟩ := self_mode_split i hb
    refine ⟨φ, ψ, N, hφ, hψ, fun h => (Nat.succ_ne_zero i h).elim, hN, hz, ?_, ?_⟩
    · rw [hv]
      exact transverse_recombine b A L
    · exact hm.trans (add_right_comm (‖φ‖ ^ 2) (‖ψ‖ ^ 2) (∑ k, ‖N k‖ ^ 2))

end HarmonicMap
