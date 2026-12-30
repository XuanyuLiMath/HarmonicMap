module

public import HarmonicMap.SixSphere.SelfMomentFourPrice
public import HarmonicMap.SixSphere.SelfMomentFourEnergy
import HarmonicMap.SixSphere.SelfG18Parity
import Mathlib.Tactic.Linarith

/-!
# Restoring the higher odd degrees

III.3E.3, `main.tex` lines 13247–13258. Reassemble the degree-five
mass and the energy from degree seven on after applying the separate
bounds on the strong reflection components and the weak target.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_four_mass (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : Fin 7 → 𝓛) :
    selfOddMass V = selfOddMass (selfRadialEven T (selfStrongTarget V)) +
      selfOddMass (selfRadialOdd T (selfStrongTarget V)) + selfOddMass (selfWeakTarget V) := by
  have h : selfOddMass (selfStrongTarget V) = selfOddMass (selfRadialEven T (selfStrongTarget V)) +
      selfOddMass (selfRadialOdd T (selfStrongTarget V)) :=
    self_g_eighteen_parity_mass T (selfStrongTarget V)
  rw [← h]
  unfold selfOddMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold selfStrongTarget selfWeakTarget
  split <;> simp

private theorem moment_four_half (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (φ : 𝓛) :
    ‖φ‖ ^ 2 = ‖(2 : ℝ)⁻¹ • (φ + T φ)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (φ - T φ)‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ φ (T φ)
  rw [T.norm_map] at h
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [h]

/-- Odd mass retained in the comparison of (M.4) and (M.5). -/
theorem self_moment_four_retain (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : ℕ → Fin 7 → 𝓛)
    {m D A B N Z : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232) (hD : 10 ≤ D)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 0 ≤ N) (hz : 0 ≤ Z) :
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
    10 * (A + B + selfOddMass (O 0)) + 6 * (1 - m) * ‖φ‖ ^ 2 +
      18.8 * selfOddMass (V 1) + 0.60 * L V ≤
      11.68 * A + D * B + 18.8 * (selfOddMass (E 1) - N) + 30 * N + 0.60 * L E +
      (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) + R O) +
      (Rw + 0.671 * (34 * selfOddMass (W 1) + R W)) := by
  intro H W E O φ p q Rw L R hE hO hW
  have hs (P) (h : H P) :
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (P (i + 2))) :=
    (summable_nat_add_iff 2).mpr h.2
  have hL : L V = L E + L O + L W := by
    unfold L
    rw [← (hs E hE).tsum_add (hs O hO), ← ((hs E hE).add (hs O hO)).tsum_add (hs W hW)]
    refine tsum_congr fun i => ?_
    rw [moment_four_mass T (V _), mul_add, mul_add]
  have hN (U : Fin 7 → 𝓛) : 0 ≤ selfOddMass U := sum_nonneg fun _ _ => sq_nonneg _
  rw [hL, moment_four_mass T (V 1), moment_four_half T φ]
  exact self_moment_four_price hm hm' hD ha hb (hN (O 0)) (hN (O 1)) (hN (W 1))
    hn (sq_nonneg ‖p‖) hz
    (self_moment_four_energy O hO.1 hO.2 (show 0.671 ≤ 1 - m by linarith only [hm']))
    (self_moment_four_energy W hW.1 hW.2 le_rfl)

end HarmonicMap
