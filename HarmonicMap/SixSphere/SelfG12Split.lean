module

public import HarmonicMap.SixSphere.SelfLSSeries

/-!
# Splitting the localized even series

III.1.20, `main.tex` lines 9150–9229. Include the signed exterior
increment in the adjacent multiplier. Isolate both terms of degree
two before summing the higher estimates.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfG15Split`. -/
theorem self_split_even_two {a : ℕ → ℝ} (h : Summable (fun i => a (2 * i + 2))) :
    (∑' i, a (2 * i + 2)) = a 2 + ∑' i, a (2 * i + 4) := by
  rw [h.tsum_eq_zero_add]
  refine congrArg (a 2 + ·) (tsum_congr fun i => ?_)
  rw [show 2 * (i + 1) + 2 = 2 * i + 4 by omega]

/-- The degree split with the coefficient `21.120642` after the exterior product. -/
theorem self_g_twelve_split {M N N₀ F : ℕ → ℝ}
    (hM : Summable M) (hL : Summable fun j => sphericalEigenvalue 6 j * M j)
    (hN : Summable N) (hC : Summable fun j => cDegree j * N j)
    (hN₀ : Summable N₀) (hC₀ : Summable fun j => cDegree j * N₀ j)
    (hF : Summable fun i => F (2 * i + 2)) :
    let G : ℝ := 0.672741
    let L : ℝ := 0.12996
    let J : ℝ := 1.859112
    let A := fun j => 9 / 22 * 0.44 * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    let P := fun j => 0.4 * (13 / 44) * ((sphericalEigenvalue 6 j - 24) * M j)
    let Z := fun j => (0.18 * (cDegree j - 22) - 21.120642) * N₀ j +
      9 / 22 * 0.4 * (cDegree j - 22) * N j - 1.353 * F j
    Summable Z →
    ((∑' i, A (2 * i + 2) * N₀ (2 * i + 2)) + 2 * 0.092169 * ∑' i, N₀ (2 * i + 2)) +
        0.4 * (∑' i, K (2 * i + 2)) - 1.353 * (∑' i, F (2 * i + 2)) =
      P 2 + (∑' i, P (2 * i + 4)) + (Z 2 + ∑' i, Z (2 * i + 4)) := by
  intro G L J A K P Z hZ
  have hi : Function.Injective (fun i : ℕ => 2 * i + 2) := fun _ _ h => by simpa using h
  have hp : Summable P := ((hL.sub (hM.mul_left 24)).mul_left (0.4 * (13 / 44))).congr
    fun j => by unfold P; ring
  have hk : Summable K :=
    (((hL.sub (hM.mul_left 24)).mul_left (13 / 44)).add
      ((hC.sub (hN.mul_left 22)).mul_left (9 / 22))).congr fun j => by unfold K; ring
  have ha : Summable fun j => A j * N₀ j :=
    (((hC₀.sub (hN₀.mul_left 22)).mul_left (9 / 22 * 0.44)).sub
      (hN₀.mul_left (16 * G + 52.5 * L + 2 * J))).congr fun j => by unfold A; ring
  have h := ((((ha.comp_injective hi).hasSum.add
    ((hN₀.comp_injective hi).hasSum.mul_left (2 * 0.092169))).add
      ((hk.comp_injective hi).hasSum.mul_left 0.4)).sub (hF.hasSum.mul_left 1.353))
  rw [← self_split_even_two (a := P) (hp.comp_injective hi),
    ← self_split_even_two (a := Z) (hZ.comp_injective hi)]
  refine h.unique ?_
  refine (((hp.comp_injective hi).hasSum.add (hZ.comp_injective hi).hasSum).congr_fun
    fun i => ?_)
  dsimp only [Function.comp_apply, A, K, P, Z, G, L, J]
  ring

end HarmonicMap
