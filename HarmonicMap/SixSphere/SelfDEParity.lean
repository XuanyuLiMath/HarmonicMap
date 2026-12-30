module

public import HarmonicMap.SixSphere.EvenSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The parity expansion of the energy in (DE)

III.3A.1, `main.tex` lines 11829–11888. Separate degrees zero through
three in the energy excess, then combine the odd tail with its extra
weight from (3A.1).
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The energy excess together with the odd contribution in (3A.1). -/
theorem self_de_parity {k : ℕ} {u : (𝔼 6) → 𝔼 k} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let n := degreeMass u
    D.t + 1.9 * (0.70 * (D.t * D.rOdd)) =
      -6 * D.B + 8 * n 2 +
        (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        18 * n 3 + (∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) *
          n (2 * i + 5)) := by
  intro D n
  obtain ⟨h₁, hE, hn₀, -, -⟩ := degreeMass_sums hu
  let L := fun j => (sphericalEigenvalue 6 j - 6) * n j
  let R := fun j => (sphericalEigenvalue 6 j - 24) * n j
  have hL : HasSum L D.t := by
    have h := hE.sub (h₁.mul_left 6)
    rw [mul_one] at h
    exact h.congr_fun fun j => by dsimp only [L, n]; ring
  have hR : Summable R :=
    (hE.summable.sub (h₁.summable.mul_left 24)).congr fun j => by dsimp only [R, n]; ring
  have htail := (hasSum_nat_add_iff' 4).mpr hL
  have he : Summable (fun i : ℕ => L (2 * i + 4)) :=
    htail.summable.comp_injective (i := fun i : ℕ => 2 * i) (mul_right_injective₀ two_ne_zero)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 5) := fun _ _ h => by simpa using h
  have ho : Summable (fun i : ℕ => L (2 * i + 5)) := hL.summable.comp_injective hinj
  have hpar : (∑' i : ℕ, L (2 * i + 4)) + (∑' i : ℕ, L (2 * i + 5)) =
      D.t - (-6 * D.B + 8 * n 2 + 18 * n 3) := by
    have h := (tsum_even_add_odd (f := fun j => L (j + 4)) he ho).trans htail.tsum_eq
    have hlow : (∑ j ∈ Finset.range 4, L j) = -6 * D.B + 8 * n 2 + 18 * n 3 := by
      have h₀ : n 0 = D.B := hn₀
      norm_num [Finset.sum_range_succ, L, sphericalEigenvalue, h₀]
    rw [hlow] at h
    exact h
  have hr : D.t * D.rOdd = ∑' i : ℕ, R (2 * i + 5) := by
    rw [SixHarmonics.rOdd, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have hq : D.q (2 * i + 5) = n (2 * i + 5) / D.t := sixHarmonics_q (by omega)
    have ht' : 0 < D.t := sub_pos.mpr ht
    rw [hq, mul_left_comm, mul_div_cancel₀ _ ht'.ne']
  have hodd : (∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) *
      n (2 * i + 5)) = (∑' i : ℕ, L (2 * i + 5)) + 1.33 * (∑' i : ℕ, R (2 * i + 5)) := by
    have hs : Summable (fun i : ℕ => R (2 * i + 5)) := hR.comp_injective hinj
    rw [← hs.tsum_mul_left 1.33, ← ho.tsum_add (hs.mul_left 1.33)]
    refine tsum_congr fun i => ?_
    dsimp only [L, R]
    ring
  rw [hr, hodd]
  change D.t + 1.9 * (0.70 * (∑' i : ℕ, R (2 * i + 5))) =
    -6 * D.B + 8 * n 2 + (∑' i : ℕ, L (2 * i + 4)) + 18 * n 3 + _
  linarith only [hpar]

end HarmonicMap
