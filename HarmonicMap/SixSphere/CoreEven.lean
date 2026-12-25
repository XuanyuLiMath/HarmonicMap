module

public import HarmonicMap.Analysis.EvenAbsorption
public import HarmonicMap.SixSphere.ComparisonCore
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.ExteriorProducts

/-!
# The even degrees in the core inequality

`main.tex` lines 1782–1833, 2160–2268 and 3895–3960. The mixed terms `A_j N_j` between neighbouring
even degrees are absorbed into the terms of degree `j` and `j + 2`. This is the common part of the
tests of II.5 and II.D; the numbers of each test enter through the hypotheses.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `∑ λ_j q_j` converges. -/
theorem summable_eigenvalue_mul_q (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) :
    (∀ j, 0 ≤ (sixHarmonics u x).q j) ∧
      Summable fun j => sphericalEigenvalue 6 j * (sixHarmonics u x).q j := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  obtain ⟨-, h2, -, -, h5⟩ := degreeMass_sums hu
  have hq : ∀ j, 0 ≤ (sixHarmonics u x).q j ∧
      (sixHarmonics u x).q j ≤ degreeMass u j / (linkEnergy u - 6) := fun j => by
    by_cases hj : j = 1
    · have h : (sixHarmonics u x).q j = 0 := ite_eq_left hj
      rw [h]
      exact ⟨le_rfl, div_nonneg (h5 j) ht0.le⟩
    · rw [sixHarmonics_q hj]
      exact ⟨div_nonneg (h5 j) ht0.le, le_rfl⟩
  have hl : ∀ j : ℕ, 0 ≤ sphericalEigenvalue 6 j := fun j => by
    rw [sphericalEigenvalue]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      nlinarith
  refine ⟨fun j => (hq j).1, Summable.of_nonneg_of_le (fun j => mul_nonneg (hl j) (hq j).1)
    (fun j => ?_) (h2.summable.mul_left (1 / (linkEnergy u - 6)))⟩
  refine (mul_le_mul_of_nonneg_left (hq j).2 (hl j)).trans (le_of_eq (by ring))

/-- The coefficients `A_j` of the mixed terms grow at most like `λ_j`. -/
theorem abs_core_A_le (K : Core) {j : ℕ} (hj : 2 ≤ j) :
    |K.A j| ≤ (10 + 16 * |K.G| + 52.5 * |K.L₀| + 2 * |K.JStar|) * sphericalEigenvalue 6 j := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq : 0 ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have hl : sphericalEigenvalue 6 j = (j : ℝ) ^ 2 + 5 * j := by
    rw [sphericalEigenvalue]; push_cast; ring
  have hc : cDegree j = (j : ℝ) ^ 2 + 7 * j - 8 := by rw [cDegree]; ring
  have h1 : 1 ≤ sphericalEigenvalue 6 j := by rw [hl]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 16 * |K.G| + 52.5 * |K.L₀| + 2 * |K.JStar|)
  have h3 : -(10 * sphericalEigenvalue 6 j) ≤ 0.18 * (cDegree j - 22) ∧
      0.18 * (cDegree j - 22) ≤ 10 * sphericalEigenvalue 6 j := by
    rw [hl, hc]
    constructor <;> linarith
  obtain ⟨h4, h5⟩ := h3
  obtain ⟨g1, g2⟩ := abs_le.mp (le_refl |K.G|)
  obtain ⟨l1, l2⟩ := abs_le.mp (le_refl |K.L₀|)
  obtain ⟨m1, m2⟩ := abs_le.mp (le_refl |K.JStar|)
  rw [Core.A, abs_le]
  constructor
  · linarith
  · linarith

/-- **The even degrees.** The weights `r₂ L₂, g₄, g₆, κ λ_j` and `h₄, h₆, r₆, κ λ_j` of the lower
and the upper degree in the pairs `(2, 4)`, `(4, 6)`, `(6, 8)`, `(j, j + 2)`. -/
theorem core_even_nonneg (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {K : Core}
    (hK : K.D = sixHarmonics u x) {C ch r₂ h₄ g₄ h₆ g₆ r₆ κ : ℝ} (hr₂ : 0 ≤ r₂) (hh₄ : 0 ≤ h₄)
    (hg₄ : 0 ≤ g₄) (hh₆ : 0 ≤ h₆) (hg₆ : 0 ≤ g₆) (hr₆ : 0 ≤ r₆) (hκ : 0 ≤ κ)
    (d2 : (sixHarmonics u x).q 2 ≠ 0 → r₂ * (0.098 * spread x + 0.036
      + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ) ≤ C)
    (d4 : (g₄ + h₄ + ch) * (sixHarmonics u x).q 4
      ≤ K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 4)
    (d6 : (g₆ + h₆ + ch) * (sixHarmonics u x).q 6
      ≤ K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 6)
    (d8 : (κ * sphericalEigenvalue 6 8 + r₆ + ch) * (sixHarmonics u x).q 8
      ≤ K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 8)
    (dj : ∀ i : ℕ, (κ * sphericalEigenvalue 6 (2 * i + 10) + κ * sphericalEigenvalue 6 (2 * i + 8)
      + ch) * (sixHarmonics u x).q (2 * i + 10)
        ≤ K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 10))
    (p2 : K.A 2 ^ 2 ≤ 4 * r₂ * h₄) (p4 : (K.A 4 * (x 0 / 4)) ^ 2 ≤ 4 * g₄ * h₆)
    (p6 : (K.A 6 * (x 0 / 4)) ^ 2 ≤ 4 * g₆ * r₆)
    (pj : ∀ i : ℕ, |K.A (2 * i + 8)| * (x 0 / 4) ≤ 2 * (κ * sphericalEigenvalue 6 (2 * i + 8))) :
    0 ≤ C * (sixHarmonics u x).q 2 - ch * (sixHarmonics u x).U
      + (∑' i : ℕ, K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
      + ∑' i : ℕ, K.A (2 * i + 2) * (sixHarmonics u x).N (2 * i + 2) := by
  obtain ⟨-, hx, hsum⟩ := normalized_frame hF hs
  obtain ⟨hN, -, hN2, hθ, -⟩ := degree_coupling hu hF hs ht
  obtain ⟨hq, hsq⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  obtain ⟨-, htail⟩ := summable_core_terms hu hharm hF hs ht
  have hl : ∀ j : ℕ, (j : ℝ) ^ 2 + 5 * j = sphericalEigenvalue 6 j := fun j => by
    rw [sphericalEigenvalue]; push_cast; ring
  have hl0 : ∀ j : ℕ, 0 ≤ sphericalEigenvalue 6 j := fun j => by rw [← hl]; positivity
  set L₂ : ℝ := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ
    with hL₂
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hL₂0 : 0 ≤ L₂ := by
    have h1 : 0 ≤ (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ :=
      mul_nonneg (by linarith [hx 0]) hθ
    rw [hL₂]; linarith
  -- the squares of the pairings
  have hNsq : ∀ j, 2 ≤ j → (sixHarmonics u x).N j ^ 2
      ≤ (x 0 / 4) ^ 2 * ((sixHarmonics u x).q j * (sixHarmonics u x).q (j + 2)) := fun j hj => by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hN j hj) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (hq _) (hq _))] at h1
  let U : ℕ → ℝ := fun i => match i with
    | 0 => r₂ * L₂
    | 1 => g₄
    | 2 => g₆
    | (i + 3) => κ * sphericalEigenvalue 6 (2 * i + 8)
  let V : ℕ → ℝ := fun i => match i with
    | 0 => h₄
    | 1 => h₆
    | 2 => r₆
    | (i + 3) => κ * sphericalEigenvalue 6 (2 * i + 8)
  have hU : ∀ i, 0 ≤ U i := fun i => by
    match i with
    | 0 => exact mul_nonneg hr₂ hL₂0
    | 1 => exact hg₄
    | 2 => exact hg₆
    | (i + 3) => exact mul_nonneg hκ (hl0 _)
  -- the convergence
  have sU : Summable fun i : ℕ => (sixHarmonics u x).q (2 * i + 4) :=
    (even_degree_identity (x := x) hu hs ht).2.2.1
  have sf := (htail K hK).sub (sU.mul_left ch)
  have hA := fun j (hj : 2 ≤ j) => abs_core_A_le K hj
  have sg : Summable fun i : ℕ => K.A (2 * i + 2) * (sixHarmonics u x).N (2 * i + 2) :=
    summable_even_pair (hx 0) hq hsq hN hA (by positivity)
  have key := tsum_absorb (c := C * (sixHarmonics u x).q 2)
    (q := fun i => (sixHarmonics u x).q (2 * i + 2)) (u := U) (v := V) ?_ (fun i => ?_)
    (fun i => ?_) (fun i => mul_nonneg (hU i) (hq _)) sf sg
  · rw [(htail K hK).tsum_sub (sU.mul_left ch), tsum_mul_left] at key
    have h1 : ∑' i : ℕ, (sixHarmonics u x).q (2 * i + 4) = (sixHarmonics u x).U := rfl
    rw [h1] at key
    linarith
  · -- degree two
    change r₂ * L₂ * (sixHarmonics u x).q 2 ≤ C * (sixHarmonics u x).q 2
    by_cases h0 : (sixHarmonics u x).q 2 = 0
    · rw [h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (d2 h0) (hq 2)
  · -- the terms of degree `2 i + 4`
    match i with
    | 0 =>
      change (g₄ + h₄) * (sixHarmonics u x).q 4 ≤ K.tail _ 4 - ch * (sixHarmonics u x).q 4
      linarith [d4]
    | 1 =>
      change (g₆ + h₆) * (sixHarmonics u x).q 6 ≤ K.tail _ 6 - ch * (sixHarmonics u x).q 6
      linarith [d6]
    | 2 =>
      change (κ * sphericalEigenvalue 6 8 + r₆) * (sixHarmonics u x).q 8
        ≤ K.tail _ 8 - ch * (sixHarmonics u x).q 8
      linarith [d8]
    | (i + 3) =>
      have h1 := dj i
      change (κ * sphericalEigenvalue 6 (2 * (i + 1) + 8) + κ * sphericalEigenvalue 6 (2 * i + 8))
        * (sixHarmonics u x).q (2 * (i + 3 + 1) + 2)
          ≤ K.tail _ (2 * (i + 3) + 4) - ch * (sixHarmonics u x).q (2 * (i + 3) + 4)
      have e1 : 2 * (i + 1) + 8 = 2 * i + 10 := by ring
      have e2 : 2 * (i + 3 + 1) + 2 = 2 * i + 10 := by ring
      have e3 : 2 * (i + 3) + 4 = 2 * i + 10 := by ring
      rw [e1, e2, e3]
      linarith
  · -- the mixed terms
    match i with
    | 0 =>
      change -(r₂ * L₂ * (sixHarmonics u x).q 2 + h₄ * (sixHarmonics u x).q 4)
        ≤ K.A 2 * (sixHarmonics u x).N 2
      refine pairing_ge (L := L₂) (hq 2) (hq 4) (hU 0) hh₄ (hN2.trans (le_of_eq (by ring))) ?_
      exact (mul_le_mul_of_nonneg_right p2 hL₂0).trans (le_of_eq (by ring))
    | 1 =>
      change -(g₄ * (sixHarmonics u x).q 4 + h₆ * (sixHarmonics u x).q 6)
        ≤ K.A 4 * (sixHarmonics u x).N 4
      exact pairing_ge (hq 4) (hq 6) hg₄ hh₆ (hNsq 4 (by norm_num))
        ((le_of_eq (by ring)).trans p4)
    | 2 =>
      change -(g₆ * (sixHarmonics u x).q 6 + r₆ * (sixHarmonics u x).q 8)
        ≤ K.A 6 * (sixHarmonics u x).N 6
      exact pairing_ge (hq 6) (hq 8) hg₆ hr₆ (hNsq 6 (by norm_num))
        ((le_of_eq (by ring)).trans p6)
    | (i + 3) =>
      have h1 := pj i
      have h2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (by linarith [hx 0])) h1 2
      rw [mul_pow, sq_abs] at h2
      change -(κ * sphericalEigenvalue 6 (2 * i + 8) * (sixHarmonics u x).q (2 * (i + 3) + 2)
        + κ * sphericalEigenvalue 6 (2 * i + 8) * (sixHarmonics u x).q (2 * (i + 3 + 1) + 2))
          ≤ K.A (2 * (i + 3) + 2) * (sixHarmonics u x).N (2 * (i + 3) + 2)
      have e1 : 2 * (i + 3) + 2 = 2 * i + 8 := by ring
      have e2 : 2 * (i + 3 + 1) + 2 = 2 * i + 8 + 2 := by ring
      rw [e1, e2]
      exact pairing_ge (hq _) (hq _) (mul_nonneg hκ (hl0 _)) (mul_nonneg hκ (hl0 _))
        (hNsq _ (by omega)) (h2.trans (le_of_eq (by ring)))

end HarmonicMap
