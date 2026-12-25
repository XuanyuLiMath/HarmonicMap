module

public import HarmonicMap.SixSphere.LastAdmissible
public import HarmonicMap.SixSphere.LastTail
public import HarmonicMap.SixSphere.LastCollect
public import HarmonicMap.SixSphere.StressEven
public import HarmonicMap.SixSphere.Comparison
public import HarmonicMap.SixSphere.ThirdHarmonicCore
public import HarmonicMap.SixSphere.OddReserve
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.Defs.SixSphereExterior

/-!
# II.D: the two last inequalities

`main.tex` lines 3728–4177. The comparison of II.3 for the seven-column tests, with the odd exterior
product retained (E.JW). It uses the core inequality of II.3 for a test with a diagonal correction,
and the estimates of II.B and II.C.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The coefficients `A_j` of the mixed terms in the two rows. -/
theorem lastRow_mixed {R : LastRow} (hR : R = rowI ∨ R = rowII) {D : SixHarmonics}
    (h : R.Region D) (y : Fin 7 → ℝ) :
    (R.core y D).A 2 ^ 2 ≤ 4 * 14.6 * 8.9 ∧ ((R.core y D).A 4 * (D.x 0 / 4)) ^ 2 ≤ 4 * 0.7 * 23 ∧
      ((R.core y D).A 6 * (D.x 0 / 4)) ^ 2 ≤ 4 * 2.904 * 2.904 ∧
      ∃ S, 16.2 ≤ S ∧ S ≤ 21.28 ∧ ∀ j, (R.core y D).A j = 0.18 * (cDegree j - 22) - S := by
  have hc2 : cDegree 2 = 10 := by norm_num [cDegree]
  have hc4 : cDegree 4 = 36 := by norm_num [cDegree]
  have hc6 : cDegree 6 = 70 := by norm_num [cDegree]
  have hA : ∀ j, (R.core y D).A j = 0.18 * (cDegree j - 22)
      - (16 * (0.36 + R.β * (0.756 - 7 * R.τ)) + 52.5 * (0.36 * R.β) + 2 * (2.592 * R.β)) :=
    fun j => by rw [Core.A, LastRow.core_G, LastRow.core_L₀, LastRow.core_JStar]; ring
  have hx0 : D.x 0 ≤ R.hi := h.le_hi 0
  have hx1 : R.lo ≤ D.x 0 := h.lo_le 0
  -- the square of a product with `x_0 / 4`
  have key : ∀ {a b c : ℝ}, 0 ≤ b → 0 ≤ D.x 0 → D.x 0 ≤ c → a = -b →
      (a * (D.x 0 / 4)) ^ 2 ≤ (b * (c / 4)) ^ 2 := by
    rintro a b c hb h0 h1 rfl
    have h2 : b * (D.x 0 / 4) ≤ b * (c / 4) := mul_le_mul_of_nonneg_left (by linarith) hb
    calc (-b * (D.x 0 / 4)) ^ 2 = (b * (D.x 0 / 4)) ^ 2 := by ring
      _ ≤ (b * (c / 4)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hb (by linarith)) h2 2
  rcases hR with rfl | rfl
  · have hA' : ∀ j, (rowI.core y D).A j = 0.18 * (cDegree j - 22) - 19.7085 := fun j => by
      rw [hA]; norm_num [rowI]
    clear hA
    rename (∀ j, (rowI.core y D).A j = 0.18 * (cDegree j - 22) - 19.7085) => hA
    change D.x 0 ≤ 1.84 at hx0
    change 0.16 ≤ D.x 0 at hx1
    refine ⟨?_, ?_, ?_, _, ?_, ?_, hA⟩
    · rw [hA, hc2]; norm_num
    · refine (key (b := 17.1885) (c := 1.84) (by norm_num) (by linarith) hx0 ?_).trans (by norm_num)
      rw [hA, hc4]; norm_num
    · refine (key (b := 11.0685) (c := 1.84) (by norm_num) (by linarith) hx0 ?_).trans (by norm_num)
      rw [hA, hc6]; norm_num
    · norm_num
    · norm_num
  · have hA' : ∀ j, (rowII.core y D).A j = 0.18 * (cDegree j - 22) - 20.5728 := fun j => by
      rw [hA]; norm_num [rowII]
    clear hA
    rename (∀ j, (rowII.core y D).A j = 0.18 * (cDegree j - 22) - 20.5728) => hA
    change D.x 0 ≤ 1.693 at hx0
    change 0.307 ≤ D.x 0 at hx1
    refine ⟨?_, ?_, ?_, _, ?_, ?_, hA⟩
    · rw [hA, hc2]; norm_num
    · refine (key (b := 18.0528) (c := 1.693) (by norm_num) (by linarith) hx0 ?_).trans
        (by norm_num)
      rw [hA, hc4]; norm_num
    · refine (key (b := 11.9328) (c := 1.693) (by norm_num) (by linarith) hx0 ?_).trans
        (by norm_num)
      rw [hA, hc6]; norm_num
    · norm_num
    · norm_num

/-- The terms of degree at least four of the two last tests. -/
theorem lastRow_tails (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {R : LastRow} (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x)) {c : ℝ}
    (hc : c = 0.86 + 21 * (R.core x (sixHarmonics u x)).G * lengthVariance x 1) :
    (9.6 + c) * (sixHarmonics u x).q 4 ≤ (R.core x (sixHarmonics u x)).tail
        (fun j => contractionCost u j / (linkEnergy u - 6)) 4 ∧
      (25.904 + c) * (sixHarmonics u x).q 6 ≤ (R.core x (sixHarmonics u x)).tail
        (fun j => contractionCost u j / (linkEnergy u - 6)) 6 ∧
      ∀ i : ℕ, (0.088 * sphericalEigenvalue 6 (2 * i + 8) + c) * (sixHarmonics u x).q (2 * i + 8)
        ≤ (R.core x (sixHarmonics u x)).tail
          (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 8) := by
  have hd : spread x ≤ 0.1176 := by
    have h1 : spread x ≤ R.dm := h.spread_le
    rcases hR with rfl | rfl
    · exact h1
    · exact h1.trans (by norm_num [rowII])
  have hhi : ∀ i, x i ≤ 2.6 := fun i => by
    have h1 : x i ≤ R.hi := h.le_hi i
    rcases hR with rfl | rfl
    · exact h1.trans (by norm_num [rowI])
    · exact h1.trans (by norm_num [rowII])
  have hV : lengthVariance x 1 ≤ 0.0126 * spread x :=
    (lengthVariance_le (normalized_frame hF hs).2.1 h.sum_x hhi (by linarith)).2.2.2 hd
  obtain ⟨c1, -, -, -, c5, -⟩ := even_inputs hu hharm hF hs ht
  have hM := (degree_coupling hu hF hs ht).2.1
  have hM4 : (sixHarmonics u x).M 4 ≤ 8 / 15 * (sixHarmonics u x).q 4 := by
    have h1 := hM 4 (by norm_num)
    norm_num at h1
    exact h1
  rw [hc]
  exact ⟨LastRow.core_tail4_ge (x := x) hR h hV hM4 (c1 0),
    LastRow.core_tail6_ge (x := x) hR h hV c5 (c1 1),
    fun i => LastRow.core_tail_ge8 (x := x) hR h (j := 2 * i + 8) (by omega) hV
      (hM _ (by omega)) (c1 (i + 2))⟩

/-- Degree two of the two last tests. -/
theorem lastRow_degree_two (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {R : LastRow}
    (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x))
    (h0 : (sixHarmonics u x).q 2 ≠ 0) :
    14.6 * (0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ)
      ≤ (R.core x (sixHarmonics u x)).Q₂ - 0.86 := by
  have eX : (sixHarmonics u x).x = x := rfl
  rcases hR with rfl | rfl
  · have hd : spread x ≤ 0.1176 := h.spread_le
    have := theta_ge hu hF hs ht (r := 0.14) (by norm_num) (by linarith) h0
    have h1 := LastRow.core_Q₂_ge_I (x := x) h (by linarith)
    rw [eX] at h1
    linarith
  · have hd : spread x ≤ 0.08 := h.spread_le
    have := theta_ge hu hF hs ht (r := 0.116) (by norm_num) (by linarith) h0
    have h1 := LastRow.core_Q₂_ge_II (x := x) h (by linarith)
    rw [eX] at h1
    linarith

/-- **The even degrees of the two last tests** (`main.tex` lines 3988–4014). -/
theorem lastRow_even_nonneg (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {R : LastRow}
    (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x)) :
    0 ≤ ((R.core x (sixHarmonics u x)).Q₂ - 0.86) * (sixHarmonics u x).q 2
      - (0.86 + 21 * (R.core x (sixHarmonics u x)).G * lengthVariance x 1) * (sixHarmonics u x).U
      + (∑' i : ℕ, (R.core x (sixHarmonics u x)).tail
          (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
      + ∑' i : ℕ, (R.core x (sixHarmonics u x)).A (2 * i + 2)
          * (sixHarmonics u x).N (2 * i + 2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 0.86 + 21 * (R.core x (sixHarmonics u x)).G * lengthVariance x 1 :=
    ⟨_, rfl⟩
  obtain ⟨t4, t6, t8⟩ := lastRow_tails hu hharm hF hs ht hR h hc
  obtain ⟨m2, m4, m6, S, hS, hS', hA⟩ := lastRow_mixed hR h x
  have hq := h.q_nonneg
  have hx := (normalized_frame hF hs).2.1
  have hx0 : x 0 ≤ 1.84 := by
    have h1 : x 0 ≤ R.hi := h.le_hi 0
    rcases hR with rfl | rfl
    · exact h1
    · exact h1.trans (by norm_num [rowII])
  have hl : ∀ i : ℕ, sphericalEigenvalue 6 (2 * i + 8) ≤ sphericalEigenvalue 6 (2 * i + 10) ∧
      104 ≤ sphericalEigenvalue 6 (2 * i + 8) := fun i => by
    rw [sphericalEigenvalue, sphericalEigenvalue]
    push_cast
    constructor
    · nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [← hc]
  refine core_even_nonneg hu hharm hF hs ht (K := R.core x (sixHarmonics u x)) rfl (r₂ := 14.6)
    (h₄ := 8.9) (g₄ := 0.7) (h₆ := 23) (g₆ := 2.904) (r₆ := 2.904) (κ := 0.044) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (lastRow_degree_two hu hF hs ht hR h) ((le_of_eq (by ring)).trans t4)
    ((le_of_eq (by ring)).trans t6) ((mul_le_mul_of_nonneg_right ?_ (hq 8)).trans (t8 0))
    (fun i => (mul_le_mul_of_nonneg_right ?_ (hq _)).trans (t8 (i + 1))) m2 m4 m6 (fun i => ?_)
  · have h1 := (hl 0).2
    simp only [mul_zero, zero_add] at h1 ⊢
    linarith
  · have h1 := (hl i).1
    change _ ≤ 0.088 * sphericalEigenvalue 6 (2 * i + 10) + c
    linarith
  · have h2 := abs_mixed_le hS hS' (hA (2 * i + 8))
    have h3 := (hl i).2
    have h4 := mul_le_mul h2 (by linarith : x 0 / 4 ≤ 0.46) (by linarith [hx 0]) (by linarith)
    linarith

/-- A lower bound for the right-hand side of the core inequality in the two last rows (`main.tex`
lines 4134–4142). -/
theorem lastRow_sum_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {R : LastRow} (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x)) :
    R.β * (R.core x (sixHarmonics u x)).F₀ - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
          - R.β * (R.core x (sixHarmonics u x)).F₁) * (sixHarmonics u x).m - R.δ
        + 0.285 * (sixHarmonics u x).eStar + 0.114 * (sixHarmonics u x).q 2
      ≤ (R.core x (sixHarmonics u x)).sum fun j => contractionCost u j / (linkEnergy u - 6) := by
  have heven := lastRow_even_nonneg hu hharm hF hs ht hR h
  have hmean := mul_le_mul_of_nonneg_right (LastRow.core_meanCoeff_ge (x := x) hR h) h.e_nonneg
  have hproj := LastRow.core_projectionCost_le (x := x) hR h
  have hodd := mul_nonneg (LastRow.core_H_sub_nonneg (x := x) hR h)
    (even_degree_identity (x := x) hu hs ht).2.2.2.2
  have hR₀ : (sixHarmonics u x).R₀ = 1 + 6 * (sixHarmonics u x).eStar := rfl
  have hc : R.Vc + R.β * R.cE + R.CZ + 0.114 ≤ 0.86 := by
    rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hcost := mul_le_mul_of_nonneg_right hc (add_nonneg (h.q_nonneg 2) h.U_nonneg)
  have hsum : (R.core x (sixHarmonics u x)).sum
        (fun j => contractionCost u j / (linkEnergy u - 6))
      = R.β * (R.core x (sixHarmonics u x)).F₀ - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
          - R.β * (R.core x (sixHarmonics u x)).F₁) * (sixHarmonics u x).m
        + ((R.core x (sixHarmonics u x)).H - 0.10 - 0.13 * ((sixHarmonics u x).x 0 - 1))
          * (sixHarmonics u x).rOdd
        + ((R.core x (sixHarmonics u x)).meanCoeff - R.κ * (sixHarmonics u x).t
            * (sixHarmonics u x).R₀ - 6 - R.β * R.cE) * (sixHarmonics u x).eStar
        - (R.core x (sixHarmonics u x)).projectionCost
        - (R.Vc + R.β * R.cE + R.CZ) * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U)
        + (R.core x (sixHarmonics u x)).Q₂ * (sixHarmonics u x).q 2
        - 21 * (R.core x (sixHarmonics u x)).G * lengthVariance x 1 * (sixHarmonics u x).U
        + (∑' i : ℕ, (R.core x (sixHarmonics u x)).tail
          (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
        + ∑' i : ℕ, (R.core x (sixHarmonics u x)).A (2 * i + 2)
          * (sixHarmonics u x).N (2 * i + 2) := rfl
  rw [hsum]
  rw [hR₀] at hproj
  clear hsum
  generalize (∑' i : ℕ, (R.core x (sixHarmonics u x)).tail
    (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4)) = S₁ at *
  generalize (∑' i : ℕ, (R.core x (sixHarmonics u x)).A (2 * i + 2)
    * (sixHarmonics u x).N (2 * i + 2)) = S₂ at *
  generalize (R.core x (sixHarmonics u x)).meanCoeff - R.κ * (sixHarmonics u x).t
    * (sixHarmonics u x).R₀ - 6 - R.β * R.cE = cm at *
  generalize ((R.core x (sixHarmonics u x)).H - 0.10 - 0.13 * ((sixHarmonics u x).x 0 - 1))
    * (sixHarmonics u x).rOdd = o at *
  have hU := h.U_nonneg
  linarith

/-- The diagonal terms of the seven-column tests, divided by `t` (`main.tex` lines 3820–3850). -/
theorem lastRow_diag_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 7) (τ : ℝ) :
    diagSquare u e x (sevenTest τ x) / (linkEnergy u - 6)
      ≤ correctionMass τ x * ((113 / 18) / (sixHarmonics u x).z
          + (203 / 18) * ((sixHarmonics u x).w / (sixHarmonics u x).z) + 161 / 36
          + (1309 / 18) * (sixHarmonics u x).eStar + (2240 / 81) * (sixHarmonics u x).q 2)
        + (272 / 9) * τ ^ 2 * spread x / (sixHarmonics u x).z := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  have hp : ∀ i, x i * (sevenTest τ x).p i = τ * (1 - x i) := fun i => by
    change x i * (τ * (1 / x i - 1)) = τ * (1 - x i)
    have := (hx i).ne'
    field_simp
  have h0 : ∑ i, x i * (sevenTest τ x).p i = 0 := by
    simp only [hp, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    norm_num
  have h2 : ∑ i, (x i * (sevenTest τ x).p i) ^ 2 = 7 * τ ^ 2 * spread x := by
    have h3 : ∀ i, (x i * (sevenTest τ x).p i) ^ 2 = τ ^ 2 * (x i - 1) ^ 2 := fun i => by
      rw [hp]; ring
    simp only [h3, ← Finset.mul_sum]
    rw [spread]
    ring
  have h := diagSquare_le hu hharm hF hs (T := sevenTest τ x)
    (show (1 : ℝ) ≤ 6 by norm_num) (show (6 : ℝ) - 1 ≤ 4.5 * (14 / 9) by norm_num) h0
  rw [h2, sevenTest_correction, show (sevenTest τ x).r = 6 from rfl,
    show (sevenTest τ x).kZ = 14 / 9 from rfl] at h
  rw [sixHarmonics_q (by norm_num), show (sixHarmonics u x).z
    = (linkEnergy u - 6) / firstHarmonicMass u from rfl, show (sixHarmonics u x).w
    = (1 - firstHarmonicMass u) / firstHarmonicMass u from rfl, show (sixHarmonics u x).eStar
    = ‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6) from rfl, div_le_iff₀ ht0]
  refine h.trans (le_of_eq ?_)
  generalize linkEnergy u - 6 = t at *
  field_simp
  ring

/-- **The comparison for the two last tests**, before the constants of a row are inserted
(`main.tex` lines 4134–4142). The hypothesis `hb` bounds `a + p_i`, and `c` bounds `1 + x_i`. -/
theorem lastRow_total (hu : IsStableLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {R : LastRow}
    (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x))
    (htr : 0 ≤ testTrace u e x (sevenTest R.τ x)) {b₁ c : ℝ}
    (hb : ∀ i, 0.58 ≤ 0.60 + R.τ * (1 / x i - 1) ∧ 0.60 + R.τ * (1 / x i - 1) ≤ b₁)
    (hB : 52.5 * R.β / 3.96 * b₁ ^ 2 ≤ 3.24) (hc : ∀ i, 1 + x i ≤ c) :
    R.β * (4 * (1 / (1 - 13 / 54 * (sixHarmonics u x).z)) - 2.898
          - 0.576 / 27 * (sixHarmonics u x).z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
          - R.β * (2.268 + 0.042 * (sixHarmonics u x).z)) * (spread x / (sixHarmonics u x).z)
        - R.δ + 0.285 * (sixHarmonics u x).eStar + 0.114 * (sixHarmonics u x).q 2
        + R.β * R.τ * (7 + 13 * (spread x / (sixHarmonics u x).z)
          - 6 * (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        + (0.1 * spread x * pairRatio x + 1.52 * (R.τ / c) * spread x
          + 0.828 * correctionMass R.τ x) / (sixHarmonics u x).z
        - R.β * (diagSquare u e x (sevenTest R.τ x) / (linkEnergy u - 6)) ≤ 0 := by
  have hu' : IsSmoothLink 6 k u := hu.toIsSmoothLink
  have ht0 : 0 < linkEnergy u - 6 := h.t_pos
  have hd : spread x ≤ 0.1176 := by
    have h1 : spread x ≤ R.dm := h.spread_le
    rcases hR with rfl | rfl
    · exact h1
    · exact h1.trans (by norm_num [rowII])
  have hβ : 0.425 ≤ R.β := by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hτ : 0 ≤ R.τ := by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hlo : ∀ i, 0 < x i := fun i => by
    refine lt_of_lt_of_le ?_ (h.lo_le i)
    rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hadm := lastRow_admissible hu' hu.harmonic hF hs ht hR h
  have hcore := core_comparison hu' hu.harmonic hF hs ht (by linarith) (T := sevenTest R.τ x)
    (P := R.params (sixHarmonics u x)) hadm
  have hsum := lastRow_sum_ge hu' hu.harmonic hF hs ht hR h
  have h3 := third_harmonic_core hu' hu.harmonic hF hs ht
  have hg := oddReserve_gain hu' hF hs h.sum_x hlo hd hβ hτ hb hB hc
  have hm : (sixHarmonics u x).m = spread x / (sixHarmonics u x).z := rfl
  have hz : (sixHarmonics u x).z = (linkEnergy u - 6) / firstHarmonicMass u := rfl
  have q3 : (sixHarmonics u x).q 3 = degreeMass u 3 / (linkEnergy u - 6) :=
    sixHarmonics_q (by norm_num)
  have M3 : (sixHarmonics u x).M 3 = weightedMass u 3 / (linkEnergy u - 6) :=
    (sixHarmonics_MN (by norm_num)).1
  -- the reserve of the odd part, divided by `t`
  have hg' : (0.1 * spread x * pairRatio x + 1.52 * (R.τ / c) * spread x
        + 0.828 * correctionMass R.τ x) / (sixHarmonics u x).z
      ≤ 26.25 * R.β * (oddReserve u e (sevenTest R.τ x) / (linkEnergy u - 6))
        + 0.308 * (1 - spreadGain x) * (spread x / (sixHarmonics u x).z)
        + 11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3)
        - 3.96 * (weightedPair u 1 / (linkEnergy u - 6)) := by
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hg ht0.le).trans (le_of_eq ?_))
    · rw [hz, div_div_eq_mul_div]
      ring
    · rw [hz, div_div_eq_mul_div, q3, M3]
      ring
  -- the core inequality with the numbers of the test
  have hcore' : (R.core x (sixHarmonics u x)).sum
        (fun j => contractionCost u j / (linkEnergy u - 6))
      + (26.25 * R.β * (oddReserve u e (sevenTest R.τ x) / (linkEnergy u - 6))
        - R.β * (diagSquare u e x (sevenTest R.τ x) / (linkEnergy u - 6)))
      + R.β * R.τ * (7 * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
        + 6 * ((sixHarmonics u x).m - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
      ≤ stressSum (sixHarmonics u x) := by
    have e1 : 5.25 * ((sevenTest R.τ x).r - 1) = 26.25 := by norm_num [sevenTest]
    have e2 : 5 * (sevenTest R.τ x).ρ = 7 := by rw [sevenTest_ρ]; norm_num
    have e3 : 2 * (sevenTest R.τ x).a * ((sevenTest R.τ x).r - 1) = 6 := by norm_num [sevenTest]
    rw [e1, e2, e3] at hcore
    have h4 : 0 ≤ R.β * testTrace u e x (sevenTest R.τ x) / (linkEnergy u - 6) :=
      div_nonneg (mul_nonneg (by linarith) htr) ht0.le
    refine le_trans (le_of_eq ?_) (hcore.trans (sub_le_self _ h4))
    change _ = (R.core x (sixHarmonics u x)).sum
        (fun j => contractionCost u j / (linkEnergy u - 6))
      + R.β * (26.25 * oddReserve u e (sevenTest R.τ x)
        - diagSquare u e x (sevenTest R.τ x)) / (linkEnergy u - 6)
      + R.β * R.τ * (7 * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
        + 6 * ((sixHarmonics u x).m - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
    ring
  -- the inequality for the third harmonic
  have h3' : stressSum (sixHarmonics u x) + 0.308 * (1 - spreadGain x) * (sixHarmonics u x).m
      + (11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3)
          - 3.96 * (weightedPair u 1 / (linkEnergy u - 6))) ≤ 0 := by
    refine le_trans (le_of_eq ?_) h3
    change -0.66 + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z)
        * (sixHarmonics u x).m
      + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd + 0.36 * (sixHarmonics u x).deltaPhi
      + _ + _ + _ = _
    ring
  have hwm : 0 ≤ R.β * R.τ * ((sixHarmonics u x).w * (spread x / (sixHarmonics u x).z)) := by
    have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
    exact mul_nonneg (mul_nonneg (by linarith) hτ)
      (mul_nonneg h.w_nonneg (div_nonneg hd0 h.z_pos.le))
  rw [LastRow.core_F₀, LastRow.core_F₁] at hsum
  rw [hm] at hsum hcore' h3'
  clear hcore hg h3 hadm hz q3 M3 hm
  linarith

set_option linter.unusedVariables false in
/-- **Appendix II.D.** Under (E.1), (E.13) and (E.17), the trace inequalities (E.20) imply (E.25a)
for `.08 ≤ d` (row I, `τ = .030`) and (E.25b) for `d < .08` (row II, `τ = .0475`). -/
theorem lastSums_nonpos {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    (h20 : ∀ τ : ℝ, τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08 →
      0 ≤ testTrace u e x (sevenTest τ x)) :
    (0.08 ≤ spread x → lastSumI x (sixScalars u x).z ≤ 0) ∧
      (spread x < 0.08 → lastSumII x (sixScalars u x).z ≤ 0) := by
  obtain ⟨hs, ht0, -⟩ := initial_scalars h1
  have ht : 6 < linkEnergy u := by linarith
  have hu' : IsSmoothLink 6 k u := hu.toIsSmoothLink
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hlo : ∀ i, 0 < x i := fun i => lt_trans (by norm_num) (h17.lt_x i)
  have hT : ∀ τ, 0 ≤ correctionMass τ x := fun τ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hlo i).le (sq_nonneg _)
  have hW := quotient_le (x := x) hu' hs ht
  constructor
  · intro _
    have h := rowI_region hu' hu.harmonic hF h1 h13 h17
    have hp := (lastRow_p_bounds (Or.inl rfl) h.lo_le h.le_hi).1 rfl
    have htot := lastRow_total hu hF hs ht (Or.inl rfl) h (h20 0.030 (Or.inl rfl)) (b₁ := 0.7575)
      (c := 2.84) (fun i => ?_) (by norm_num [rowI]) (fun i => ?_)
    · have hdiag := mul_le_mul_of_nonneg_left
        (lastRow_diag_le hu' hu.harmonic hF hs ht hlo h1.sum_x 0.030)
        (by norm_num : (0 : ℝ) ≤ 0.425)
      have hnum := lastDiag_I (z := (sixHarmonics u x).z) (T := correctionMass 0.030 x)
        (d := spread x) (e := (sixHarmonics u x).eStar) (q := (sixHarmonics u x).q 2)
        (W := (sixHarmonics u x).w / (sixHarmonics u x).z) (x₆ := x 6) h.z_pos (hT _) h.corr_le hd0
        h.e_nonneg (h.q_nonneg 2) (div_nonneg h.w_nonneg h.z_pos.le)
        (hW.trans (le_of_eq (by ring))) (h.lo_le 6)
      have htot' : 0.425 * (4 * (1 / (1 - 13 / 54 * (sixHarmonics u x).z)) - 2.898
            - 0.576 / 27 * (sixHarmonics u x).z) - 0.66
          + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
            - 0.425 * (2.268 + 0.042 * (sixHarmonics u x).z)) * (spread x / (sixHarmonics u x).z)
          - 0.00275 + 0.285 * (sixHarmonics u x).eStar + 0.114 * (sixHarmonics u x).q 2
          + 0.425 * 0.030 * (7 + 13 * (spread x / (sixHarmonics u x).z)
            - 6 * (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z))
          + (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
            + 0.828 * correctionMass 0.030 x) / (sixHarmonics u x).z
          - 0.425 * (diagSquare u e x (sevenTest 0.030 x) / (linkEnergy u - 6)) ≤ 0 := htot
      refine lastSum_I_of_total h.z_pos h.z_le hd0 (hT _) h.corr_le ?_
      have e1 : 4 / (1 - 13 / 54 * (sixHarmonics u x).z)
          = 4 * (1 / (1 - 13 / 54 * (sixHarmonics u x).z)) := by ring
      change 0.425 * (4 / (1 - 13 / 54 * (sixHarmonics u x).z) - 2.898
          - 0.576 / 27 * (sixHarmonics u x).z) - 0.66
          + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
            - 0.425 * (2.268 + 0.042 * (sixHarmonics u x).z)) * (spread x / (sixHarmonics u x).z)
          - 0.00275 + 0.425 * 0.030 * (7 + 13 * (spread x / (sixHarmonics u x).z))
          + (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
            + 0.828 * correctionMass 0.030 x) / (sixHarmonics u x).z
          - (2.669 * correctionMass 0.030 x + 0.01157 * spread x) / (sixHarmonics u x).z - 0.00358
          - 2.17 * correctionMass 0.030 x ≤ 0
      rw [e1]
      linarith
    · have h2 := hp i
      change 0 ≤ 0.030 * (1 / x i - 1) + 0.015 ∧ 0.030 * (1 / x i - 1) + 0.015 ≤ 0.1725 at h2
      change 0.58 ≤ 0.60 + 0.030 * (1 / x i - 1) ∧ 0.60 + 0.030 * (1 / x i - 1) ≤ 0.7575
      constructor
      · linarith [h2.1]
      · linarith [h2.2]
    · have h2 : x i ≤ 1.84 := h.le_hi i
      linarith
  · intro hd
    have h := rowII_region hu' hu.harmonic hF h1 h13 h17 hd
    have hp := (lastRow_p_bounds (Or.inr rfl) h.lo_le h.le_hi).2 rfl
    have htot := lastRow_total hu hF hs ht (Or.inr rfl) h (h20 0.0475 (Or.inr ⟨rfl, hd⟩))
      (b₁ := 0.708) (c := 2.693) (fun i => ?_) (by norm_num [rowII]) (fun i => ?_)
    · have hdiag := mul_le_mul_of_nonneg_left
        (lastRow_diag_le hu' hu.harmonic hF hs ht hlo h1.sum_x 0.0475)
        (by norm_num : (0 : ℝ) ≤ 0.48)
      have hnum := lastDiag_II (z := (sixHarmonics u x).z) (T := correctionMass 0.0475 x)
        (d := spread x) (e := (sixHarmonics u x).eStar) (q := (sixHarmonics u x).q 2)
        (W := (sixHarmonics u x).w / (sixHarmonics u x).z) (x₆ := x 6) h.z_pos (hT _) h.corr_le hd0
        h.e_nonneg (h.q_nonneg 2) (div_nonneg h.w_nonneg h.z_pos.le)
        (hW.trans (le_of_eq (by ring))) (h.lo_le 6)
      have htot' : 0.48 * (4 * (1 / (1 - 13 / 54 * (sixHarmonics u x).z)) - 2.898
            - 0.576 / 27 * (sixHarmonics u x).z) - 0.66
          + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
            - 0.48 * (2.268 + 0.042 * (sixHarmonics u x).z)) * (spread x / (sixHarmonics u x).z)
          - 0.0042 + 0.285 * (sixHarmonics u x).eStar + 0.114 * (sixHarmonics u x).q 2
          + 0.48 * 0.0475 * (7 + 13 * (spread x / (sixHarmonics u x).z)
            - 6 * (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z))
          + (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
            + 0.828 * correctionMass 0.0475 x) / (sixHarmonics u x).z
          - 0.48 * (diagSquare u e x (sevenTest 0.0475 x) / (linkEnergy u - 6)) ≤ 0 := htot
      refine lastSum_II_of_total h.z_pos h.z_le hd0 (hT _) h.corr_le ?_
      have e1 : 4 / (1 - 13 / 54 * (sixHarmonics u x).z)
          = 4 * (1 / (1 - 13 / 54 * (sixHarmonics u x).z)) := by ring
      change 0.48 * (4 / (1 - 13 / 54 * (sixHarmonics u x).z) - 2.898
          - 0.576 / 27 * (sixHarmonics u x).z) - 0.66
          + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
            - 0.48 * (2.268 + 0.042 * (sixHarmonics u x).z)) * (spread x / (sixHarmonics u x).z)
          - 0.0042 + 0.48 * 0.0475 * (7 + 13 * (spread x / (sixHarmonics u x).z))
          + (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
            + 0.828 * correctionMass 0.0475 x) / (sixHarmonics u x).z
          - (3.014 * correctionMass 0.0475 x + 0.0328 * spread x) / (sixHarmonics u x).z - 0.0053
          - 2.45 * correctionMass 0.0475 x ≤ 0
      rw [e1]
      linarith
    · have h2 := hp i
      change 0 ≤ 0.0475 * (1 / x i - 1) + 0.02 ∧ 0.0475 * (1 / x i - 1) + 0.02 ≤ 0.128 at h2
      change 0.58 ≤ 0.60 + 0.0475 * (1 / x i - 1) ∧ 0.60 + 0.0475 * (1 / x i - 1) ≤ 0.708
      constructor
      · linarith [h2.1]
      · linarith [h2.2]
    · have h2 : x i ≤ 1.693 := h.le_hi i
      linarith

end HarmonicMap
