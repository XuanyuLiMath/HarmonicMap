module

public import HarmonicMap.SixSphere.SelfCenteredFrameSum
public import HarmonicMap.SixSphere.SelfCenteredMoments
public import HarmonicMap.SixSphere.SelfG8Moments
public import HarmonicMap.SixSphere.SelfG8Trial
public import HarmonicMap.SixSphere.SelfG8Square
public import HarmonicMap.SixSphere.SelfG8Lower

/-!
# The normalized centered trial for (G8)

III.1.15, `main.tex` lines 8120–8149. The variance of the first six
axes is positive at the proposed spread. Use the trial with scale
.0174 divided by its square root. No division by the last axis occurs.
-/

public section

namespace HarmonicMap

/-- Admissibility and the lower bound for the contribution of the trial to (J4). -/
theorem self_g_eight_choice {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (hX : x 0 ≤ 1.89) (hd : 0.25 ≤ spread x)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) :
    let y := (7 - x (Fin.last 6)) / 6
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let L := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
    ∃ (p : Fin 7 → ℝ) (τ : ℝ), (∀ i, -0.026 ≤ p i) ∧ (∀ i, p i ≤ 0.10) ∧ 0 ≤ τ ∧
      (∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - y) / x i.castSucc) ∧
      p (Fin.last 6) = 0 ∧ (∑ i, max (x i * p i) 0 ≤ 0.065) ∧
      τ * (y - x 5) ≤ 0.0421 ∧ 0 ≤ τ * L ∧ τ * L ≤ 0.0564 ∧
      let T := ∑ i, x i * p i ^ 2
      T ≤ 0.00425 ∧
        0.0621 + 1.02 * (τ * L) ^ 2 + 0.0409 * (τ * L) ≤
          0.02797 + 0.055 * (spread x * pairRatio x) +
            ((8.30 * τ - 11.42 * τ ^ 2 + 0.015 * 0.62) * v - 1.69 * T +
              0.308 * τ * (B + (y - 1) * L)) := by
  intro y v r L B
  let x' := fun i : Fin 6 => x i.castSucc
  have hy : 6.8 / 6 ≤ y := by unfold y; linarith only [hl]
  have hy' : y ≤ 7 / 6 := by unfold y; linarith only [hx (Fin.last 6)]
  have hv : 1 / 12 ≤ v := by
    have ha := mul_nonneg (hx (Fin.last 6)) (show 0 ≤ 2 - x (Fin.last 6) by linarith only [hl])
    unfold v
    linarith only [ha, hd]
  have h₅ (i : Fin 6) : x 5 ≤ x' i :=
    hanti (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt)
  have hx' (i) : 0.45 ≤ x' i := h₆.trans (h₅ i)
  have hs' : ∑ i, x' i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold x' y
    linarith only [hs]
  have hr : ∑ i, r i = 0 := by
    change ∑ i, (x' i - y) = 0
    rw [Finset.sum_sub_distrib, hs', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  have hr' : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hmin : 0 ≤ y - x 5 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₅ i
    rw [hs', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith only [h]
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => le_max_right _ _
  obtain ⟨hL', hB, hsq⟩ := self_g_eight_moments hr hr'
  have hmin' : (y - x 5) ^ 2 ≤ 35 * v / 6 := by
    rw [sub_sq_comm]
    exact hsq 5
  let τ := 0.0174 / Real.sqrt v
  obtain ⟨ht, ht', htv, htL, htm, htv'⟩ := self_g_eight_trial hv hL hL' hmin hmin'
  let p : Fin 7 → ℝ := Fin.lastCases 0 (fun i => -τ * (x' i - y) / x' i)
  have hp (i : Fin 6) : p i.castSucc = -τ * (x' i - y) / x' i := by
    simp only [p, Fin.lastCases_castSucc]
  have hp₇ : p (Fin.last 6) = 0 := by simp only [p, Fin.lastCases_last]
  have hentry (i : Fin 7) : -0.026 ≤ p i ∧ p i ≤ 0.10 := by
    induction i using Fin.lastCases with
    | last => rw [hp₇]; norm_num
    | cast i =>
      rw [hp]
      exact self_g_eight_entry (hx' i) ((hanti (Fin.zero_le _)).trans hX) hy hy' ht ht'
  have hP : (∑ i, max (x i * p i) 0) = τ * L :=
    (self_centered_moments hanti hs h₆ hl ht hp hp₇ 1).2.1
  have hT : (∑ i, x i * p i ^ 2) ≤ 0.00425 := by
    rw [Fin.sum_univ_castSucc, hp₇, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    simp only [hp]
    exact self_g_eight_square hx' hs' hr' hy hy' hv htv
  have hR := (self_centered_frame_sum hx hs hanti hX h₆ hl ht hp hp₇).1
  exact ⟨p, τ, fun i => (hentry i).1, fun i => (hentry i).2, ht, hp, hp₇,
    hP.le.trans (htL.trans (by norm_num)), htm, mul_nonneg ht hL, htL, hT,
    self_g_eight_lower ht ht' htv htv' hv hy hL hB hR hT⟩

end HarmonicMap
