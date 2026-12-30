module

public import HarmonicMap.SixSphere.SelfLRMultiplier
public import HarmonicMap.SixSphere.SelfLRBase
public import HarmonicMap.SixSphere.SelfLRPair
public import HarmonicMap.SixSphere.SelfLRIncident
public import HarmonicMap.SixSphere.SelfLRAverage

/-!
# The change in the cubic row cost

III.1.19, `main.tex` lines 8868–8905. Compute the cost at the
common shift directly. The identity includes the six pairs incident
to the last axis and holds at zero six-axis variance.
-/

open Finset

public section

namespace HarmonicMap

/-- **(LR)** before multiplication by `(35/22)/(49z)`. -/
theorem self_lr_cost {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (h₆ : x (Fin.last 6) < x 5) (hl : x (Fin.last 6) ≤ 0.16)
    (L p g : ℝ) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let F := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then
      L + p * (r i - r j) / (x i - x j) else L + p - 2 * g * x j / (x i + x j)
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let z := fun i : Fin 6 => x i.castSucc
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let H := fun i j => z i * z j / ((z i + 2 * z j) * (z j + 2 * z i))
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    let ℓ := x (Fin.last 6)
    let I := fun i => z i * ℓ / ((z i + 2 * ℓ) * (ℓ + 2 * z i))
    let a := L * spreadGain x
    let T := L ^ 2 - (L + p) ^ 2 + 2 * a * p - 2 * g ^ 2 * avg R +
      (3 * (L + p) + 6 * g - 2 * a) ^ 2 / 3 * avg H
    let S := ∑ i, I i * ((3 * L - 2 * a) * (z i - ℓ) + 3 * p * (z i - y)) ^ 2
    rowCost x F a + 7 * v * (6 * T - 2 * (L - a) * p - p ^ 2) + 1 / 3 * S =
      49 * spread x * L ^ 2 * (1 - spreadGain x) := by
  intro y r F v z R H W avg ℓ I a T S
  let B := fun i j => (x i - x j) ^ 2 * (L ^ 2 - 2 * a * L + 2 / 3 * a ^ 2) +
    a ^ 2 * (x i ^ 2 + x j ^ 2) / 3
  let C := fun i j => x i * ((x i - x j) * F i j - a * x i) ^ 2 / (x i + 2 * x j)
  let U := fun i j => B i j - (C i j + C j i)
  have hb : rowCost x F a + (∑ i, ∑ j ∈ Ioi i, U i j) =
      49 * spread x * L ^ 2 * (1 - spreadGain x) := self_lr_base hx hs F L
  have hz (i : Fin 6) : 0 < z i := (hx _).trans_lt (h₆.trans_le
    (hanti (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt)))
  have hne (i : Fin 6) : i.castSucc ≠ Fin.last 6 := (show i.castSucc < Fin.last 6 from i.isLt).ne
  have hz' : ∑ i, z i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold z y
    linarith only [hs]
  have hv : ∑ i, (z i - y) ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hfirst : (∑ i : Fin 6, ∑ j ∈ Ioi i, U i.castSucc j.castSucc) = 42 * v * T := by
    refine Eq.trans ?_ ((self_lr_average hx hs hl).2 (L ^ 2 - (L + p) ^ 2 + 2 * a * p)
      (2 * g ^ 2) ((3 * (L + p) + 6 * g - 2 * a) ^ 2 / 3))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hF (k l : Fin 6) : F k.castSucc l.castSucc =
        L + p - 2 * g * z l / (z k + z l) := ite_eq_right (not_or.mpr ⟨hne k, hne l⟩)
    have h := self_lr_pair (hz i) (hz j) (L + p) g a
    unfold U B C
    rw [hF i j, hF j i]
    dsimp only [z] at h ⊢
    rw [h]
    ring
  have hlast : (∑ i : Fin 6, U i.castSucc (Fin.last 6)) =
      7 * v * (-(2 * (L - a) * p) - p ^ 2) + 1 / 3 * S := by
    refine Eq.trans ?_ (self_lr_incident hz' hv ℓ L p a I)
    refine sum_congr rfl fun i _ => ?_
    let D := L * (z i - ℓ) + p * (z i - y)
    have hgap : ℓ < z i :=
      h₆.trans_le (hanti (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
    have hF : (x i.castSucc - x (Fin.last 6)) * F i.castSucc (Fin.last 6) = D := by
      simp only [F, r, eq_self, or_true, ite_true, ite_eq_right (hne i), sub_zero]
      rw [mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hgap.ne'), mul_comm _ L]
    have hF' : (x (Fin.last 6) - x i.castSucc) * F (Fin.last 6) i.castSucc = -D := by
      simp only [F, r, eq_self, true_or, ite_true, ite_eq_right (hne i)]
      rw [mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hgap.ne)]
      unfold D z ℓ
      ring
    unfold U B C
    rw [hF, hF']
    have h := self_lr_seventh (hz i) (hx (Fin.last 6)) D a
    dsimp only [z] at h
    rw [h]
    dsimp only [D, I, z, ℓ]
    ring
  rw [self_lr_split U, hfirst, hlast] at hb
  linarith only [hb]

end HarmonicMap
