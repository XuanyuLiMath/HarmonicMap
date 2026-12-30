module

public import HarmonicMap.SixSphere.SelfFinalRect
public import HarmonicMap.SixSphere.SelfFinalReduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity on one rectangle and one edge

III.8.6 of `main.tex`: the test `finalEdge` gives the positivity of the form in (8.11) plus `k B₁`
on the whole rectangle, for every choice of the dual variables.
-/

public section

namespace HarmonicMap

namespace FinalBox

variable (X : FinalBox) (p g : ℝ)

/-- Rewriting rules for the value of a polynomial formula. -/
macro "final_eval" : tactic => `(tactic| simp only [genZ, genT, genS, genW, genSS, genAA, genBB,
  genCMinus, genCPlus, genF, genN₁, genN₂, genP, genI, genJ, genK, genMinus, genPlus, genA, genD,
  genR, PairPoly.eval_add, PairPoly.eval_sub, PairPoly.eval_mul, PairPoly.eval_const,
  PairPoly.eval_varP, PairPoly.eval_varG])

/-- The real numbers in (8.15) are the values of the polynomials. -/
theorem eval_data :
    let κ : ℚ → ℝ := fun c => (c : ℝ)
    let c := PairPoly.const
    let P := PairPoly.varP
    let G := PairPoly.varG
    (X.genZ c P G).eval p g = X.genZ κ p g ∧ (X.genT c P G).eval p g = X.genT κ p g ∧
      (X.genS c P G).eval p g = X.genS κ p g ∧ (X.genW c P G).eval p g = X.genW κ p g ∧
      (X.genSS c P G).eval p g = X.genSS κ p g ∧ (X.genF c P G).eval p g = X.genF κ p g ∧
      (X.genAA c P G (genN₁ c P)).eval p g = X.genAA κ p g (genN₁ κ p) ∧
      (X.genAA c P G (X.genN₂ c P G)).eval p g = X.genAA κ p g (X.genN₂ κ p g) ∧
      (X.genBB c P G).eval p g = X.genBB κ p g ∧
      (X.genCMinus c P G).eval p g = X.genCMinus κ p g ∧
      (X.genCPlus c P G).eval p g = X.genCPlus κ p g := by
  intro κ c P G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> final_eval

end FinalBox

/-- The form increases with the coefficient `A`. -/
theorem finalForm_mono {x z σ U V e₁ e₂ e₃ g h Z T s w S A A' B C : ℝ} (hA : A ≤ A') :
    finalForm x z σ U V e₁ e₂ e₃ g h Z T s w S A B C ≤
      finalForm x z σ U V e₁ e₂ e₃ g h Z T s w S A' B C := by
  unfold finalForm
  linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg x)]

/-- One index of the finite check, in real numbers: the chord, and the form for both signs and both
entries of the maximum. -/
theorem finalIndex_sound {X : FinalBox} {i j : ℕ} {Z T s w S A₁ A₂ B Cm Cp F : PairPoly}
    (h : finalIndex X i j Z T s w S A₁ A₂ B Cm Cp F = true) :
    let v := fun q : PairPoly => rowsDot (bernFour X.p₀ X.p₁ i) (bernTwo X.g₀ X.g₁ j) q.rows
    finalChord X (v F) = true ∧ ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → 20 * x ^ 2 + 280 * z ^ 2 = 1 →
      ∀ U V e₁ e₂ e₃ : ℝ, ∀ A, A = A₁ ∨ A = A₂ →
        0 < finalForm x z (-1) U V e₁ e₂ e₃ (v PairPoly.varG)
            (v (PairPoly.varP * PairPoly.varG)) (v Z) (v T) (v s) (v w) (v S) (v A) (v B) (v Cm) ∧
          0 < finalForm x z 1 U V e₁ e₂ e₃ (v PairPoly.varG)
            (v (PairPoly.varP * PairPoly.varG)) (v Z) (v T) (v s) (v w) (v S) (v A) (v B) (v Cp) := by
  intro v
  rw [finalIndex] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hZ, hT⟩, hs⟩, hg⟩, hd⟩, hF⟩, hm⟩, hp⟩ := h
  refine ⟨hF, fun x z hx hz hxz U V e₁ e₂ e₃ A hA => ?_⟩
  have hle : (if v A₁ ≤ v A₂ then v A₁ else v A₂) ≤ v A := by
    split_ifs with hc <;> rcases hA with rfl | rfl
    · exact le_rfl
    · exact hc
    · exact (not_le.mp hc).le
    · exact le_rfl
  have hle' : (((if v A₁ ≤ v A₂ then v A₁ else v A₂ : ℚ)) : ℝ) ≤ (v A : ℝ) := Rat.cast_le.mpr hle
  have h₁ := finalSign_sound hm hZ hT hs hg hd rfl hx hz hxz U V e₁ e₂ e₃
  have h₂ := finalSign_sound hp hZ hT hs hg hd rfl hx hz hxz U V e₁ e₂ e₃
  have hpg : ((v (PairPoly.varP * PairPoly.varG) : ℚ) : ℝ) =
      (v PairPoly.varP : ℝ) * (v PairPoly.varG : ℝ) := by
    rw [← Rat.cast_mul]
    exact congrArg _ (rowsDot_mul _ _ _ _ i j)
  rw [hpg]
  rw [Rat.cast_neg, Rat.cast_one] at h₁
  rw [Rat.cast_one] at h₂
  exact ⟨h₁.trans_le (finalForm_mono hle'), h₂.trans_le (finalForm_mono hle')⟩

/-- The value of the function in (FE2) is at least every number below all its affine pieces. -/
theorem self_final_le_fe {c z : ℝ} (h₁ : c ≤ 65 * (z - 0.01) - 1.54)
    (h₂ : c ≤ 26 * (z - 0.02) - 0.89) (h₃ : c ≤ (114 / 7) * (z - 0.04) - 0.37)
    (h₄ : c ≤ 6.8 * (z - 0.075) + 0.20) (h₅ : c ≤ (10 / 3) * (z - 0.125) + 0.54)
    (h₆ : c ≤ 1.6 * (z - 0.20) + 0.79) (h₇ : c ≤ 0.72 * (z - 0.35) + 1.03)
    (h₈ : c ≤ 0.35 * (z - 0.60) + 1.21) (h₉ : c ≤ 1.35) : c ≤ selfFEValue z :=
  le_min h₁ (le_min h₂ (le_min h₃ (le_min h₄ (le_min h₅ (le_min h₆ (le_min h₇ (le_min h₈ h₉)))))))

/-- The finite check on one edge: the chord is below the function in (FE2), and the form is positive
on the whole rectangle for both signs and both entries of the maximum. -/
theorem finalEdge_sound {X : FinalBox} (h : finalEdge X = true) {u r : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let κ : ℚ → ℝ := fun c => (c : ℝ)
    let p : ℝ := u * X.p₀ + (1 - u) * X.p₁
    let g : ℝ := r * X.g₀ + (1 - r) * X.g₁
    X.f₀ + X.f₁ * X.genF κ p g ≤ selfFEValue (X.genF κ p g) ∧
      ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → 20 * x ^ 2 + 280 * z ^ 2 = 1 → ∀ U V e₁ e₂ e₃ : ℝ,
        ∀ n, n = FinalBox.genN₁ κ p ∨ n = X.genN₂ κ p g →
        0 < finalForm x z (-1) U V e₁ e₂ e₃ g (p * g) (X.genZ κ p g) (X.genT κ p g) (X.genS κ p g)
            (X.genW κ p g) (X.genSS κ p g) (X.genAA κ p g n) (X.genBB κ p g)
            (X.genCMinus κ p g) ∧
          0 < finalForm x z 1 U V e₁ e₂ e₃ g (p * g) (X.genZ κ p g) (X.genT κ p g) (X.genS κ p g)
            (X.genW κ p g) (X.genSS κ p g) (X.genAA κ p g n) (X.genBB κ p g)
            (X.genCPlus κ p g) := by
  intro κ p g
  rw [finalEdge] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨dZ, dT⟩, ds⟩, dw⟩, dS⟩, dA⟩, dA'⟩, dB⟩, dm⟩, dp⟩, dF⟩, hI⟩ := h
  have hu₁ : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have hr₁ : 0 ≤ 1 - r := sub_nonneg.mpr hr'
  have hb (q : PairPoly) (hq : q.degOk = true) : q.eval p g = bernSum u (1 - u) r (1 - r)
      (fun i j => (rowsDot (bernFour X.p₀ X.p₁ i) (bernTwo X.g₀ X.g₁ j) q.rows : ℝ)) :=
    PairPoly.eval_bern X.p₀ X.p₁ X.g₀ X.g₁ u r q hq
  obtain ⟨vZ, vT, vs, vw, vS, vF, vA, vA', vB, vm, vp⟩ := X.eval_data p g
  have eg := hb PairPoly.varG (by decide)
  rw [PairPoly.eval_varG] at eg
  have eh := hb (PairPoly.varP * PairPoly.varG) (by decide +kernel)
  rw [PairPoly.eval_mul, PairPoly.eval_varP, PairPoly.eval_varG] at eh
  have eZ := vZ.symm.trans (hb _ dZ)
  have eT := vT.symm.trans (hb _ dT)
  have es := vs.symm.trans (hb _ ds)
  have ew := vw.symm.trans (hb _ dw)
  have eS := vS.symm.trans (hb _ dS)
  have eF := vF.symm.trans (hb _ dF)
  have eA := vA.symm.trans (hb _ dA)
  have eA' := vA'.symm.trans (hb _ dA')
  have eB := vB.symm.trans (hb _ dB)
  have em := vm.symm.trans (hb _ dm)
  have ep := vp.symm.trans (hb _ dp)
  constructor
  · have hc (a b : ℝ) (hab : ∀ i < 5, ∀ j < 3, (X.f₀ : ℝ) + X.f₁ * (rowsDot (bernFour X.p₀ X.p₁ i)
        (bernTwo X.g₀ X.g₁ j) (X.genF PairPoly.const PairPoly.varP PairPoly.varG).rows : ℝ) ≤
        a * (rowsDot (bernFour X.p₀ X.p₁ i) (bernTwo X.g₀ X.g₁ j)
          (X.genF PairPoly.const PairPoly.varP PairPoly.varG).rows : ℝ) + b) :
        X.f₀ + X.f₁ * X.genF κ p g ≤ a * X.genF κ p g + b := by
      have h₀ := bernSum_nonneg hu hu₁ hr hr₁ (F := fun i j =>
        (rowsDot (bernFour X.p₀ X.p₁ i) (bernTwo X.g₀ X.g₁ j)
          (X.genF PairPoly.const PairPoly.varP PairPoly.varG).rows : ℝ) * (a - X.f₁) + (b - X.f₀))
        (fun i hi j hj => by linarith only [hab i hi j hj])
      rw [bernSum_add, bernSum_mul, bernSum_const, ← eF] at h₀
      linarith only [h₀]
    have hs (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < 3) :=
      finalChord_sound (finalIndex_sound (hI i hi j hj)).1
    refine self_final_le_fe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hc 65 (-65 / 100 - 154 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).1]).trans_eq (by ring)
    · exact (hc 26 (-52 / 100 - 89 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.1]).trans_eq (by ring)
    · exact (hc (114 / 7) (-(114 / 7) * (4 / 100) - 37 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.1]).trans_eq (by ring)
    · exact (hc (68 / 10) (-(68 / 10) * (75 / 1000) + 20 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.1]).trans_eq (by ring)
    · exact (hc (10 / 3) (-(10 / 3) * (125 / 1000) + 54 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.2.1]).trans_eq (by ring)
    · exact (hc (16 / 10) (-(16 / 10) * (20 / 100) + 79 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.2.2.1]).trans_eq (by ring)
    · exact (hc (72 / 100) (-(72 / 100) * (35 / 100) + 103 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.2.2.2.1]).trans_eq (by ring)
    · exact (hc (35 / 100) (-(35 / 100) * (60 / 100) + 121 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.2.2.2.2.1]).trans_eq (by ring)
    · exact (hc 0 (135 / 100) fun i hi j hj => by
        linarith only [(hs i hi j hj).2.2.2.2.2.2.2.2]).trans_eq (by ring)
  · intro x z hx hz hxz U V e₁ e₂ e₃ n hn
    rcases hn with rfl | rfl
    · rw [eg, eh, eZ, eT, es, ew, eS, eA, eB, em, ep, finalForm_bern, finalForm_bern]
      exact ⟨bernSum_pos hu hu₁ hr hr₁ (by ring) (by ring) fun i hi j hj =>
          ((finalIndex_sound (hI i hi j hj)).2 x z hx hz hxz U V e₁ e₂ e₃ _ (Or.inl rfl)).1,
        bernSum_pos hu hu₁ hr hr₁ (by ring) (by ring) fun i hi j hj =>
          ((finalIndex_sound (hI i hi j hj)).2 x z hx hz hxz U V e₁ e₂ e₃ _ (Or.inl rfl)).2⟩
    · rw [eg, eh, eZ, eT, es, ew, eS, eA', eB, em, ep, finalForm_bern, finalForm_bern]
      exact ⟨bernSum_pos hu hu₁ hr hr₁ (by ring) (by ring) fun i hi j hj =>
          ((finalIndex_sound (hI i hi j hj)).2 x z hx hz hxz U V e₁ e₂ e₃ _ (Or.inr rfl)).1,
        bernSum_pos hu hu₁ hr hr₁ (by ring) (by ring) fun i hi j hj =>
          ((finalIndex_sound (hI i hi j hj)).2 x z hx hz hxz U V e₁ e₂ e₃ _ (Or.inr rfl)).2⟩

/-- The linear form of `SelfFinalReduce` on an edge is the form of the finite check, if the value of
the function in (FE2) is replaced by the chord. -/
theorem selfPLinear_eq_finalForm (X : FinalBox) (p g n x z U V e₁ e₂ e₃ : ℝ)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) :
    let κ : ℚ → ℝ := fun c => (c : ℝ)
    let F := fun σ => selfPLinear p g (X.genR κ p g) X.L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁
      X.e₂ (X.t₀ + X.t₁ * p) (X.q₀ + X.q₁ * g) (X.f₀ + X.f₁ * X.genF κ p g) n X.k (g * x ^ 2)
      (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃
    let G := fun σ C => finalForm x z σ U V e₁ e₂ e₃ g (p * g) (X.genZ κ p g) (X.genT κ p g)
      (X.genS κ p g) (X.genW κ p g) (X.genSS κ p g) (X.genAA κ p g n) (X.genBB κ p g) C
    F (-1) = G (-1) (X.genCMinus κ p g) ∧ F 1 = G 1 (X.genCPlus κ p g) := by
  intro κ F G
  let R := X.genR κ p g
  have hA : X.genA κ p g = selfPA p g R X.L := by
    unfold FinalBox.genA FinalBox.genD selfPA R κ; push_cast; ring
  have hT : X.genT κ p g = (X.t₀ + X.t₁ * p) * selfPA p g R X.L := by
    unfold FinalBox.genT; rw [hA]
  have hS : X.genS κ p g = selfPS p g R X.L := by
    unfold FinalBox.genS selfPS κ; rw [hA]; push_cast; ring
  have hZ : X.genZ κ p g = selfPZ p g R X.L := by
    unfold FinalBox.genZ selfPZ R κ; push_cast; ring
  have hW : X.genW κ p g = p ^ 2 * selfPA p g R X.L := by
    unfold FinalBox.genW; rw [hA]; ring
  have hU : X.genSS κ p g = (1.094 + 0.117 * p) * g + 0.148 * p *
      ((X.t₀ + X.t₁ * p) * selfPA p g R X.L) := by
    unfold FinalBox.genSS κ; rw [hT]; push_cast; ring
  have hK : X.genK κ p g = selfPK p g R X.L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
      (X.t₀ + X.t₁ * p) (X.q₀ + X.q₁ * g) := by
    unfold FinalBox.genK selfPK
    dsimp only
    rw [hT, hA]
    unfold FinalBox.genD R κ
    push_cast
    ring
  have hI : X.genI κ p g - n = selfPI p g R X.L (X.q₀ + X.q₁ * g) (X.f₀ + X.f₁ * X.genF κ p g) n := by
    unfold FinalBox.genI selfPI
    dsimp only
    rw [hA]
    unfold R κ
    push_cast
    ring
  have hJ : X.genJ κ p g = selfPJ p g R X.L := by
    unfold FinalBox.genJ selfPJ R κ; push_cast; ring
  have hM : X.genMinus κ p g = selfPMinus p g R X.L := by
    unfold FinalBox.genMinus selfPMinus R κ; push_cast; ring
  have hP : X.genPlus κ p g = selfPPlus p g R X.L := by
    unfold FinalBox.genPlus selfPPlus R κ; push_cast; ring
  let P := selfPK p g R X.L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂ (X.t₀ + X.t₁ * p)
      (X.q₀ + X.q₁ * g) + X.k * (-0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 +
      0.0024 * X.L + (0.0241 + 0.0104 * X.L) * R) + 0.0253 * selfPS p g R X.L -
      (0.000893 + 0.000868 * p) * g
  have hPP : X.genP κ p g = P := by
    unfold FinalBox.genP
    dsimp only
    rw [hK, hS]
    unfold P R κ
    push_cast
    ring
  have hAA : X.genAA κ p g n = 20 * P + g * (selfPI p g R X.L (X.q₀ + X.q₁ * g)
      (X.f₀ + X.f₁ * X.genF κ p g) n + X.k * (0.35175 + 0.04068 * X.L)) := by
    unfold FinalBox.genAA; rw [hPP, hI]; unfold κ; push_cast; ring
  have hBB : X.genBB κ p g = 280 * P + g * (selfPJ p g R X.L + 6.45 * X.k) := by
    unfold FinalBox.genBB; rw [hPP, hJ]; unfold κ; push_cast; ring
  have hCm : X.genCMinus κ p g = g * (selfPMinus p g R X.L - 2.58 * X.k) := by
    unfold FinalBox.genCMinus; rw [hM]; unfold κ; push_cast; ring
  have hCp : X.genCPlus κ p g = g * (selfPPlus p g R X.L + 2.58 * X.k) := by
    unfold FinalBox.genCPlus; rw [hP]; unfold κ; push_cast; ring
  unfold F G
  dsimp only
  rw [hCm, hCp, hAA, hBB, hU, hW, hZ, hS, hT]
  unfold selfPLinear finalForm P
  dsimp only
  generalize selfPK p g R X.L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂ (X.t₀ + X.t₁ * p)
      (X.q₀ + X.q₁ * g) = K₀
  generalize selfPS p g R X.L = S₀
  generalize selfPA p g R X.L = A₀
  generalize selfPZ p g R X.L = Z₀
  generalize selfPI p g R X.L (X.q₀ + X.q₁ * g) (X.f₀ + X.f₁ * X.genF κ p g) n = I₀
  generalize selfPJ p g R X.L = J₀
  generalize selfPMinus p g R X.L = M₀
  generalize selfPPlus p g R X.L = P₀
  constructor
  · linear_combination (-(K₀ + X.k * (-0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 +
      0.0024 * X.L + (0.0241 + 0.0104 * X.L) * R) + 0.0253 * S₀ -
      (0.000893 + 0.000868 * p) * g)) * hxz
  · linear_combination (-(K₀ + X.k * (-0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 +
      0.0024 * X.L + (0.0241 + 0.0104 * X.L) * R) + 0.0253 * S₀ -
      (0.000893 + 0.000868 * p) * g)) * hxz

end HarmonicMap
