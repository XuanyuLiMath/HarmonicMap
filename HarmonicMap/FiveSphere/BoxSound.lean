module

public import HarmonicMap.FiveSphere.BoxBounds

/-!
# Soundness of the five-sphere box test

`main.tex` lines 733–777 and 799–828: a pass of the test never rejects a box that contains the
parameters of some data, and it returns a valid lower bound for `t₁`. Hence the subdivision cannot
reject every box of a cover of the parameters.
-/

@[expose] public section

namespace HarmonicMap

/-- The last test (`main.tex` lines 761–770), with the actual `K` in place of `K ≥ 8`: if
`36 y + K η ≤ Y` and `W ≤ 24 (89 y / 50 + √(2 η y / 3))`, then `K W (75 W - 89 Y) ≤ 200 Y²` as
soon as `89 Y < 75 W`. -/
theorem le_of_moment_bound {y η K Y W : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hY : 36 * y + K * η ≤ Y) (hW : W ≤ 24 * (89 / 50 * y + √(2 * η * y / 3)))
    (h1 : 89 * Y < 75 * W) : K * W * (75 * W - 89 * Y) ≤ 200 * Y ^ 2 := by
  sorry

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ} {X : FiveBox} {s : ℕ}

/-- `c ≥ B_* / (N₀ H₀)`, in the form `(1 + η) B_* ≤ N₀ H₀` (`main.tex` lines 733–734). -/
theorem one_add_eta_mul_mass_le (h : FiveSphereData r ρ η ω y σ a t p g) :
    (1 + η) * (25 / 36 * (∑ i, √(σ i)) ^ 2) ≤ (5 + r) * (5 - 3 * r) := by
  have h1 := h.sq_sum_sqrt_le Finset.univ
  rw [h.sum_a, h.sum_t] at h1
  have h2 := h.omega_nonneg
  have h3 := h.r_nonneg
  nlinarith [mul_nonneg (show 0 ≤ 5 + r by linarith) h2]

/-- **`eq:etaaxis`** (`main.tex` lines 736–754) with arbitrary lower bounds `v ≤ 𝓑(σ_2, …, σ_6)`,
`b ≤ 𝓑(σ_1, …, σ_6)`, `q ≤ σ_1 + ⋯ + σ_5` and upper bounds `D ≥ H₀ - t₁`, `M ≥ N₀ H₀`. -/
theorem eta_axis (h : FiveSphereData r ρ η ω y σ a t p g) {v b q D M : ℝ} (hv0 : 0 ≤ v)
    (hb0 : 0 ≤ b) (hq0 : 0 ≤ q) (hD0 : 0 < D) (hM0 : 0 < M)
    (hv : v ≤ 25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2)
    (hb : b ≤ 25 / 36 * (∑ i, √(σ i)) ^ 2) (hq : q ≤ ∑ i : Fin 5, σ i.castSucc)
    (hD : 5 - 3 * r - t 0 ≤ D) (hM : (5 + r) * (5 - 3 * r) ≤ M) :
    a 0 + v / D * (1 + 16 * b * q / (6 * M * D)) * η ≤ 5 + r - v / D := by
  sorry

/-- The improved lower bound for `t₁` (`main.tex` lines 773–777). -/
theorem t_zero_ge (h : FiveSphereData r ρ η ω y σ a t p g) {Y : ℝ} (hY0 : 0 < Y) (hY : a 0 ≤ Y) :
    25 * σ 0 / (36 * Y) ≤ t 0 := by
  have h1 := h.gram_jacobi 0
  have h2 := h.eta_nonneg
  have h3 := mul_le_mul_of_nonneg_right hY (h.t_nonneg 0)
  have h4 := mul_nonneg h2 (h.sigma_nonneg 0)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `H₀ - t₁ > 0` (`main.tex` lines 709–711). -/
theorem t_zero_lt (h : FiveSphereData r ρ η ω y σ a t p g) : t 0 < 5 - 3 * r := by
  sorry

/-- **Soundness of one pass** (`main.tex` lines 703–777). If the parameters of some data lie in the
box `X` and `s` is a lower bound for `t₁`, the pass does not reject `X`, and it returns a lower
bound for `t₁`. -/
theorem pass_sound (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    ∃ s' : ℕ, X.pass s = some s' ∧ (s' : ℝ) ≤ boxUnit * t 0 := by
  sorry

/-- A box that contains the parameters of some data is not rejected. -/
theorem reject_eq_false (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (n : ℕ) :
    ∀ s : ℕ, (s : ℝ) ≤ boxUnit * t 0 → X.reject n s = false := by
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    obtain ⟨s', hs', hle⟩ := h.pass_sound hr hX hs
    rw [FiveBox.reject, hs']
    exact ih s' hle

end FiveSphereData

/-- The two halves of a box cover it (`main.tex` lines 811–813 and 827). -/
theorem FiveBox.Mem.halves {X : FiveBox} {r σ f : ℝ} (hX : X.Mem r σ f) :
    X.halves.1.Mem r σ f ∨ X.halves.2.Mem r σ f := by
  have key : ∀ (q : Bool) (A B : FiveBox × FiveBox),
      (A.1.Mem r σ f ∨ A.2.Mem r σ f) → (B.1.Mem r σ f ∨ B.2.Mem r σ f) →
      ((bif q then A else B).1.Mem r σ f ∨ (bif q then A else B).2.Mem r σ f) := by
    intro q A B hA hB
    cases q <;> simp [hA, hB]
  unfold FiveBox.halves
  refine key _ _ _ ?_ (key _ _ _ ?_ ?_)
  · rcases le_total (boxUnit * r) (((X.a + X.b) / 2 : ℕ) : ℝ) with hm | hm
    · exact Or.inl { hX with le_b := hm }
    · exact Or.inr { hX with a_le := hm }
  · rcases le_total (boxUnit * σ) (((X.l + X.u) / 2 : ℕ) : ℝ) with hm | hm
    · exact Or.inl { hX with le_u := hm }
    · exact Or.inr { hX with l_le := hm }
  · rcases le_total (boxUnit * f) ((((X.j + X.k) / 2 : ℕ) : ℝ) * r) with hm | hm
    · exact Or.inl { hX with le_k := hm }
    · exact Or.inr { hX with j_le := hm }

/-- **Soundness of the subdivision** (`main.tex` lines 823–828). -/
theorem FiveSphereData.clear_eq_false {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ}
    (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r) (n : ℕ) :
    ∀ X : FiveBox, X.Mem r (σ 0) (r - 7 * ρ) → FiveBox.clear n X = false := by
  induction n with
  | zero => intro X _; rfl
  | succ n ih =>
    intro X hX
    have h0 := h.reject_eq_false hr hX 4 0 (by
      rw [Nat.cast_zero]
      exact mul_nonneg boxUnit_pos.le (h.t_nonneg 0))
    rw [FiveBox.clear, h0, Bool.false_or, Bool.and_eq_false_iff]
    exact hX.halves.imp (ih _) (ih _)

end HarmonicMap
