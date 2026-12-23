module

public import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# Symmetric trace-free families of vectors

The linear algebra of `main.tex` lines 2774–2792. A family `B i j` of target vectors, symmetric and
trace-free in `i, j`, stands for the Hessian `∇du` in an orthonormal tangent frame, and an
orthogonal family `Z i` for the columns of `du`. `sum_sq_inner_traceFree_le` bounds
`∑_j (∑_i ⟨Z_i, B_ij⟩)²`, which is `|∇|∇u|²|² / 4`: it is the estimate of the operator `L Lᵗ` of the
paper, where `1/2` and `1/2 - 1/d` come from the trace-free symmetrization. `exists_traceFree_frame`
produces such families from the ambient second derivative.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **Bessel** for an orthogonal family; zero vectors contribute `0`. -/
theorem sum_sq_inner_div_normSq_le {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype ι] {Z : ι → F} (hZ : ∀ i j, i ≠ j → ⟪Z i, Z j⟫ = 0) (x : F) :
    ∑ i, ⟪Z i, x⟫ ^ 2 / ‖Z i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  -- the projection `y` of `x` on the span of the family
  set c : ι → ℝ := fun i => ⟪Z i, x⟫ / ‖Z i‖ ^ 2 with hc
  set y : F := ∑ i, c i • Z i with hy
  have hZy : ∀ i, ⟪Z i, y⟫ = c i * ‖Z i‖ ^ 2 := fun i => by
    rw [hy, inner_sum, Finset.sum_eq_single i
      (fun j _ hj => by rw [inner_smul_right, hZ i j hj.symm, mul_zero]) (by simp),
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hterm : ∀ i, c i * ⟪Z i, x⟫ = ⟪Z i, x⟫ ^ 2 / ‖Z i‖ ^ 2 := fun i => by
    simp only [hc]; ring
  have hterm' : ∀ i, c i * (c i * ‖Z i‖ ^ 2) = ⟪Z i, x⟫ ^ 2 / ‖Z i‖ ^ 2 := fun i => by
    rcases eq_or_ne (Z i) 0 with h | h
    · simp [hc, h]
    · have : ‖Z i‖ ^ 2 ≠ 0 := by positivity
      simp only [hc]; field_simp
  have h1 : ⟪x, y⟫ = ∑ i, ⟪Z i, x⟫ ^ 2 / ‖Z i‖ ^ 2 := by
    rw [hy, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, real_inner_comm, hterm]
  have h2 : ‖y‖ ^ 2 = ∑ i, ⟪Z i, x⟫ ^ 2 / ‖Z i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hy]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, hZy, hterm']
  have h3 := norm_sub_sq_real x y
  have h4 := sq_nonneg ‖x - y‖
  linarith

/-- Cauchy–Schwarz for one row of a symmetric trace-free matrix: the trace-free symmetrization of
`e_l ⊗ v` has squared norm `|v|² / 2 + (1/2 - 1/d) v_l²`. -/
theorem sq_sum_symm_traceFree_le {d : ℕ} (hd : 0 < d) {β : Fin d → Fin d → ℝ}
    (hβ : ∀ i j, β i j = β j i) (htr : ∑ i, β i i = 0) (l : Fin d) (v : Fin d → ℝ) :
    (∑ j, β l j * v j) ^ 2
      ≤ (1 / 2 * ∑ j, v j ^ 2 + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2) * ∑ i, ∑ j, β i j ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  -- the trace-free symmetrization of `e_l ⊗ v`
  set T : Fin d → Fin d → ℝ := fun i j => (if i = l then v j / 2 else 0)
    + (if j = l then v i / 2 else 0) - (if i = j then v l / d else 0) with hT
  have h1 : ∑ i, ∑ j, β i j * T i j = ∑ j, β l j * v j := by
    have e : ∀ i j, β i j * T i j = (if i = l then β i j * v j / 2 else 0)
        + (if j = l then β i j * v i / 2 else 0) - (if i = j then β i j * (v l / d) else 0) :=
      fun i j => by simp only [hT]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e1 : ∑ i, ∑ j, (if i = l then β i j * v j / 2 else 0) = ∑ j, β l j * v j / 2 := by
      rw [Finset.sum_comm]; simp
    have e2 : ∑ i, β i l * v i / 2 = ∑ j, β l j * v j / 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hβ i l]
    rw [e1, e2, ← Finset.sum_mul, htr, zero_mul, sub_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, T i j ^ 2 = 1 / 2 * ∑ j, v j ^ 2 + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2 := by
    have e : ∀ i j, T i j ^ 2 = (if i = l then v j ^ 2 / 4 else 0)
        + (if j = l then v i ^ 2 / 4 else 0) + (if i = j then v l ^ 2 / (d : ℝ) ^ 2 else 0)
        + (if j = l then (if i = l then v l ^ 2 / 2 - 2 * v l ^ 2 / d else 0) else 0) :=
      fun i j => by
        simp only [hT]
        by_cases hi : i = l <;> by_cases hj : j = l
        · subst hi; subst hj; simp; field_simp; ring
        · have : ¬ i = j := fun h => hj (h ▸ hi)
          simp [hi, hj]
          have : ¬ l = j := fun h => hj h.symm
          simp [this]; ring
        · have : ¬ i = j := fun h => hi (h.trans hj)
          simp [hi, hj]; ring
        · by_cases hij : i = j
          · simp [hj, hij]; ring
          · simp [hi, hj, hij]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have e1 : ∑ i, ∑ j, (if i = l then v j ^ 2 / 4 else 0) = ∑ j, v j ^ 2 / 4 := by
      rw [Finset.sum_comm]; simp
    rw [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div]
    simp only [nsmul_eq_mul]
    field_simp; ring
  -- Cauchy–Schwarz
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
    (fun p : Fin d × Fin d => β p.1 p.2) (fun p => T p.1 p.2)
  simp only [Finset.sum_product] at h3
  rw [h1, h2] at h3
  linarith

/-- **The estimate of `L Lᵗ`** (`main.tex` lines 2776–2792) for the weights `p + r |Z_l|²`. With
`p = b |∇u|²`, `r = 2` it gives (E.A5), and with `p = 1`, `r = 0` the inequality
`|∇|∇u||² ≤ (1 - 1/d) |∇du|²`. -/
theorem sum_sq_inner_traceFree_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Z : Fin d → F} {B : Fin d → Fin d → F}
    (hZ : ∀ i j, i ≠ j → ⟪Z i, Z j⟫ = 0) (hB : ∀ i j, B i j = B j i) (htr : ∑ i, B i i = 0)
    {p r m : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hm : ∀ l, ‖Z l‖ ^ 2 / (p + r * ‖Z l‖ ^ 2) ≤ m) :
    ∑ j, (∑ i, ⟪Z i, B i j⟫) ^ 2
      ≤ (1 / 2 * ∑ l, ‖Z l‖ ^ 2 / (p + r * ‖Z l‖ ^ 2) + (1 / 2 - 1 / (d : ℝ)) * m)
        * (p * ∑ i, ∑ j, ‖B i j‖ ^ 2 + r * ∑ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2) := by
  set v : Fin d → ℝ := fun j => ∑ i, ⟪Z i, B i j⟫ with hv
  set S := ∑ j, v j ^ 2 with hS
  set N : Fin d → ℝ := fun l => ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 with hN
  set R := p * ∑ i, ∑ j, ‖B i j‖ ^ 2 + r * ∑ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2 with hR
  set w : Fin d → ℝ := fun l => ‖Z l‖ ^ 2 / (p + r * ‖Z l‖ ^ 2) with hw
  have hd' : (0 : ℝ) ≤ 1 / 2 - 1 / (d : ℝ) := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hlam : ∀ l, 0 < p + r * ‖Z l‖ ^ 2 := fun l => by positivity
  have hw0 : ∀ l, 0 ≤ w l := fun l => by simp only [hw]; have := hlam l; positivity
  have hS0 : 0 ≤ S := by positivity
  have hN0 : ∀ l, 0 ≤ N l := fun l => by simp only [hN]; positivity
  -- the sum as `∑ t`
  set t : Fin d → ℝ := fun l => ∑ j, ⟪Z l, B l j⟫ * v j with ht
  have hSt : S = ∑ l, t l := by
    simp only [hS, ht]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sq]
  -- each term
  have hterm : ∀ l, t l ^ 2 ≤ (1 / 2 * S + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2) * N l := fun l =>
    sq_sum_symm_traceFree_le (by omega) (β := fun i j => ⟪Z l, B i j⟫)
      (fun i j => by rw [hB i j]) (by rw [← inner_sum, htr, inner_zero_right]) l v
  -- the weighted sum of the `N l`
  have hBessel : ∑ l, (p + r * ‖Z l‖ ^ 2) * (N l / ‖Z l‖ ^ 2) ≤ R := by
    have h1 : ∀ l, (p + r * ‖Z l‖ ^ 2) * (N l / ‖Z l‖ ^ 2)
        ≤ p * ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 / ‖Z l‖ ^ 2 + r * ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 := by
      intro l
      have e1 : N l / ‖Z l‖ ^ 2 = ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 / ‖Z l‖ ^ 2 := by
        simp only [hN, Finset.sum_div]
      have e2 : ‖Z l‖ ^ 2 * (N l / ‖Z l‖ ^ 2) ≤ N l := by
        rcases eq_or_ne (‖Z l‖ ^ 2) 0 with h | h
        · rw [h, zero_mul]; exact hN0 l
        · rw [mul_div_cancel₀ _ h]
      rw [← e1, add_mul, mul_assoc r]
      have := mul_le_mul_of_nonneg_left e2 hr
      simp only [hN] at this ⊢
      linarith
    refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR]
    have h2 : ∑ l, ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 / ‖Z l‖ ^ 2 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => sum_sq_inner_div_normSq_le hZ (B i j)
    have h3 : ∑ l, ∑ i, ∑ j, ⟪Z l, B i j⟫ ^ 2 = ∑ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith
  -- Cauchy–Schwarz
  have hCS : S ^ 2 ≤ (∑ l, w l * (1 / 2 * S + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2)) * R := by
    rw [hSt]
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun l => w l * (1 / 2 * S + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2))
      (g := fun l => (p + r * ‖Z l‖ ^ 2) * (N l / ‖Z l‖ ^ 2))
      (fun l _ => by have := hw0 l; positivity)
      (fun l _ => by have := hlam l; have := hN0 l; positivity) fun l _ => ?_).trans ?_
    · rcases eq_or_ne (Z l) 0 with h | h
      · have : t l = 0 := by simp only [ht, h, inner_zero_left, zero_mul, Finset.sum_const_zero]
        rw [this, zero_pow two_ne_zero]
        have := hw0 l; have := hlam l; have := hN0 l
        positivity
      · have hz : ‖Z l‖ ^ 2 ≠ 0 := by positivity
        refine (hterm l).trans (le_of_eq ?_)
        simp only [hw]
        have := (hlam l).ne'
        field_simp
    · rw [← hSt]
      refine mul_le_mul_of_nonneg_left hBessel (Finset.sum_nonneg fun l _ => ?_)
      have := hw0 l; positivity
  -- conclusion
  have hK : ∑ l, w l * (1 / 2 * S + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2)
      ≤ (1 / 2 * ∑ l, w l + (1 / 2 - 1 / (d : ℝ)) * m) * S := by
    have h1 : ∀ l, w l * (1 / 2 * S + (1 / 2 - 1 / (d : ℝ)) * v l ^ 2)
        ≤ 1 / 2 * S * w l + (1 / 2 - 1 / (d : ℝ)) * m * v l ^ 2 := fun l => by
      have h := mul_le_mul_of_nonneg_right (hm l) (mul_nonneg hd' (sq_nonneg (v l)))
      simp only [hw] at h ⊢
      nlinarith [h]
    refine (Finset.sum_le_sum fun l _ => h1 l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hS]
    ring
  have hR0 : 0 ≤ R := by positivity
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hm0 : 0 ≤ m := (hw0 ⟨0, by omega⟩).trans (hm ⟨0, by omega⟩)
    have : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw0 l
    positivity
  · have h := hCS.trans (mul_le_mul_of_nonneg_right hK hR0)
    have h2 : S * S ≤ ((1 / 2 * ∑ l, w l + (1 / 2 - 1 / (d : ℝ)) * m) * R) * S := by
      nlinarith [h]
    exact le_of_mul_le_mul_right h2 hpos

/-- The second derivative of a harmonic link in a diagonal tangent frame, as linear algebra. Here
`L` is the derivative of the degree-0 extension at `ξ`, `A` its second derivative, `x` the value,
and `A v a + ⟨ξ, v⟩ L a` the derivative of `homExt Z_a` in direction `v`. The vectors
`B i j = A (b_j) (b_i) + ⟨Z_i, Z_j⟩ x` are the values of `∇du` in the frame. -/
theorem exists_traceFree_frame {d : ℕ} {E F ι₁ ι₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype ι₁] [Fintype ι₂] (hE : Module.finrank ℝ E = d + 1) {ξ : E} (hξ : ‖ξ‖ = 1) {x : F}
    (hx : ‖x‖ = 1) {L : E →L[ℝ] F} {A : E →L[ℝ] E →L[ℝ] F} (hsymm : ∀ v w, A v w = A w v)
    (hAξ : ∀ a, A ξ a = -L a) (hLξ : L ξ = 0) (hxL : ∀ a, ⟪x, L a⟫ = 0)
    (hxA : ∀ v a, ⟪x, A v a⟫ = -⟪L v, L a⟫) (e₁ : OrthonormalBasis ι₁ ℝ E)
    (e₂ : OrthonormalBasis ι₂ ℝ E)
    (htr : ∑ j, A (e₂ j) (e₂ j) = -(∑ i, ‖L (e₁ i)‖ ^ 2) • x) :
    ∃ (Z : Fin d → F) (B : Fin d → Fin d → F),
      (∀ i j, i ≠ j → ⟪Z i, Z j⟫ = 0) ∧ (∀ i j, B i j = B j i) ∧ ∑ i, B i i = 0 ∧
      ∑ i, ‖Z i‖ ^ 2 = ∑ i, ‖L (e₁ i)‖ ^ 2 ∧
      ∑ i, (‖Z i‖ ^ 2) ^ 2 = ∑ i, ∑ j, ⟪L (e₁ i), L (e₁ j)⟫ ^ 2 ∧
      ∑ i, ∑ j, ‖B i j‖ ^ 2
        = ∑ i, ∑ j, ‖A (e₂ j) (e₁ i) + ⟪ξ, e₂ j⟫ • L (e₁ i)‖ ^ 2 - ∑ i, ‖L (e₁ i)‖ ^ 2
          - ∑ i, ∑ j, ⟪L (e₁ i), L (e₁ j)⟫ ^ 2 ∧
      ∑ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2
        = ∑ i, ∑ l, ∑ j, ⟪L (e₁ l), A (e₂ j) (e₁ i) + ⟪ξ, e₂ j⟫ • L (e₁ i)⟫ ^ 2
          - ∑ i, ∑ j, ⟪L (e₁ i), L (e₁ j)⟫ ^ 2 ∧
      4 * ∑ j, (∑ i, ⟪Z i, B i j⟫) ^ 2
        = ∑ j, (2 * ∑ i, ⟪L (e₁ i), A (e₂ j) (e₁ i) + ⟪ξ, e₂ j⟫ • L (e₁ i)⟫) ^ 2 := by
  obtain ⟨b, hb0, hbd⟩ := exists_orthonormalBasis_diagonal hE hξ L
  -- `T a v = A v a + ⟨ξ, v⟩ L a`, linear in both arguments
  obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] E →L[ℝ] F, ∀ a v, T a v = A v a + ⟪ξ, v⟫ • L a :=
    ⟨A.flip + (ContinuousLinearMap.smulRightL ℝ E F (innerSL ℝ ξ)).comp L, fun a v => by simp⟩
  simp only [← hT]
  set Z : Fin d → F := fun i => L (b i.succ) with hZ
  have hξb : ∀ i : Fin d, ⟪ξ, b i.succ⟫ = 0 := fun i => by
    rw [← hb0]; exact b.inner_eq_zero (Fin.succ_ne_zero i).symm
  have hTξ : ∀ a, T a ξ = 0 := fun a => by
    rw [hT, hAξ, real_inner_self_eq_norm_sq, hξ]; simp
  have hTξ' : ∀ j : Fin d, T ξ (b j.succ) = -Z j := fun j => by
    rw [hT, hξb, zero_smul, add_zero, hsymm, hAξ]
  have hTb : ∀ i j : Fin d, T (b i.succ) (b j.succ) = A (b j.succ) (b i.succ) := fun i j => by
    rw [hT, hξb, zero_smul, add_zero]
  have hxZ : ∀ i, ⟪x, Z i⟫ = 0 := fun i => hxL _
  set B : Fin d → Fin d → F := fun i j => A (b j.succ) (b i.succ) + ⟪Z i, Z j⟫ • x with hB
  have hxB : ∀ i j, ⟪x, B i j⟫ = 0 := fun i j => by
    simp only [hB, inner_add_right, inner_smul_right, hxA, real_inner_self_eq_norm_sq, hx]
    rw [real_inner_comm (Z i) (Z j)]; simp [hZ]
  have hBx : ∀ i j, ⟪B i j, x⟫ = 0 := fun i j => by rw [real_inner_comm]; exact hxB i j
  have hZx : ∀ i, ⟪Z i, x⟫ = 0 := fun i => by rw [real_inner_comm]; exact hxZ i
  have hTB : ∀ i j, T (b i.succ) (b j.succ) = B i j - ⟪Z i, Z j⟫ • x := fun i j => by
    rw [hTb]; simp [hB]
  have hTBn : ∀ i j, ‖T (b i.succ) (b j.succ)‖ ^ 2 = ‖B i j‖ ^ 2 + ⟪Z i, Z j⟫ ^ 2 := fun i j => by
    rw [hTB, norm_sub_sq_real, inner_smul_right, hBx, norm_smul, hx]
    simp [sq_abs]
  have hZT : ∀ l i j, ⟪Z l, T (b i.succ) (b j.succ)⟫ = ⟪Z l, B i j⟫ := fun l i j => by
    rw [hTB, inner_sub_right, inner_smul_right, hZx]; simp
  -- the energy and the Gram matrix in the frame
  have hE1 : ∑ i, ‖L (e₁ i)‖ ^ 2 = ∑ i, ‖Z i‖ ^ 2 := by
    rw [sum_normSq_apply_orthonormalBasis e₁ b L, Fin.sum_univ_succ, hb0, hLξ]; simp [hZ]
  have hG : ∑ i, ∑ j, ⟪L (e₁ i), L (e₁ j)⟫ ^ 2 = ∑ i, ∑ j, ⟪Z i, Z j⟫ ^ 2 := by
    have h1 : ∀ i, ∑ j, ⟪L (e₁ i), L (e₁ j)⟫ ^ 2 = ∑ j, ⟪L (e₁ i), L (b j)⟫ ^ 2 := fun i => by
      have h := sum_sq_inner_apply_orthonormalBasis e₁ b L (L (e₁ i))
      simpa only [real_inner_comm] using h
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [sum_sq_inner_apply_orthonormalBasis e₁ b L]
    rw [Finset.sum_comm]
    simp only [Fin.sum_univ_succ, hb0, hLξ, inner_zero_left, inner_zero_right]
    simp [hZ]
  refine ⟨Z, B, hbd, fun i j => ?_, ?_, hE1.symm, ?_, ?_, ?_, ?_⟩
  · simp only [hB]; rw [hsymm, real_inner_comm]
  · have h1 := sum_apply_apply_orthonormalBasis e₂ b A
    rw [Fin.sum_univ_succ, hb0, hAξ, hLξ, neg_zero, zero_add, htr, hE1] at h1
    simp only [hB, Finset.sum_add_distrib, ← h1, real_inner_self_eq_norm_sq, ← Finset.sum_smul]
    simp
  · rw [hG]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hbd i j hj.symm]; simp) (by simp),
      real_inner_self_eq_norm_sq]
  · have h1 : ∑ i, ∑ j, ‖T (e₁ i) (e₂ j)‖ ^ 2 = ∑ i, ∑ j, ‖T (b i) (b j)‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => sum_normSq_apply_orthonormalBasis e₂ b (T (e₁ i)),
        Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖T (b i) (b j)‖ ^ 2)]
      exact Finset.sum_congr rfl fun j _ => by
        simpa only [ContinuousLinearMap.flip_apply] using
          sum_normSq_apply_orthonormalBasis e₁ b (T.flip (b j))
    rw [h1, hE1, hG]
    simp only [Fin.sum_univ_succ, hb0, hTξ, hTξ', norm_zero, norm_neg, hTBn,
      Finset.sum_add_distrib]
    simp
  · have h1 : ∑ i, ∑ l, ∑ j, ⟪L (e₁ l), T (e₁ i) (e₂ j)⟫ ^ 2
        = ∑ i, ∑ l, ∑ j, ⟪L (b l), T (b i) (b j)⟫ ^ 2 := by
      have s1 : ∀ i l, ∑ j, ⟪L (e₁ l), T (e₁ i) (e₂ j)⟫ ^ 2 = ∑ j, ⟪L (e₁ l), T (e₁ i) (b j)⟫ ^ 2 :=
        fun i l => by
          simpa only [real_inner_comm] using
            sum_sq_inner_apply_orthonormalBasis e₂ b (T (e₁ i)) (L (e₁ l))
      have s2 : ∀ i, ∑ l, ∑ j, ⟪L (e₁ l), T (e₁ i) (b j)⟫ ^ 2
          = ∑ l, ∑ j, ⟪L (b l), T (e₁ i) (b j)⟫ ^ 2 := fun i => by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => ⟪L (b l), T (e₁ i) (b j)⟫ ^ 2)]
        exact Finset.sum_congr rfl fun j _ => sum_sq_inner_apply_orthonormalBasis e₁ b L _
      have s3 : ∀ l j, ∑ i, ⟪L (b l), T (e₁ i) (b j)⟫ ^ 2 = ∑ i, ⟪L (b l), T (b i) (b j)⟫ ^ 2 :=
        fun l j => by
          simpa only [real_inner_comm, ContinuousLinearMap.flip_apply] using
            sum_sq_inner_apply_orthonormalBasis e₁ b (T.flip (b j)) (L (b l))
      simp only [s1, s2]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i l => ∑ j, ⟪L (b l), T (b i) (b j)⟫ ^ 2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ⟪L (b l), T (b i) (b j)⟫ ^ 2)]
      exact Finset.sum_congr rfl fun j _ => s3 l j
    rw [h1, hG]
    simp only [Fin.sum_univ_succ, hb0, hLξ, hTξ, hTξ', inner_zero_left, inner_zero_right,
      inner_neg_right, neg_sq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    have h2 : ∀ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2 = ∑ l, ∑ j, ⟪Z l, B i j⟫ ^ 2 :=
      fun i => Finset.sum_comm
    simp only [h2]
    have h3 : ∀ l i j : Fin d, ⟪L (b l.succ), T (b i.succ) (b j.succ)⟫ = ⟪Z l, B i j⟫ :=
      fun l i j => hZT l i j
    simp only [h3]
    ring
  · have h1 : ∀ v, ∑ i, ⟪L (e₁ i), T (e₁ i) v⟫ = ∑ i, ⟪L (b i), T (b i) v⟫ := fun v => by
      simpa only [ContinuousLinearMap.flip_apply] using
        sum_inner_apply_orthonormalBasis e₁ b L (T.flip v)
    obtain ⟨φ, hφ⟩ : ∃ φ : E →L[ℝ] ℝ, ∀ v, φ v = ∑ i, ⟪L (b i), T (b i) v⟫ :=
      ⟨∑ i, (innerSL ℝ (L (b i))).comp (T (b i)), fun v => by
        simp⟩
    have h2 := sum_normSq_apply_orthonormalBasis e₂ b φ
    simp only [Real.norm_eq_abs, sq_abs] at h2
    simp only [h1, ← hφ, mul_pow, ← Finset.mul_sum, h2]
    rw [Fin.sum_univ_succ (f := fun j => φ (b j) ^ 2)]
    have h3 : φ (b 0) = 0 := by rw [hφ, hb0]; simp [hTξ]
    have h4 : ∀ j : Fin d, φ (b j.succ) = ∑ i, ⟪Z i, B i j⟫ := fun j => by
      rw [hφ, Fin.sum_univ_succ, hb0, hLξ, inner_zero_left, zero_add]
      exact Finset.sum_congr rfl fun i _ => hZT i i j
    simp only [h3, h4]
    norm_num

end HarmonicMap
