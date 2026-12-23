module

public import HarmonicMap.Link.Hessian

/-!
# Stability for a symmetric tensor test

`main.tex` lines 2731–2752, in every dimension; shared with Part III. For scalar weights `f, ψ` on
`S^d` the fields `W_b = (f P - ψ Q) b`, `P = I - u uᵗ`, `Q = F Fᵗ`, are tangent along `u`, and
`sum_shiftedJacobiForm_tensorField` computes `∑_b H_h(W_b)` over an orthonormal target basis.

The paper integrates `|∇Q|²` by parts with the Laplacian of `Q`. Here the same information comes
from the weak equation of the fields `Z_i`, tested with `ψ² Q Z_i`
(`sum_integral_gradInner_conformalField`), so only first derivatives of the fields occur. The
weights are smooth: the paper's `f = a |∇u|`, `ψ = 1 / |∇u|` are regularized before this result is
applied.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The fields -/

/-- `ξ ↦ Q W(ξ)` is smooth for smooth `W`. -/
theorem contDiffOn_homExt_gramField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {W : (𝔼 d) → 𝔼 k} (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    ContDiffOn ℝ ∞ (homExt fun ζ => gramField u (W ζ) ζ) {0}ᶜ := by
  have h : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin (d + 1),
      ⟪homExt (conformalField u (EuclideanSpace.single i 1)) x, homExt W x⟫
        • homExt (conformalField u (EuclideanSpace.single i 1)) x) {0}ᶜ :=
    ContDiffOn.sum fun i _ => ((contDiffOn_homExt_conformalField hu _).inner ℝ hW).smul
      (contDiffOn_homExt_conformalField hu _)
  exact h

/-- `(f P - ψ Q) b` is smooth for smooth weights. -/
theorem contDiffOn_homExt_tensorField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (b : 𝔼 k) :
    ContDiffOn ℝ ∞ (homExt (tensorField u f ψ b)) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fun x => homExt f x • (b - ⟪homExt u x, b⟫ • homExt u x)
      - homExt ψ x • homExt (fun ζ => gramField u b ζ) x) {0}ᶜ :=
    (hf.smul (contDiffOn_const.sub ((hu.inner ℝ contDiffOn_const).smul hu))).sub
      (hψ.smul (contDiffOn_homExt_gramField hu contDiffOn_const))
  exact h1

/-- `u · Q b = 0`. -/
theorem inner_gramField (hu : IsSmoothLink d k u) (b : 𝔼 k) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ⟪u ξ, gramField u b ξ⟫ = 0 := by
  simp only [gramField, inner_sum, inner_smul_right, inner_conformalField_eq_zero hu _ hξ, mul_zero,
    Finset.sum_const_zero]

/-- The fields `(f P - ψ Q) b` are admissible variations. -/
theorem tensorField_isLinkVariation (hu : IsSmoothLink d k u) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (b : 𝔼 k) :
    IsLinkVariation u (tensorField u f ψ b) := by
  refine ⟨contDiffOn_homExt_tensorField hu.contDiffOn hf hψ b, fun ξ hξ => ?_⟩
  have hx : ⟪u ξ, u ξ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)]; norm_num
  simp only [tensorField, inner_sub_right, inner_smul_right, inner_gramField hu b hξ, hx]
  ring

/-! ### Pointwise expansion -/

/-- The derivative of `(f P - ψ Q) b` in direction `v`. -/
theorem fderiv_homExt_tensorField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (b : 𝔼 k)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (v : 𝔼 d) :
    fderiv ℝ (homExt (tensorField u f ψ b)) ξ v
      = fderiv ℝ (homExt f) ξ v • (b - ⟪u ξ, b⟫ • u ξ)
        - f ξ • (⟪conformalField u v ξ, b⟫ • u ξ + ⟪u ξ, b⟫ • conformalField u v ξ)
        - (fderiv ℝ (homExt ψ) ξ v • (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, b⟫
              • conformalField u (EuclideanSpace.single i 1) ξ)
          + ψ ξ • ∑ i, (⟪fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v, b⟫
                • conformalField u (EuclideanSpace.single i 1) ξ
              + ⟪conformalField u (EuclideanSpace.single i 1) ξ, b⟫
                • fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v)) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hU := ((hu.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hF := ((hf.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hΨ := ((hψ.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hZ := fun i : Fin (d + 1) => (((contDiffOn_homExt_conformalField hu
    (EuclideanSpace.single i 1)).contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hb := hasFDerivAt_const (𝕜 := ℝ) b ξ
  have h := (hF.fun_smul (hb.fun_sub ((hU.inner ℝ hb).fun_smul hU))).fun_sub
    (hΨ.fun_smul (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hZ i).inner ℝ hb).fun_smul (hZ i)))
  have hvU : homExt u ξ = u ξ := by simp [homExt, hξn]
  have hvF : homExt f ξ = f ξ := by simp [homExt, hξn]
  have hvΨ : homExt ψ ξ = ψ ξ := by simp [homExt, hξn]
  have hvZ : ∀ i : Fin (d + 1), homExt (conformalField u (EuclideanSpace.single i 1)) ξ
      = conformalField u (EuclideanSpace.single i 1) ξ := fun i => by simp [homExt, hξn]
  rw [show conformalField u v ξ = fderiv ℝ (homExt u) ξ v from rfl]
  refine (congrArg (fun T => T v) h.fderiv).trans ?_
  simp only [hvU, hvF, hvΨ, hvZ, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply, inner_zero_right, zero_add,
    zero_sub, neg_apply, Finset.sum_add_distrib]
  module

/-- The derivative of `ρ Q W` in direction `v`. -/
theorem fderiv_homExt_smul_gramField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {ρ : (𝔼 d) → ℝ}
    (hρ : ContDiffOn ℝ ∞ (homExt ρ) {0}ᶜ) {W : (𝔼 d) → 𝔼 k} (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (v : 𝔼 d) :
    fderiv ℝ (homExt fun ζ => ρ ζ • gramField u (W ζ) ζ) ξ v
      = fderiv ℝ (homExt ρ) ξ v • gramField u (W ξ) ξ
        + ρ ξ • ∑ i, ((⟪fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v, W ξ⟫
              + ⟪conformalField u (EuclideanSpace.single i 1) ξ, fderiv ℝ (homExt W) ξ v⟫)
              • conformalField u (EuclideanSpace.single i 1) ξ
            + ⟪conformalField u (EuclideanSpace.single i 1) ξ, W ξ⟫
              • fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hR := ((hρ.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hW' := ((hW.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hZ := fun i : Fin (d + 1) => (((contDiffOn_homExt_conformalField hu
    (EuclideanSpace.single i 1)).contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have h := hR.fun_smul (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hZ i).inner ℝ hW').fun_smul (hZ i))
  have hvR : homExt ρ ξ = ρ ξ := by simp [homExt, hξn]
  have hvW : homExt W ξ = W ξ := by simp [homExt, hξn]
  have hvZ : ∀ i : Fin (d + 1), homExt (conformalField u (EuclideanSpace.single i 1)) ξ
      = conformalField u (EuclideanSpace.single i 1) ξ := fun i => by simp [homExt, hξn]
  refine (congrArg (fun T => T v) h.fderiv).trans ?_
  simp only [hvR, hvW, hvZ, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, gramField, Finset.sum_add_distrib,
    add_smul]
  module

/-- `∑_a ‖t b_a + ∑_m ⟨p_m, b_a⟩ q_m‖²` over an orthonormal basis, for finite families `p, q`. -/
private theorem sum_normSq_basis_add_sum {F μ κ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype μ] [Fintype κ] (b : OrthonormalBasis κ ℝ F) (p q : μ → F)
    (t : ℝ) :
    ∑ a, ‖t • b a + ∑ m, ⟪p m, b a⟫ • q m‖ ^ 2
      = Fintype.card κ * t ^ 2 + 2 * t * ∑ m, ⟪p m, q m⟫
        + ∑ m, ∑ n, ⟪p m, p n⟫ * ⟪q m, q n⟫ := by
  have h : ∀ a, ‖t • b a + ∑ m, ⟪p m, b a⟫ • q m‖ ^ 2
      = t ^ 2 + 2 * t * ∑ m, ⟪p m, b a⟫ * ⟪b a, q m⟫
        + ∑ m, ∑ n, (⟪p m, b a⟫ * ⟪b a, p n⟫) * ⟪q m, q n⟫ := by
    intro a
    rw [norm_add_sq_real, norm_smul, b.norm_eq_one, ← real_inner_self_eq_norm_sq (∑ m, _)]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, mul_one,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun m _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [real_inner_comm (p n) (b a)]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  congr 1
  · congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => b.sum_inner_mul_inner _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, b.sum_inner_mul_inner]

/-- One direction of the expansion of `∑_b |d((f P - ψ Q) b)|²`: `x, y` stand for `u, ∂_v u`, the
families `z, z'` for `Z_i, ∂_v Z_i`, and primes for derivatives in direction `v`. -/
theorem sum_normSq_tensor_deriv {F ι κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype ι] [Fintype κ] (b : OrthonormalBasis κ ℝ F) (z z' : ι → F) {x y : F}
    (f f' ψ ψ' : ℝ) (hx : ‖x‖ = 1) (hxy : ⟪x, y⟫ = 0) (hz : ∀ i, ⟪x, z i⟫ = 0)
    (hz' : ∀ i, ⟪x, z' i⟫ = -⟪y, z i⟫) :
    ∑ α, ‖f' • (b α - ⟪x, b α⟫ • x) - f • (⟪y, b α⟫ • x + ⟪x, b α⟫ • y)
        - (ψ' • (∑ i, ⟪z i, b α⟫ • z i)
          + ψ • ∑ i, (⟪z' i, b α⟫ • z i + ⟪z i, b α⟫ • z' i))‖ ^ 2
      = ((Fintype.card κ : ℝ) - 1) * f' ^ 2 + 2 * f ^ 2 * ‖y‖ ^ 2
        + ψ' ^ 2 * (∑ i, ∑ j, ⟪z i, z j⟫ ^ 2) - 2 * f' * ψ' * (∑ i, ‖z i‖ ^ 2)
        - 4 * f' * ψ * (∑ i, ⟪z i, z' i⟫) - 4 * f * ψ * (∑ i, ⟪y, z i⟫ ^ 2)
        + 4 * ψ * ψ' * (∑ i, ∑ j, ⟪z i, z j⟫ * ⟪z' i, z j⟫)
        + 2 * ψ ^ 2 * (∑ i, ∑ j, (⟪z i, z j⟫ * ⟪z' i, z' j⟫ + ⟪z' i, z j⟫ * ⟪z i, z' j⟫)) := by
  -- the summand as `f' b_α + ∑ ⟨p_m, b_α⟩ q_m`
  set p : (Fin 2 ⊕ ι ⊕ ι) → F := Sum.elim ![x, y] (Sum.elim z z') with hp
  set q : (Fin 2 ⊕ ι ⊕ ι) → F := Sum.elim ![-(f' • x) - f • y, -(f • x)]
    (Sum.elim (fun i => -(ψ' • z i) - ψ • z' i) fun i => -(ψ • z i)) with hq
  have hsum : ∀ α, f' • (b α - ⟪x, b α⟫ • x) - f • (⟪y, b α⟫ • x + ⟪x, b α⟫ • y)
        - (ψ' • (∑ i, ⟪z i, b α⟫ • z i)
          + ψ • ∑ i, (⟪z' i, b α⟫ • z i + ⟪z i, b α⟫ • z' i))
      = f' • b α + ∑ m, ⟪p m, b α⟫ • q m := by
    intro α
    have e : ∑ m, ⟪p m, b α⟫ • q m = ⟪x, b α⟫ • (-(f' • x) - f • y) + ⟪y, b α⟫ • -(f • x)
        + (∑ i, ⟪z i, b α⟫ • (-(ψ' • z i) - ψ • z' i) + ∑ i, ⟪z' i, b α⟫ • -(ψ • z i)) := by
      simp [hp, hq, Fintype.sum_sum_type, Fin.sum_univ_two]
    have e1 : ∑ i, ⟪z i, b α⟫ • (-(ψ' • z i) - ψ • z' i)
        = -(ψ' • ∑ i, ⟪z i, b α⟫ • z i) - ψ • ∑ i, ⟪z i, b α⟫ • z' i := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    have e2 : ∑ i, ⟪z' i, b α⟫ • -(ψ • z i) = -(ψ • ∑ i, ⟪z' i, b α⟫ • z i) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    rw [e, e1, e2, Finset.sum_add_distrib]
    module
  simp only [hsum]
  rw [sum_normSq_basis_add_sum b p q f']
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyx : ⟪y, x⟫ = 0 := by rw [real_inner_comm]; exact hxy
  have hzx : ∀ i, ⟪z i, x⟫ = 0 := fun i => by rw [real_inner_comm]; exact hz i
  have hzx' : ∀ i, ⟪z' i, x⟫ = -⟪y, z i⟫ := fun i => by rw [real_inner_comm]; exact hz' i
  have hzy : ∀ i, ⟪z i, y⟫ = ⟪y, z i⟫ := fun i => real_inner_comm _ _
  have hzy' : ∀ i, ⟪z' i, y⟫ = ⟪y, z' i⟫ := fun i => real_inner_comm _ _
  simp only [hp, hq, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, hxx, hxy, hyx, hz, hz', hzx,
    hzx', hzy, hzy', real_inner_self_eq_norm_sq]
  -- symmetric double sums
  have s1 : ∑ i, ∑ j, ⟪z i, z' j⟫ * ⟪z i, z j⟫ = ∑ i, ∑ j, ⟪z i, z j⟫ * ⟪z' i, z j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (z i) (z j), real_inner_comm (z' i) (z j)]; ring
  have d1 : ∀ i, ∑ j, ⟪z i, z j⟫ * (-(ψ' * (-(ψ' * ⟪z i, z j⟫) - ψ * ⟪z' i, z j⟫))
        - ψ * (-(ψ' * ⟪z i, z' j⟫) - ψ * ⟪z' i, z' j⟫))
      = ψ' ^ 2 * ∑ j, ⟪z i, z j⟫ ^ 2 + ψ * ψ' * ∑ j, ⟪z i, z j⟫ * ⟪z' i, z j⟫
        + ψ * ψ' * ∑ j, ⟪z i, z' j⟫ * ⟪z i, z j⟫ + ψ ^ 2 * ∑ j, ⟪z i, z j⟫ * ⟪z' i, z' j⟫ :=
    fun i => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  have d2 : ∀ i, ∑ j, ⟪z i, z' j⟫ * -(ψ * (-(ψ' * ⟪z i, z j⟫) - ψ * ⟪z' i, z j⟫))
      = ψ * ψ' * ∑ j, ⟪z i, z' j⟫ * ⟪z i, z j⟫ + ψ ^ 2 * ∑ j, ⟪z' i, z j⟫ * ⟪z i, z' j⟫ :=
    fun i => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  have d3 : ∀ i, ∑ j, ⟪z' i, z j⟫ * (-(ψ' * -(ψ * ⟪z i, z j⟫)) - ψ * -(ψ * ⟪z i, z' j⟫))
      = ψ * ψ' * ∑ j, ⟪z i, z j⟫ * ⟪z' i, z j⟫ + ψ ^ 2 * ∑ j, ⟪z' i, z j⟫ * ⟪z i, z' j⟫ :=
    fun i => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  have d4 : ∀ i, ∑ j, ⟪z' i, z' j⟫ * -(ψ * -(ψ * ⟪z i, z j⟫))
      = ψ ^ 2 * ∑ j, ⟪z i, z j⟫ * ⟪z' i, z' j⟫ := fun i => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- single sums
  have m1 : ∑ i, (-(ψ' * ‖z i‖ ^ 2) - ψ * ⟪z i, z' i⟫)
      = -(ψ' * ∑ i, ‖z i‖ ^ 2) - ψ * ∑ i, ⟪z i, z' i⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  have m2 : ∑ i, -(ψ * ⟪z' i, z i⟫) = -(ψ * ∑ i, ⟪z i, z' i⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have n1 : ∀ i, -⟪y, z i⟫ * -(ψ * (-(f' * 0) - f * ⟪y, z i⟫)) = -(f * ψ) * ⟪y, z i⟫ ^ 2 :=
    fun i => by ring
  have n2 : ∀ i, ⟪y, z i⟫ * (-(ψ' * -(f * 0)) - ψ * -(f * -⟪y, z i⟫))
      = -(f * ψ) * ⟪y, z i⟫ ^ 2 := fun i => by ring
  have n3 : ∀ i, ⟪y, z i⟫ * -(f * (-(ψ' * 0) - ψ * -⟪y, z i⟫)) = -(f * ψ) * ⟪y, z i⟫ ^ 2 :=
    fun i => by ring
  have n4 : ∀ i, -⟪y, z i⟫ * (-(f' * -(ψ * 0)) - f * -(ψ * ⟪y, z i⟫))
      = -(f * ψ) * ⟪y, z i⟫ ^ 2 := fun i => by ring
  simp only [n1, n2, n3, n4, d1, d2, d3, d4, m1, m2]
  simp only [zero_mul, mul_zero, neg_zero, zero_add, Finset.sum_const_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum, s1]
  ring

/-- `∑_b |(f P - ψ Q) b|² = k f² - 2 f ψ |∇u|² + ψ² tr Q²`. -/
theorem sum_normSq_tensorField (hu : IsSmoothLink d k u) (f ψ : (𝔼 d) → ℝ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∑ α, ‖tensorField u f ψ (b α) ξ‖ ^ 2
      = k * f ξ ^ 2 - 2 * f ξ * ψ ξ * gradNormSq (homExt u) ξ + ψ ξ ^ 2 * gramNormSq u ξ := by
  have h := sum_normSq_tensor_deriv b (fun i => conformalField u (EuclideanSpace.single i 1) ξ)
    (fun _ => 0) (x := u ξ) (y := 0) 0 (f ξ) 0 (ψ ξ)
    (mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)) (by simp)
    (fun i => inner_conformalField_eq_zero hu _ hξ) (by simp)
  simp only [zero_smul, sub_zero, smul_zero, add_zero, Fintype.card_fin, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_mul] at h
  simp only [tensorField, gramField]
  rw [h, gradNormSq_homExt_eq_sum_conformalField, gramNormSq]
  push_cast; ring

/-- Bookkeeping for `sum_gradNormSq_tensorField`: the sum over the directions. -/
private theorem sum_directions_aux {ι : Type*} [Fintype ι] (F Ψ Y a b c d t : ι → ℝ)
    (κ f ψ e q : ℝ) :
    ∑ j, (κ * F j ^ 2 + 2 * f ^ 2 * Y j + Ψ j ^ 2 * q - 2 * F j * Ψ j * e - 4 * F j * ψ * a j
        - 4 * f * ψ * b j + 4 * ψ * Ψ j * c j + 2 * ψ ^ 2 * d j)
      = κ * ∑ j, F j ^ 2 + 2 * f ^ 2 * ∑ j, Y j + (∑ j, Ψ j ^ 2) * q - 2 * e * ∑ j, F j * Ψ j
        - 2 * ψ * ∑ j, F j * (2 * a j) - 4 * f * ψ * ∑ j, b j
        + 2 * ∑ j, (2 * ψ * Ψ j * c j + ψ ^ 2 * d j + ψ ^ 2 * t j) - 2 * ψ ^ 2 * ∑ j, t j := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Pointwise expansion** of `∑_b |d((f P - ψ Q) b)|²`. The square of `d(ψ Q)` is written with
`∑_i ⟨dZ_i, d(ψ² Q Z_i)⟩`, which `sum_integral_gradInner_conformalField` integrates. -/
theorem sum_gradNormSq_tensorField (hu : IsSmoothLink d k u) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∑ α, gradNormSq (homExt (tensorField u f ψ (b α))) ξ
      = k * gradNormSq (homExt f) ξ + 2 * f ξ ^ 2 * gradNormSq (homExt u) ξ
        + gradNormSq (homExt ψ) ξ * gramNormSq u ξ
        - 2 * gradNormSq (homExt u) ξ * gradInner (homExt f) (homExt ψ) ξ
        - 2 * ψ ξ * gradInner (homExt f) (homExt (gradNormSq (homExt u))) ξ
        - 4 * f ξ * ψ ξ * gramNormSq u ξ
        + 2 * ∑ i, gradInner (homExt (conformalField u (EuclideanSpace.single i 1)))
            (homExt fun ζ => ψ ζ ^ 2
              • gramField u (conformalField u (EuclideanSpace.single i 1) ζ) ζ) ξ
        - 2 * ψ ξ ^ 2 * (hessianGram u ξ + gramNormSq u ξ) := by
  have hc := hu.contDiffOn
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hψξ : homExt ψ ξ = ψ ξ := by simp [homExt, hξn]
  have hψd : DifferentiableAt ℝ (homExt ψ) ξ := (hψ.contDiffAt hopen).differentiableAt (by simp)
  have hψ2 : ∀ v, fderiv ℝ (homExt fun ζ => ψ ζ ^ 2) ξ v
      = 2 * ψ ξ * fderiv ℝ (homExt ψ) ξ v := fun v => by
    have h : fderiv ℝ (fun x => homExt ψ x ^ 2) ξ = _ := (hψd.hasFDerivAt.pow 2).fderiv
    change fderiv ℝ (fun x => homExt ψ x ^ 2) ξ v = _
    rw [h]; simp [hψξ]
  set e₂ := stdOrthonormalBasis ℝ (𝔼 d) with he₂
  set z : Fin (d + 1) → 𝔼 k := fun i => conformalField u (EuclideanSpace.single i 1) ξ with hz
  set z' := fun j i => fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ (e₂ j)
    with hz'
  set F := fun j => fderiv ℝ (homExt f) ξ (e₂ j) with hF
  set Ψ := fun j => fderiv ℝ (homExt ψ) ξ (e₂ j) with hΨ
  set y := fun j => conformalField u (e₂ j) ξ with hy
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hgram : ∑ i, ∑ l, ⟪z i, z l⟫ ^ 2 = gramNormSq u ξ := rfl
  have hen : ∑ i, ‖z i‖ ^ 2 = gradNormSq (homExt u) ξ :=
    (gradNormSq_homExt_eq_sum_conformalField u ξ).symm
  -- each direction
  have key : ∀ j, ∑ α, ‖fderiv ℝ (homExt (tensorField u f ψ (b α))) ξ (e₂ j)‖ ^ 2
      = k * F j ^ 2 + 2 * f ξ ^ 2 * ‖y j‖ ^ 2 + Ψ j ^ 2 * gramNormSq u ξ
        - 2 * F j * Ψ j * gradNormSq (homExt u) ξ - 4 * F j * ψ ξ * (∑ i, ⟪z i, z' j i⟫)
        - 4 * f ξ * ψ ξ * (∑ i, ⟪y j, z i⟫ ^ 2)
        + 4 * ψ ξ * Ψ j * (∑ i, ∑ l, ⟪z i, z l⟫ * ⟪z' j i, z l⟫)
        + 2 * ψ ξ ^ 2
          * (∑ i, ∑ l, (⟪z i, z l⟫ * ⟪z' j i, z' j l⟫ + ⟪z' j i, z l⟫ * ⟪z i, z' j l⟫)) := by
    intro j
    have h := sum_normSq_tensor_deriv b z (z' j) (x := u ξ) (y := y j) (f ξ) (F j) (ψ ξ) (Ψ j) hx
      (inner_conformalField_eq_zero hu _ hξ) (fun i => inner_conformalField_eq_zero hu _ hξ)
      (fun i => inner_fderiv_homExt_conformalField hu _ _ hξ)
    rw [hgram, hen, Fintype.card_fin] at h
    simp only [fderiv_homExt_tensorField hc hf hψ _ hξ]
    refine h.trans ?_
    push_cast; ring
  have key2 : ∀ j, ∑ i, ⟪z' j i, fderiv ℝ (homExt fun ζ => ψ ζ ^ 2
        • gramField u (conformalField u (EuclideanSpace.single i 1) ζ) ζ) ξ (e₂ j)⟫
      = 2 * ψ ξ * Ψ j * (∑ i, ∑ l, ⟪z i, z l⟫ * ⟪z' j i, z l⟫)
        + ψ ξ ^ 2 * (∑ i, ∑ l, (⟪z i, z l⟫ * ⟪z' j i, z' j l⟫ + ⟪z' j i, z l⟫ * ⟪z i, z' j l⟫))
        + ψ ξ ^ 2 * ∑ i, ∑ l, ⟪z l, z' j i⟫ ^ 2 := by
    intro j
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_homExt_smul_gramField (ρ := fun ζ => ψ ζ ^ 2)
      (W := conformalField u (EuclideanSpace.single i 1)) hc (hψ.pow 2)
      (contDiffOn_homExt_conformalField hc _) hξ, hψ2]
    simp only [gramField, inner_add_right, inner_smul_right, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    change 2 * ψ ξ * Ψ j * (⟪z l, z i⟫ * ⟪z' j i, z l⟫)
      + ψ ξ ^ 2 * ((⟪z' j l, z i⟫ + ⟪z l, z' j i⟫) * ⟪z' j i, z l⟫ + ⟪z l, z i⟫ * ⟪z' j i, z' j l⟫)
      = _
    rw [real_inner_comm (z i) (z l), real_inner_comm (z i) (z' j l),
      real_inner_comm (z' j i) (z l)]
    ring
  -- sum over directions
  have s1 : gradNormSq (homExt f) ξ = ∑ j, F j ^ 2 := by simp [gradNormSq, hF, he₂]
  have s2 : gradNormSq (homExt ψ) ξ = ∑ j, Ψ j ^ 2 := by simp [gradNormSq, hΨ, he₂]
  have s3 : gradInner (homExt f) (homExt ψ) ξ = ∑ j, F j * Ψ j := by
    simp only [gradInner, hF, hΨ, he₂]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have s4 : gradInner (homExt f) (homExt (gradNormSq (homExt u))) ξ
      = ∑ j, F j * (2 * ∑ i, ⟪z i, z' j i⟫) := by
    simp only [gradInner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_homExt_gradNormSq hc _ hξ]
    simp only [hF, hz, hz', he₂]
    simp [mul_comm]
  have s5 : gradNormSq (homExt u) ξ = ∑ j, ‖y j‖ ^ 2 := rfl
  have s6 : ∑ j, ∑ i, ⟪y j, z i⟫ ^ 2 = gramNormSq u ξ := by
    rw [Finset.sum_comm, ← hgram, Finset.sum_comm (f := fun i l => ⟪z i, z l⟫ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := sum_sq_inner_apply_orthonormalBasis e₂ (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
      (fderiv ℝ (homExt u) ξ) (z i)
    simp only [EuclideanSpace.basisFun_apply] at h
    exact h
  have s7 : hessianGram u ξ + gramNormSq u ξ = ∑ j, ∑ i, ∑ l, ⟪z l, z' j i⟫ ^ 2 := by
    rw [hessianGram, sub_add_cancel]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin _)) (t := Finset.univ (α := Fin (d + 1)))
      (f := fun j i => ∑ l, ⟪z l, z' j i⟫ ^ 2)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s8 : ∑ i, gradInner (homExt (conformalField u (EuclideanSpace.single i 1)))
      (homExt fun ζ => ψ ζ ^ 2 • gramField u (conformalField u (EuclideanSpace.single i 1) ζ) ζ) ξ
      = ∑ j, (2 * ψ ξ * Ψ j * (∑ i, ∑ l, ⟪z i, z l⟫ * ⟪z' j i, z l⟫)
        + ψ ξ ^ 2 * (∑ i, ∑ l, (⟪z i, z l⟫ * ⟪z' j i, z' j l⟫ + ⟪z' j i, z l⟫ * ⟪z i, z' j l⟫))
        + ψ ξ ^ 2 * ∑ i, ∑ l, ⟪z l, z' j i⟫ ^ 2) := by
    simp only [gradInner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => key2 j
  have s0 : ∑ α, gradNormSq (homExt (tensorField u f ψ (b α))) ξ
      = ∑ j, ∑ α, ‖fderiv ℝ (homExt (tensorField u f ψ (b α))) ξ (e₂ j)‖ ^ 2 := by
    simp only [gradNormSq]; exact Finset.sum_comm
  rw [s0, Finset.sum_congr rfl fun j _ => key j,
    sum_directions_aux F Ψ (fun j => ‖y j‖ ^ 2) (fun j => ∑ i, ⟪z i, z' j i⟫)
      (fun j => ∑ i, ⟪y j, z i⟫ ^ 2) (fun j => ∑ i, ∑ l, ⟪z i, z l⟫ * ⟪z' j i, z l⟫)
      (fun j => ∑ i, ∑ l, (⟪z i, z l⟫ * ⟪z' j i, z' j l⟫ + ⟪z' j i, z l⟫ * ⟪z i, z' j l⟫))
      (fun j => ∑ i, ∑ l, ⟪z l, z' j i⟫ ^ 2), s8, s7, s1, s2, s3, s4, s6, ← s5]

/-! ### Integration -/

/-- The density is continuous for arbitrary continuous ingredients. -/
private theorem continuousOn_density_aux {X : Type*} [TopologicalSpace X] {s : Set X}
    {a₁ a₂ a₃ a₄ e q C f ψ : X → ℝ} (κ δ h : ℝ) (h₁ : ContinuousOn a₁ s) (h₂ : ContinuousOn a₂ s)
    (h₃ : ContinuousOn a₃ s) (h₄ : ContinuousOn a₄ s) (he : ContinuousOn e s)
    (hq : ContinuousOn q s) (hC : ContinuousOn C s) (hf : ContinuousOn f s)
    (hψ : ContinuousOn ψ s) :
    ContinuousOn (fun ξ => κ * a₁ ξ + 2 * f ξ ^ 2 * e ξ + a₂ ξ * q ξ - 2 * e ξ * a₃ ξ
      - 2 * ψ ξ * a₄ ξ - 4 * f ξ * ψ ξ * q ξ + 2 * (e ξ - δ) * ψ ξ ^ 2 * q ξ
      - 2 * ψ ξ ^ 2 * (C ξ + q ξ)
      + (h - e ξ) * (κ * f ξ ^ 2 - 2 * f ξ * ψ ξ * e ξ + ψ ξ ^ 2 * q ξ)) s := by
  have c := fun r : ℝ => (continuousOn_const : ContinuousOn (fun _ : X => r) s)
  exact ((((((((((c κ).mul h₁).add (((c 2).mul (hf.pow 2)).mul he)).add (h₂.mul hq)).sub
    (((c 2).mul he).mul h₃)).sub (((c 2).mul hψ).mul h₄)).sub
    ((((c 4).mul hf).mul hψ).mul hq)).add ((((c 2).mul (he.sub (c δ))).mul (hψ.pow 2)).mul hq)).sub
    (((c 2).mul (hψ.pow 2)).mul (hC.add hq))).add (((c h).sub he).mul
      ((((c κ).mul (hf.pow 2)).sub ((((c 2).mul hf).mul hψ).mul he)).add ((hψ.pow 2).mul hq))))

/-- The density is integrable. -/
theorem integrable_tensorDensity (h : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => tensorDensity u h f ψ ξ) (sphereMeasure (𝔼 d)) := by
  have he' : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu isOpen_compl_singleton)
  have hs : ∀ (g : (𝔼 d) → ℝ) (ξ : sphere (0 : 𝔼 d) 1), homExt g ξ = g ξ := fun g ξ => by
    simp [homExt]
  have hc := continuousOn_density_aux (k : ℝ) ((d : ℝ) - 2) h (continuousOn_gradNormSq hf)
    (continuousOn_gradNormSq hψ) (continuousOn_gradInner hf hψ isOpen_compl_singleton)
    (continuousOn_gradInner hf he' isOpen_compl_singleton) (continuousOn_gradNormSq hu)
    (continuousOn_gramNormSq hu) (continuousOn_hessianGram hu) hf.continuousOn hψ.continuousOn
  refine (integrable_sphere_of_continuousOn d _ hc).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [tensorDensity, hs]

/-- **The trace of `H_h` over the fields `(f P - ψ Q) b`** (`main.tex` lines 2731–2752). -/
theorem sum_shiftedJacobiForm_tensorField (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) {f ψ : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ α, shiftedJacobiForm h u (tensorField u f ψ (b α))
      = ∫ ξ, tensorDensity u h f ψ ξ ∂(sphereMeasure (𝔼 d)) := by
  set V : Fin (d + 1) → (𝔼 d) → 𝔼 k := fun i ζ =>
    ψ ζ ^ 2 • gramField u (conformalField u (EuclideanSpace.single i 1) ζ) ζ with hVdef
  have hV : ∀ i, IsLinkVariation u (V i) := fun i =>
    ⟨(hψ.pow 2).smul (contDiffOn_homExt_gramField hu.contDiffOn
        (contDiffOn_homExt_conformalField hu.contDiffOn _)),
      fun ξ hξ => by simp only [hVdef, inner_smul_right, inner_gramField hu _ hξ, mul_zero]⟩
  have hW : ∀ α, ContDiffOn ℝ ∞ (homExt (tensorField u f ψ (b α))) {0}ᶜ := fun α =>
    contDiffOn_homExt_tensorField hu.contDiffOn hf hψ _
  have hs : ∀ (g : (𝔼 d) → ℝ) (ξ : sphere (0 : 𝔼 d) 1), homExt g ξ = g ξ := fun g ξ => by
    simp [homExt]
  have hs' : ∀ (g : (𝔼 d) → 𝔼 k) (ξ : sphere (0 : 𝔼 d) 1), homExt g ξ = g ξ := fun g ξ => by
    simp [homExt]
  -- the weak identity
  have hweak := sum_integral_gradInner_conformalField hu hharm hV
  have hZV : ∀ ξ : 𝔼 d, ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫
      = ψ ξ ^ 2 * gramNormSq u ξ := by
    intro ξ
    simp only [hVdef, gramField, inner_smul_right, inner_sum, gramNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (conformalField u (EuclideanSpace.single i 1) ξ)
      (conformalField u (EuclideanSpace.single j 1) ξ)]
    ring
  simp only [hZV] at hweak
  -- continuity
  have ce := continuousOn_gradNormSq hu.contDiffOn
  have cq := continuousOn_gramNormSq hu.contDiffOn
  have hintW : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradNormSq (homExt (tensorField u f ψ (b α))) ξ
        + (h - gradNormSq (homExt u) ξ) * ‖tensorField u f ψ (b α) ξ‖ ^ 2)
      (sphereMeasure (𝔼 d)) := by
    intro α
    have := integrable_sphere_of_continuousOn d _ ((continuousOn_gradNormSq (hW α)).add
      ((continuousOn_const (c := h).sub ce).mul ((hW α).continuousOn.norm.pow 2)))
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hs']
  have hiV : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ∑ i,
      gradInner (homExt (conformalField u (EuclideanSpace.single i 1))) (homExt (V i)) ξ)
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_finsetSum _ fun i _ =>
      continuousOn_gradInner (contDiffOn_homExt_conformalField hu.contDiffOn _) (hV i).1
        isOpen_compl_singleton)
  have hiR : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (gradNormSq (homExt u) ξ - (d - 2))
      * (ψ ξ ^ 2 * gramNormSq u ξ)) (sphereMeasure (𝔼 d)) := by
    have := integrable_sphere_of_continuousOn d _
      ((ce.sub (continuousOn_const (c := (d : ℝ) - 2))).mul ((hψ.continuousOn.pow 2).mul cq))
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hs]
  have hiD := integrable_tensorDensity h hu.contDiffOn hf hψ
  have hiVR : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (∑ i,
      gradInner (homExt (conformalField u (EuclideanSpace.single i 1))) (homExt (V i)) ξ)
        - (gradNormSq (homExt u) ξ - (d - 2)) * (ψ ξ ^ 2 * gramNormSq u ξ))
      (sphereMeasure (𝔼 d)) := hiV.sub hiR
  have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1, ∑ α, (gradNormSq (homExt (tensorField u f ψ (b α))) ξ
        + (h - gradNormSq (homExt u) ξ) * ‖tensorField u f ψ (b α) ξ‖ ^ 2)
      = tensorDensity u h f ψ ξ + 2 * ((∑ i,
        gradInner (homExt (conformalField u (EuclideanSpace.single i 1))) (homExt (V i)) ξ)
          - (gradNormSq (homExt u) ξ - (d - 2)) * (ψ ξ ^ 2 * gramNormSq u ξ)) := by
    intro ξ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_gradNormSq_tensorField hu hf hψ b ξ.2,
      sum_normSq_tensorField hu f ψ b ξ.2, tensorDensity]
    ring
  simp only [shiftedJacobiForm]
  rw [← integral_finsetSum _ fun α _ => hintW α,
    integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hiD (hiVR.const_mul 2),
    integral_const_mul, integral_sub hiV hiR, hweak]
  ring

end HarmonicMap
