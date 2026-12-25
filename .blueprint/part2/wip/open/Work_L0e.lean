module

public import P2.Work_L0d
public import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `P(t) ∑ x_i/(1+x_i t) = ∑_i (∏_{j≠i}(1+x_j t)) x_i`. -/
private theorem prodKernel_logderiv (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) :
    prodKernel x t * (∑ i, x i / (1 + x i * t))
      = ∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hd : (1:ℝ) + x i * t ≠ 0 := by
    have : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
    exact this.ne'
  have hfac : prodKernel x t = (1 + x i * t) * ∏ j ∈ Finset.univ.erase i, (1 + x j * t) :=
    (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * t) (Finset.mem_univ i)).symm
  rw [hfac]
  field_simp

/-- **L0** (`main.tex` line 3516): `I(t) = J(t) = (∏_k (1 + x_k t))^{-1/2}` for `t > 0`. -/
theorem iKer_eq_jKer (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) :
    iKer x t = jKer x t := by
  set W : ℝ → ℝ := fun s => iKer x s ^ 2 * prodKernel x s with hW
  -- derivative of W is zero on (0,∞)
  have hWderiv : ∀ s : ℝ, 0 < s → HasDerivAt W 0 s := by
    intro s hs
    have h1 := hasDerivAt_iKer_ode hx hsum hs
    have hP := hasDerivAt_prodKernel x s
    have hd := (h1.pow 2).mul hP
    rw [hW]
    convert hd using 1
    rw [← prodKernel_logderiv hx hs]
    simp only [Pi.pow_apply]
    generalize (∑ i, x i / (1 + x i * s)) = S
    ring
  have hWcont : ∀ s : ℝ, 0 < s → ContinuousAt W s := fun s hs => (hWderiv s hs).continuousAt
  -- W constant on (0,∞)
  have hconst : ∀ a b : ℝ, 0 < a → a < b → W a = W b := by
    intro a b ha hab
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hab
      (fun y hy => (hWcont y (lt_of_lt_of_le ha hy.1)).continuousWithinAt)
      (fun y hy => hWderiv y (lt_trans ha hy.1))
    have : W b - W a = 0 := by
      have hb : b - a ≠ 0 := by linarith
      field_simp at hc'
      linarith [hc']
    linarith
  -- W → 1 as s → 0⁺
  have hPtend : Tendsto (prodKernel x) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (prodKernel x) 0 := by
      have : Continuous (prodKernel x) := by
        show Continuous (fun s => ∏ k, (1 + x k * s)); fun_prop
      exact this.continuousAt
    have h0 : prodKernel x 0 = 1 := by simp [prodKernel]
    have hh : Tendsto (prodKernel x) (𝓝[>] 0) (𝓝 (prodKernel x 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at hh
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 1) := by
    have h := ((iKer_tendsto_one hx hsum).pow 2).mul hPtend
    simpa using h
  -- hence W t = 1
  have hWval : W t = 1 := by
    have heq : W =ᶠ[𝓝[>] 0] (fun _ => W t) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases lt_trichotomy s t with h | h | h
      · exact hconst s t hs h
      · rw [h]
      · exact (hconst t s ht h).symm
    have hlim1 : Tendsto W (𝓝[>] 0) (𝓝 (W t)) := Tendsto.congr' heq.symm tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hWlim
  -- conclude iKer = jKer
  have hP := prodKernel_pos hx ht.le
  have hjsq : jKer x t ^ 2 = (prodKernel x t)⁻¹ := by
    rw [jKer, inv_pow, Real.sq_sqrt hP.le]
  have hiKpos := iKer_pos hx hsum ht.le
  have hjpos : 0 < jKer x t := by
    rw [jKer]; exact inv_pos.mpr (Real.sqrt_pos.mpr hP)
  have hik2 : iKer x t ^ 2 = jKer x t ^ 2 := by
    rw [hjsq]
    have hWval' : iKer x t ^ 2 * prodKernel x t = 1 := hWval
    field_simp
    linarith [hWval']
  have hfac : (iKer x t - jKer x t) * (iKer x t + jKer x t) = 0 := by linear_combination hik2
  rcases mul_eq_zero.mp hfac with h | h
  · linarith [sub_eq_zero.mp h]
  · linarith

end HarmonicMap
