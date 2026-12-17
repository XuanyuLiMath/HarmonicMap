module

public import HarmonicMap.FiveSphere.NearEquality
public import HarmonicMap.FiveSphere.BoxSound
public import HarmonicMap.FiveSphere.BoxCheck

/-!
# Exclusion of `r > 0` for the five-sphere

`main.tex` chapters I.3 and I.5: the near-equality estimate for `r ≤ 1 / 80` and the finite box
check for `1 / 80 ≤ r ≤ 5 / 3`.
-/

@[expose] public section

namespace HarmonicMap

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ}

/-- The root box contains all parameters with `1 / 80 ≤ r` (`main.tex` line 807). -/
theorem mem_root (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 1 / 80 ≤ r) :
    FiveBox.root.Mem r (σ 0) (r - 7 * ρ) := by
  have h1 := h.three_r_le
  have h2 := h.seven_rho_le
  have h3 := h.rho_nonneg
  have h4 := h.sigma_nonneg 0
  -- the smallest entry is at most the average
  have h5 : σ 0 ≤ 1 := by
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h.sigma_mono (Fin.zero_le i)
    rw [h.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    linarith
  constructor <;> norm_num [FiveBox.root, boxUnit] <;> linarith

/-- **The exclusion for `pr:five`**: the inequalities of `FiveSphereData` force `r = 0`, that is
`E ≤ 5 c`. -/
theorem r_nonpos (h : FiveSphereData r ρ η ω y σ a t p g) : r ≤ 0 := by
  rcases le_total r (1 / 80) with hr | hr
  · exact h.r_nonpos_of_le hr
  · have h1 := h.clear_eq_false (by linarith) 30 _ (h.mem_root hr)
    rw [FiveBox.clear_root] at h1
    exact absurd h1 (by decide)

end FiveSphereData

end HarmonicMap
