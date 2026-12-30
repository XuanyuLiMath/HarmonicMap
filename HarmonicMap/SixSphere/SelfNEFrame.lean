module

public import HarmonicMap.SixSphere.SelfLIOperator

/-!
# Diagonal coordinates for the strong mean

III.7B.3 of `main.tex`. In the singular frame the operator acts
coordinatewise. Test the trace-free operator bound on each unit vector.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Diagonal action and the entrywise bound used to form the positive shift in (7B.2). -/
theorem self_ne_frame (S : Matrix (Fin 6) (Fin 6) ℝ) (ht : S.trace = 0)
    (hd : ∀ i j, i ≠ j → S i j = 0) :
    let p := 52 * ‖S‖ / 6.85
    (∀ z i, Matrix.toEuclideanLin S z i = S i i * z i) ∧ ∀ i, |S i i| ≤ 0.1203 * p := by
  intro p
  have he : S = diagonal (fun i => S i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, hd i j hij]
  have hs : Sᵀ = S := by rw [he, diagonal_transpose]
  have h (z : 𝔽) (i : Fin 6) : toEuclideanLin S z i = S i i * z i := by
    conv_lhs => rw [he]
    exact mulVec_diagonal (fun j => S j j) (fun j => z j) i
  refine ⟨h, fun i => ?_⟩
  let e : 𝔽 := PiLp.single 2 i 1
  have hi := ((toEuclideanLin S e).norm_apply_le i).trans (self_li_operator S hs ht e)
  rw [h, Real.norm_eq_abs] at hi
  simpa [e, p, PiLp.norm_single] using hi

end HarmonicMap
