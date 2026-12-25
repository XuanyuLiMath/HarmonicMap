module

public import P2.QuadraticEnergy
public import P2.DegreeCoupling
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.CurrentOperator

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The per-coordinate degree-three ladder identity, for an abstract degree-three harmonic `φ`. -/
private theorem cubicMass_key {φ : Lp ℝ 2 (sphereMeasure (𝔼 6))}
    (hφ : φ ∈ sphericalHarmonic 6 3) (hc0 : (∑ i, (1 - x i)) = 0) :
    13 * ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) φ, φ⟫
      = 6 * ‖φ‖ ^ 2 - 22 * ∑ i, x i * ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) φ)‖ ^ 2 := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hcard : Fintype.card (Fin 7) = 6 + 1 := by simp
  have h1 := inner_quadraticOp_self (d := 6) hm (fun i => 1 - x i) 2 hφ
  have h2 := sum_normSq_step (d := 6) hm (sum_sphereMul_basis e) hcard 2 hφ
  have hzero : (∑ i, (1 - x i)) * ‖φ‖ ^ 2 = 0 := by rw [hc0]; ring
  have hs1 : (∑ i, (1 - x i)
        * ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2)
      = (∑ i, ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2)
        - ∑ i, x i * ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  push_cast at h1 h2
  nlinarith [h1, h2, hzero, hs1]

/-- The summation step, stated for an abstract family `P` and abstract weights `G`, so that the
rewrites run on rigid variables rather than on the concrete `Lp` projections. -/
private lemma sum_cubic_combine {ι : Type*} [Fintype ι]
    {m : Fin 7 → (Lp ℝ 2 (sphereMeasure (𝔼 6))) →L[ℝ] Lp ℝ 2 (sphereMeasure (𝔼 6))}
    {c : Fin 7 → ℝ} {P : ι → Lp ℝ 2 (sphereMeasure (𝔼 6))} {G : Fin 7 → ι → ℝ} {W D : ℝ}
    (hW : W = ∑ α, ⟪quadraticOp m c (P α), P α⟫) (hD : D = ∑ α, ‖P α‖ ^ 2)
    (hkey : ∀ α, 13 * ⟪quadraticOp m c (P α), P α⟫ = 6 * ‖P α‖ ^ 2 - 22 * ∑ i, x i * G i α) :
    13 * W = 6 * D - 22 * ∑ i, x i * ∑ α, G i α := by
  rw [hW, hD, Finset.mul_sum, Finset.sum_congr rfl fun α _ => hkey α, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- C9. The degree-three ladder identity (E.TC lead term):
`13 M₃ = 6 n₃ - 22 ∑ᵢ xᵢ ∑_α ‖P₂(ξᵢ u₃,α)‖²`. -/
theorem cubicMass_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    13 * weightedMass u 3 = 6 * degreeMass u 3
      - 22 * ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2 := by
  have h7 : ∑ i, x i = 7 := (frame_weights hF hs).2.2
  have hc0 : (∑ i, (1 - x i)) = (0 : ℝ) := by rw [Finset.sum_sub_distrib, h7]; simp
  exact sum_cubic_combine (m := fun i => sphereMul 6 (e i)) (c := fun i => 1 - x i)
    (P := fun α => harmonicProj 6 3 fun ξ => u ξ α)
    (G := fun i α => ‖(sphericalHarmonic 6 2).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2)
    (by rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
        exact integral_lengthDefect_inner hF hs 3 3)
    (degreeMass_eq u 3)
    (fun α => cubicMass_key (φ := harmonicProj 6 3 fun ξ => u ξ α) (harmonicProj_mem 6 3 _) hc0)

end HarmonicMap
