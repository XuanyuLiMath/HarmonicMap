module

public import HarmonicMap.SixSphere.SelfOSPolar
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Ring

/-!
# The paired first harmonics of a smooth link

III.4G.4 of `main.tex`. Taking the even part in height commutes with
forming the angular moment matrix. The even and odd matrices therefore
give both the mass and the trace-corrected pairing in (4G.1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem os_polar_even (x y : 𝔽 → 𝔽)
    (hx : Continuous fun η : 𝕋 => x η) (hy : Continuous fun η : 𝕋 => y η) :
    let M := fun b : 𝔽 → 𝔽 => Matrix.of (fun i j : Fin 6 =>
      6 * ∫ η : 𝕋, b η i * (η : 𝔽) j ∂σ)
    let b := fun w => (1 / 2 : ℝ) • (x w + y w)
    ∀ k, ⇑(harmonicProj 5 1 (fun η : 𝕋 => b η k)) =ᵐ[σ]
      fun η => Matrix.toEuclideanLin ((1 / 2 : ℝ) • (M x + M y)) (η : 𝔽) k := by
  intro M b
  have hb : Continuous fun η : 𝕋 => b η := (hx.add hy).const_smul (1 / 2 : ℝ)
  have hm : M b = (1 / 2 : ℝ) • (M x + M y) := by
    ext i j
    have hi (w : 𝔽 → 𝔽) (hw : Continuous fun η : 𝕋 => w η) :
        Integrable (fun η : 𝕋 => w η i * (η : 𝔽) j) σ :=
      integrable_sphere_of_continuous 5 _ (((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp
        hw).mul ((EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
    have h (η : 𝕋) : b η i * (η : 𝔽) j =
        1 / 2 * (x η i * (η : 𝔽) j + y η i * (η : 𝔽) j) := by
      change 1 / 2 * (x η i + y η i) * (η : 𝔽) j = _
      rw [mul_assoc, add_mul]
    simp only [M, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h]
    rw [integral_const_mul, integral_add (hi x hx) (hi y hy)]
    ring
  have hp : degreePart 5 1 b =ᵐ[σ] fun η => Matrix.toEuclideanLin (M b) (η : 𝔽) :=
    (self_angular_linear (b := b) hb).1
  rw [hm] at hp
  intro k
  filter_upwards [hp] with η hη
  exact congrArg (fun v : 𝔽 => v k) hη

/-- The even mass and mixed first-mode pairing in the frame of the link. -/
theorem self_os_polar_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let B := fun t k => harmonicProj 5 1 (fun η : 𝕋 =>
      ((1 / 2 : ℝ) • (q t η + (-1 : ℝ) • q (-t) η)) k)
    let X := fun t k => harmonicProj 5 1 (fun η : 𝕋 =>
      ((1 / 2 : ℝ) • (q t η + (1 : ℝ) • q (-t) η)) k)
    ∀ t ∈ Icc (-1 : ℝ) 1, (∑ k, ‖X t k‖ ^ 2) = ‖A t‖ ^ 2 / 6 ∧
      (∑ i, ⟪B t i, X t i⟫) - selfAKTrace (O t) * selfAKTrace (A t) =
        (selfAKSym (O t) * (selfAKSym (A t))ᵀ).trace +
          (selfAKSkew (O t) * (selfAKSkew (A t))ᵀ).trace := by
  intro ι a r Z q A₀ O A B X t ht
  have cq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => q z η :=
    (self_aw_slice (self_aw_coordinates hu e f).2 hz).sub continuous_subtype_val
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hX : ∀ i, ⇑(X t i) =ᵐ[σ] fun η => Matrix.toEuclideanLin (A t) (η : 𝔽) i := by
    simp only [X, one_smul]
    exact os_polar_even (q t) (q (-t)) (cq t ht) (cq (-t) hn)
  have hB : ∀ i, ⇑(B t i) =ᵐ[σ] fun η => Matrix.toEuclideanLin (O t) (η : 𝔽) i :=
    (self_oc_five_linear hu e f t ht).1
  exact ⟨(self_oc_four_mass (A t) hX).symm, self_os_polar (O t) (A t) hB hX⟩

end HarmonicMap
