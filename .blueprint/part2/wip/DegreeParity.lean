module

public import P2.ParityParts
public import P2.AngularLength
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Link.SingularValues
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Defs.SixSphereExterior

/-!
# Even and odd degree masses of a link `u : S⁶ → S^k`

`main.tex` II.B.3 and II.B.45. The even (resp. odd) part `p` (resp. `z_o`) of a link carries exactly
the even (resp. odd) degree components, so the sums `∑_{even j} n_j = ∫ |p|²` and
`∑_{odd j} n_j = ∫ |z_o|²` with `n_j = ‖Π_j u‖²` (the degree masses).  The first harmonic sees only
the odd part, so `∫ |z_o - v|² = ∫ |z_o|² - s` with `v = Π₁ u` and `s = ‖v‖²`.  These parity
identities feed the comparison scalars `R₀`, `U`, `v_*` of chapter II.B.4.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- Smoothness of the `α`-th coordinate of a smooth link. -/
theorem contDiffOn_homExt_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt (fun ξ => u ξ α)) {0}ᶜ := by
  have heq : (fun ξ : 𝔼 6 => u ξ α) = fun ξ => ⟪u ξ, EuclideanSpace.single α 1⟫ := by
    funext ξ; rw [EuclideanSpace.inner_single_right]; simp
  rw [heq]
  exact ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const

/-- The degree-`j` mass of a link is nonnegative. -/
theorem degreeMass_nonneg (u : 𝔼 6 → 𝔼 k) (j : ℕ) : 0 ≤ degreeMass u j :=
  Finset.sum_nonneg fun α _ => harmonicComponentSq_nonneg 6 j (fun ξ => u ξ α)

/-- Continuity of `u` restricted to the sphere. -/
theorem continuous_sphere_u (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
  continuous_sphere_restrict hu.contDiffOn.continuousOn

/-- Continuity of the antipodal pullback of `u` restricted to the sphere. -/
theorem continuous_sphere_u_neg (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
  continuous_sphere_restrict (contDiffOn_homExt_comp_neg hu.contDiffOn).continuousOn

/-- Continuity of the even part of `u` restricted to the sphere. -/
theorem continuous_sphere_evenPart (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) := by
  simp only [evenPart]
  exact ((continuous_sphere_u hu).add (continuous_sphere_u_neg hu)).const_smul (1 / 2 : ℝ)

/-- Continuity of the odd part of `u` restricted to the sphere. -/
theorem continuous_sphere_oddPart (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) := by
  simp only [oddPart]
  exact ((continuous_sphere_u hu).sub (continuous_sphere_u_neg hu)).const_smul (1 / 2 : ℝ)

/-- **B2** (II.B.45 §4.2): the even and odd degree sums are the masses of the even and odd parts:
`∑_{even j} n_j = ∫ |p|²` and `∑_{odd j} n_j = ∫ |z_o|²`. -/
theorem hasSum_even_odd_degreeMass (hu : IsSmoothLink 6 k u) :
    HasSum (fun j => if Even j then degreeMass u j else 0)
        (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
      HasSum (fun j => if Even j then 0 else degreeMass u j)
        (∫ ξ, ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have hcont : ∀ α, ContDiffOn ℝ ∞ (homExt (fun ξ => u ξ α)) {0}ᶜ := contDiffOn_homExt_coord hu
  have hec : ∀ α, (fun ξ : 𝔼 6 => evenPart u ξ α) = fun ξ => 1 / 2 * (u ξ α + u (-ξ) α) :=
    fun α => by funext ξ; simp [evenPart, mul_add]
  have hoc : ∀ α, (fun ξ : 𝔼 6 => oddPart u ξ α) = fun ξ => 1 / 2 * (u ξ α - u (-ξ) α) :=
    fun α => by funext ξ; simp [oddPart, mul_sub]
  have hse : ∀ α, ContDiffOn ℝ ∞ (homExt (fun ξ => evenPart u ξ α)) {0}ᶜ := fun α => by
    rw [hec α]
    exact contDiffOn_const.mul ((hcont α).add (contDiffOn_homExt_comp_neg (hcont α)))
  have hso : ∀ α, ContDiffOn ℝ ∞ (homExt (fun ξ => oddPart u ξ α)) {0}ᶜ := fun α => by
    rw [hoc α]
    exact contDiffOn_const.mul ((hcont α).sub (contDiffOn_homExt_comp_neg (hcont α)))
  have hpe : ∀ α j, harmonicComponentSq 6 j (fun ξ => evenPart u ξ α)
      = if Even j then harmonicComponentSq 6 j (fun ξ => u ξ α) else 0 := fun α j => by
    rw [hec α]; exact harmonicComponentSq_evenPart (hcont α) j
  have hpo : ∀ α j, harmonicComponentSq 6 j (fun ξ => oddPart u ξ α)
      = if Even j then 0 else harmonicComponentSq 6 j (fun ξ => u ξ α) := fun α j => by
    rw [hoc α]; exact harmonicComponentSq_oddPart (hcont α) j
  have hL2e : ∀ α, HasSum (fun j => if Even j then harmonicComponentSq 6 j (fun ξ => u ξ α) else 0)
      (∫ ξ, ‖evenPart u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := fun α => by
    have h := sphere_l2_parseval 6 (fun ξ => evenPart u ξ α) (hse α)
    simp only [hpe α] at h; exact h
  have hL2o : ∀ α, HasSum (fun j => if Even j then 0 else harmonicComponentSq 6 j (fun ξ => u ξ α))
      (∫ ξ, ‖oddPart u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := fun α => by
    have h := sphere_l2_parseval 6 (fun ξ => oddPart u ξ α) (hso α)
    simp only [hpo α] at h; exact h
  have hintSplit : ∀ (w : 𝔼 6 → 𝔼 k)
      (hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6)),
      (∑ α, ∫ ξ, ‖w ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ‖w ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    intro w hw
    have hwint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖w (ξ : 𝔼 6) α‖ ^ 2)
        (sphereMeasure (𝔼 6)) := fun α => integrable_sphere_of_continuous 6 _
        (((EuclideanSpace.proj α).continuous.comp hw).norm.pow 2)
    rw [← integral_finsetSum _ (fun α _ => hwint α)]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun ξ => (EuclideanSpace.norm_sq_eq (w (ξ : 𝔼 6))).symm)
  constructor
  · have hev := hasSum_sum (s := Finset.univ) (fun α (_ : α ∈ Finset.univ) => hL2e α)
    rw [hintSplit (evenPart u) (continuous_sphere_evenPart hu)] at hev
    have hfe : (fun j => ∑ α : Fin (k + 1),
          if Even j then harmonicComponentSq 6 j (fun ξ => u ξ α) else 0)
        = (fun j => if Even j then degreeMass u j else 0) := by
      funext j; simp only [degreeMass, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [hfe] at hev; exact hev
  · have hod := hasSum_sum (s := Finset.univ) (fun α (_ : α ∈ Finset.univ) => hL2o α)
    rw [hintSplit (oddPart u) (continuous_sphere_oddPart hu)] at hod
    have hfo : (fun j => ∑ α : Fin (k + 1),
          if Even j then 0 else harmonicComponentSq 6 j (fun ξ => u ξ α))
        = (fun j => if Even j then 0 else degreeMass u j) := by
      funext j; simp only [degreeMass, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [hfo] at hod; exact hod

/-- **B3** (II.B.45 §4.2): the first harmonic of a link sees only its odd part. -/
theorem firstHarmonic_oddPart (hu : IsSmoothLink 6 k u) :
    firstHarmonic (oddPart u) = firstHarmonic u := by
  have hcu := continuous_sphere_u hu
  have hco := continuous_sphere_oddPart hu
  have hcoeff : ∀ y : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) :=
    fun y => continuous_subtype_val.inner continuous_const
  have iu : ∀ y : 𝔼 6, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) • u (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := fun y => integrable_sphere_of_continuous 6 _ ((hcoeff y).smul hcu)
  have ip : ∀ y : 𝔼 6, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), y⟫ : ℝ) • evenPart u (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    fun y => integrable_sphere_of_continuous 6 _ ((hcoeff y).smul (continuous_sphere_evenPart hu))
  have hzero : ∀ y : 𝔼 6,
      ∫ ξ, (⟪(ξ : 𝔼 6), y⟫ : ℝ) • evenPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := fun y => by
    have hodd : ∀ x : 𝔼 6, (fun x : 𝔼 6 => (⟪x, y⟫ : ℝ) • evenPart u x) (-x)
        = -(fun x : 𝔼 6 => (⟪x, y⟫ : ℝ) • evenPart u x) x := fun x => by
      have hev : evenPart u (-x) = evenPart u x := by
        simp only [evenPart, neg_neg]; rw [add_comm (u (-x)) (u x)]
      simp only [inner_neg_left, hev, neg_smul]
    exact sphere_integral_eq_zero_of_odd' (f := fun x : 𝔼 6 => (⟪x, y⟫ : ℝ) • evenPart u x) hodd
  have hsplit : ∀ ξ : 𝔼 6, ∀ y : 𝔼 6, (⟪ξ, y⟫ : ℝ) • oddPart u ξ
      = (⟪ξ, y⟫ : ℝ) • u ξ - (⟪ξ, y⟫ : ℝ) • evenPart u ξ := fun ξ y => by
    simp only [oddPart, evenPart]; module
  have hint_eq : ∀ y : 𝔼 6,
      ∫ ξ, (⟪(ξ : 𝔼 6), y⟫ : ℝ) • oddPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (⟪(ξ : 𝔼 6), y⟫ : ℝ) • u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := fun y => by
    have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ) • oddPart u (ξ : 𝔼 6))
        =ᵐ[sphereMeasure (𝔼 6)] (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪(ξ : 𝔼 6), y⟫ : ℝ) • u (ξ : 𝔼 6) - (⟪(ξ : 𝔼 6), y⟫ : ℝ) • evenPart u (ξ : 𝔼 6)) :=
      Filter.Eventually.of_forall fun ξ => hsplit (ξ : 𝔼 6) y
    rw [integral_congr_ae hae, integral_sub (iu y) (ip y), hzero y, sub_zero]
  ext y
  rw [firstHarmonic_apply (oddPart u) hco y, firstHarmonic_apply u hcu y, hint_eq y]

/-- The first-harmonic mass of the odd part equals that of `u`. -/
theorem firstHarmonicMass_oddPart (hu : IsSmoothLink 6 k u) :
    firstHarmonicMass (oddPart u) = firstHarmonicMass u := by
  simp only [firstHarmonicMass, firstHarmonic_oddPart hu]

/-- **B3** (II.B.45 §4.2), the residual form: `∫ |z_o - v|² = ∫ |z_o|² - s`, with `z_o = oddPart u`,
`v = firstHarmonic u`, `s = firstHarmonicMass u = n₁`. -/
theorem integral_normSq_oddPart_sub_firstHarmonic (hu : IsSmoothLink 6 k u) :
    ∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - firstHarmonicMass u := by
  have h := integral_normSq_sub_firstHarmonic (w := oddPart u) (continuous_sphere_oddPart hu)
  rw [firstHarmonic_oddPart hu, firstHarmonicMass_oddPart hu] at h
  exact h

end HarmonicMap
