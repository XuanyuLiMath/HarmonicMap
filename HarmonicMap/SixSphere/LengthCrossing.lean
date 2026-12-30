module

public import HarmonicMap.SixSphere.LengthTIntegral
public import HarmonicMap.SixSphere.LengthConvex

/-!
# The reverse-Hölder bound `χ_i ≤ chiRatioBound(m)·Γ_i²`

`main.tex` lines 3493–3509.  Write `A = ∫ t^{-1/2} Z_i`, `B = lapB m`, and compare `Z_i` with
`Z⁰(t) = (1 + b t)^{-m/2}`, `b = (B/A)²`, so that `∫ t^{-1/2} Z⁰ = A`.  Convexity of `Z_i^{-2/m}`
makes `{Z⁰ ≤ Z_i}` a down-interval `(0, t₀]`, so `(Z_i - Z⁰)(√t - √t₀) ≤ 0`; integrating and using
`∫ t^{-1/2}(Z_i - Z⁰) = 0` gives `∫ Z_i ≤ ∫ Z⁰ = 2A²/((m-2)B²)`.  With `χ_i = (7/2)∫ Z_i` and
`Γ_i = (35/32) A` this is `χ_i ≤ chiRatioBound(m)·Γ_i²` for `2 < m ≤ k_i`.
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `∫₀^∞ (1 + b t)^{-m/2} dt = 2/(b(m-2))` for `b > 0`, `m > 2`. -/
private theorem tIntM {b m : ℝ} (hb : 0 < b) (hm : 2 < m) :
    ∫ t in Ioi (0:ℝ), (1 + b * t) ^ (-m/2) = 2 / (b * (m - 2)) := by
  have hm2 : (0:ℝ) < m - 2 := by linarith
  set A : ℝ → ℝ := fun t => -(2 / (b * (m - 2))) * (1 + b * t) ^ (1 - m/2) with hA
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt A ((1 + b * t) ^ (-m/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + b * t := by nlinarith [mul_pos hb ht0]
    have hbd : HasDerivAt (fun t : ℝ => (1 + b * t) ^ (1 - m/2))
        (b * 1 * (1 - m/2) * (1 + b * t) ^ (1 - m/2 - 1)) t :=
      ((HasDerivAt.const_mul b (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hbd.const_mul (-(2 / (b * (m - 2))))
    convert h using 1
    rw [show (1 - m/2 - 1) = -m/2 by ring]
    field_simp
    ring
  have hcont : ContinuousWithinAt A (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    rw [hA]
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hb (show (0:ℝ) < m/2 - 1 by linarith)).const_mul
      (-(2 / (b * (m - 2))))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_)
    rw [hA, show (1 - m/2) = -(m/2 - 1) by ring]
  have hnn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ (1 + b * t) ^ (-m/2) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    exact (Real.rpow_pos_of_pos (by nlinarith [mul_pos hb ht0]) _).le
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim
  rw [key, hA]
  change (0:ℝ) - -(2 / (b * (m - 2))) * (1 + b * 0) ^ (1 - m/2) = 2 / (b * (m - 2))
  rw [mul_zero, add_zero, Real.one_rpow]
  ring

/-- `(1 + b t)^{-m/2}` is integrable on `(0,∞)` for `b > 0`, `m > 2`. -/
private theorem integrable_bt {b m : ℝ} (hb : 0 < b) (hm : 2 < m) :
    IntegrableOn (fun t => (1 + b * t) ^ (-m/2)) (Ioi 0) := by
  have hm2 : (0:ℝ) < m - 2 := by linarith
  set A : ℝ → ℝ := fun t => -(2 / (b * (m - 2))) * (1 + b * t) ^ (1 - m/2) with hA
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt A ((1 + b * t) ^ (-m/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + b * t := by nlinarith [mul_pos hb ht0]
    have hbd : HasDerivAt (fun t : ℝ => (1 + b * t) ^ (1 - m/2))
        (b * 1 * (1 - m/2) * (1 + b * t) ^ (1 - m/2 - 1)) t :=
      ((HasDerivAt.const_mul b (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hbd.const_mul (-(2 / (b * (m - 2))))
    convert h using 1
    rw [show (1 - m/2 - 1) = -m/2 by ring]
    field_simp
    ring
  have hcont : ContinuousWithinAt A (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    rw [hA]
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hb (show (0:ℝ) < m/2 - 1 by linarith)).const_mul
      (-(2 / (b * (m - 2))))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_)
    rw [hA, show (1 - m/2) = -(m/2 - 1) by ring]
  have hnn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ (1 + b * t) ^ (-m/2) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    exact (Real.rpow_pos_of_pos (by nlinarith [mul_pos hb ht0]) _).le
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim

/-- `t^{-1/2}(1 + b t)^{-m/2}` is integrable on `(0,∞)` for `b > 0`, `m ≥ 2`. -/
private theorem integrable_sqrtinv_bt {b m : ℝ} (hb : 0 < b) (hm : 2 ≤ m) :
    IntegrableOn (fun t => t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2)) (Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-m/2)) (Ioi 0) :=
    lapB_integrableOn hm
  have hgb : IntegrableOn (fun t : ℝ => (b * t) ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-m/2)) 0 hb).mpr (by rw [mul_zero]; exact hg)
  refine (hgb.const_mul (b ^ ((1:ℝ)/2))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := ht
  rw [Real.mul_rpow hb.le ht0.le,
    show b ^ ((1:ℝ)/2) * (b ^ (-(1:ℝ)/2) * t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2))
      = (b ^ ((1:ℝ)/2) * b ^ (-(1:ℝ)/2)) * (t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2)) by ring,
    ← Real.rpow_add hb]
  norm_num

/-- `∫₀^∞ t^{-1/2}(1 + b t)^{-m/2} dt = b^{-1/2} · lapB m` for `b > 0`. -/
private theorem tIntHalfM {b m : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2) = b ^ (-(1:ℝ)/2) * lapB m := by
  have hg : (∫ t in Ioi (0:ℝ), (b * t) ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2))
      = b⁻¹ • lapB m := by
    have h := integral_comp_mul_left_Ioi
      (fun u => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-m/2)) 0 hb
    rw [mul_zero] at h
    rw [lapB]
    exact h
  have hpt : ∀ t ∈ Ioi (0:ℝ), (b * t) ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2)
      = b ^ (-(1:ℝ)/2) * (t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    rw [Real.mul_rpow hb.le ht0.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hg
  set C := ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + b * t) ^ (-m/2) with hC
  have hrne : b ^ (-(1:ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hrinv : b⁻¹ = b ^ (-(1:ℝ)/2) * b ^ (-(1:ℝ)/2) := by
    rw [← Real.rpow_add hb, show (-(1:ℝ)/2 + -(1:ℝ)/2) = -(1:ℝ) by ring, Real.rpow_neg_one]
  rw [smul_eq_mul, hrinv] at hg
  have hmul : b ^ (-(1:ℝ)/2) * C = b ^ (-(1:ℝ)/2) * (b ^ (-(1:ℝ)/2) * lapB m) := by
    rw [hg]; ring
  have hCeq := mul_left_cancel₀ hrne hmul
  rw [hCeq]

/-- **Abstract single-crossing bound.**  Let `Z, Z⁰ > 0` on `[0,∞)` with `Z(0) = 1`, let `c < 0`,
`(Z⁰ t)^c = 1 + b t`, and `Z^c` convex.  If both functions and their `t^{-1/2}` weightings are
integrable on `(0,∞)` and `∫ t^{-1/2} Z = ∫ t^{-1/2} Z⁰`, then `∫ Z ≤ ∫ Z⁰`. -/
private theorem intZ_le_of_convex {Z Z0 : ℝ → ℝ} {b c : ℝ} (hcneg : c < 0)
    (hZpos : ∀ t, 0 ≤ t → 0 < Z t) (hZ0pos : ∀ t, 0 ≤ t → 0 < Z0 t) (hZ00 : Z 0 = 1)
    (hZ0pow : ∀ t, 0 ≤ t → (Z0 t) ^ c = 1 + b * t)
    (hconv : ConvexOn ℝ (Ici 0) (fun t => (Z t) ^ c))
    (hZint : IntegrableOn Z (Ioi 0)) (hZ0int : IntegrableOn Z0 (Ioi 0))
    (hZhalfint : IntegrableOn (fun t => t ^ (-(1 : ℝ) / 2) * Z t) (Ioi 0))
    (hZ0halfint : IntegrableOn (fun t => t ^ (-(1 : ℝ) / 2) * Z0 t) (Ioi 0))
    (hhalf : (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Z t)
      = ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Z0 t) :
    (∫ t in Ioi (0:ℝ), Z t) ≤ ∫ t in Ioi (0:ℝ), Z0 t := by
  -- the down-set property `{Z⁰ ≤ Z}` is down-closed
  have hDS : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ → t₁ ≤ t₂ → Z0 t₂ ≤ Z t₂ → Z0 t₁ ≤ Z t₁ := by
    intro t₁ t₂ h1 h2 h12 hZ2
    have hG2 : (Z t₂) ^ c ≤ 1 + b * t₂ := by
      rw [← hZ0pow t₂ h2.le]
      exact (Real.rpow_le_rpow_iff_of_neg (hZpos t₂ h2.le) (hZ0pos t₂ h2.le) hcneg).mpr hZ2
    set lam := t₁ / t₂ with hlam
    have hlam0 : 0 ≤ lam := le_of_lt (div_pos h1 h2)
    have hlam1 : 0 ≤ 1 - lam := by
      have := (div_le_one h2).mpr h12; rw [← hlam] at this; linarith
    have hcv := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2.le) hlam1 hlam0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hcv
    rw [hZ00, Real.one_rpow] at hcv
    have harg : lam * t₂ = t₁ := by rw [hlam]; field_simp
    rw [harg] at hcv
    have hlbt : lam * (b * t₂) = b * t₁ := by rw [← harg]; ring
    have hRHS : (1 - lam) * 1 + lam * (1 + b * t₂) = 1 + b * t₁ := by
      rw [← harg]; ring
    have hbound : (Z t₁) ^ c ≤ 1 + b * t₁ := by
      have hstep : lam * (Z t₂) ^ c ≤ lam * (1 + b * t₂) :=
        mul_le_mul_of_nonneg_left hG2 hlam0
      calc (Z t₁) ^ c ≤ (1 - lam) * 1 + lam * (Z t₂) ^ c := hcv
        _ ≤ (1 - lam) * 1 + lam * (1 + b * t₂) := by linarith
        _ = 1 + b * t₁ := hRHS
    rw [← hZ0pow t₁ h1.le] at hbound
    exact (Real.rpow_le_rpow_iff_of_neg (hZpos t₁ h1.le) (hZ0pos t₁ h1.le) hcneg).mp hbound
  -- the vanishing first moment of `Z - Z⁰`
  have hDhalf0 : (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) = 0 := by
    have hsub : (fun t => t ^ (-(1:ℝ)/2) * (Z t - Z0 t))
        = (fun t => t ^ (-(1:ℝ)/2) * Z t - t ^ (-(1:ℝ)/2) * Z0 t) := by funext t; ring
    rw [hsub, integral_sub hZhalfint hZ0halfint, hhalf, sub_self]
  have hintDhalf : IntegrableOn (fun t => t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) (Ioi 0) := by
    have he : (fun t => t ^ (-(1:ℝ)/2) * (Z t - Z0 t))
        = (fun t => t ^ (-(1:ℝ)/2) * Z t - t ^ (-(1:ℝ)/2) * Z0 t) := by funext t; ring
    rw [he]; exact hZhalfint.sub hZ0halfint
  -- reduce to `∫ (Z - Z⁰) ≤ 0`
  rw [← sub_nonpos, ← integral_sub hZint hZ0int]
  by_cases hA : ∀ t ∈ Ioi (0:ℝ), Z t ≤ Z0 t
  · exact setIntegral_nonpos measurableSet_Ioi (fun t ht => by linarith [hA t ht])
  · simp only [not_forall, not_le] at hA
    obtain ⟨t₁, ht₁, ht₁lt⟩ := hA
    have ht₁0 : (0:ℝ) < t₁ := ht₁
    set P : Set ℝ := {t : ℝ | 0 < t ∧ Z0 t ≤ Z t} with hP
    have ht₁P : t₁ ∈ P := ⟨ht₁0, le_of_lt ht₁lt⟩
    have hPne : P.Nonempty := ⟨t₁, ht₁P⟩
    by_cases hbdd : BddAbove P
    · -- bounded: `t₀ = sSup P` is a genuine crossing point
      set t₀ := sSup P with ht₀
      have hsign : ∀ t ∈ Ioi (0:ℝ), (Z t - Z0 t) * (Real.sqrt t - Real.sqrt t₀) ≤ 0 := by
        intro t ht
        have ht0 : (0:ℝ) < t := ht
        rcases lt_trichotomy t t₀ with hlt | heq | hgt
        · obtain ⟨t', ht'P, htt'⟩ := exists_lt_of_lt_csSup hPne hlt
          have hDt : Z0 t ≤ Z t := hDS ht0 ht'P.1 htt'.le ht'P.2
          have hsqrtle : Real.sqrt t ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt hlt.le
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        · exact le_of_eq (by rw [heq, sub_self, mul_zero])
        · have hnotP : t ∉ P := fun htP => absurd (le_csSup hbdd htP) (not_le.mpr hgt)
          have hDt : Z t < Z0 t := by
            by_contra hcon; exact hnotP ⟨ht0, not_lt.mp hcon⟩
          have hsqrtlt : Real.sqrt t₀ ≤ Real.sqrt t := Real.sqrt_le_sqrt hgt.le
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hpt : ∀ t ∈ Ioi (0:ℝ),
          (Z t - Z0 t) - Real.sqrt t₀ * (t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) ≤ 0 := by
        intro t ht
        have ht0 : (0:ℝ) < t := ht
        have hts : t ^ (-(1:ℝ)/2) * Real.sqrt t = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; norm_num
        have hid : (Z t - Z0 t) - Real.sqrt t₀ * (t ^ (-(1:ℝ)/2) * (Z t - Z0 t))
            = t ^ (-(1:ℝ)/2) * ((Z t - Z0 t) * (Real.sqrt t - Real.sqrt t₀)) := by
          rw [show t ^ (-(1:ℝ)/2) * ((Z t - Z0 t) * (Real.sqrt t - Real.sqrt t₀))
              = (t ^ (-(1:ℝ)/2) * Real.sqrt t) * (Z t - Z0 t)
                - Real.sqrt t₀ * (t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) from by ring, hts, one_mul]
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0.le _) (hsign t ht)
      have hintD : IntegrableOn (fun t => Z t - Z0 t) (Ioi 0) := hZint.sub hZ0int
      have hle0 := setIntegral_nonpos (μ := volume) measurableSet_Ioi hpt
      rw [integral_sub hintD (hintDhalf.const_mul (Real.sqrt t₀)), integral_const_mul,
        hDhalf0, mul_zero, sub_zero] at hle0
      exact hle0
    · -- unbounded: `Z⁰ ≤ Z` everywhere, so the vanishing moment forces `Z = Z⁰` a.e.
      have hall : ∀ t ∈ Ioi (0:ℝ), Z0 t ≤ Z t := by
        intro t ht
        have ht0 : (0:ℝ) < t := ht
        obtain ⟨t', ht'P, htt'⟩ := not_bddAbove_iff.mp hbdd t
        exact hDS ht0 ht'P.1 htt'.le ht'P.2
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : (0:ℝ) < t := ht
        exact mul_nonneg (Real.rpow_nonneg ht0.le _) (by linarith [hall t ht])
      have hae0 : (fun t => t ^ (-(1:ℝ)/2) * (Z t - Z0 t)) =ᵐ[volume.restrict (Ioi 0)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hintDhalf).mp hDhalf0
      have hae1 : (fun t => Z t - Z0 t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
        filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with t htz ht
        have ht0 : (0:ℝ) < t := ht
        have hrpow : (0:ℝ) < t ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos ht0 _
        simp only [Pi.zero_apply] at htz ⊢
        rcases mul_eq_zero.mp htz with h | h
        · exact absurd h hrpow.ne'
        · exact h
      rw [integral_congr_ae hae1]
      simp

/-- `Z_i(0) = 1`. -/
private theorem zOne_at_zero (i : Fin 7) : jKer x 0 / (1 + x i * 0) = 1 := by
  have h1 : prodKernel x 0 = 1 := by rw [prodKernel]; simp
  rw [jKer, h1]; simp

/-- `lapB m > 0` for `m ≥ 2`. -/
theorem lapB_pos {m : ℝ} (hm : 2 ≤ m) : 0 < lapB m := by
  rw [lapB, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [show (Function.support fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-m/2)) ∩ Ioi 0 = Ioi 0
        from ?_]
    · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · ext t; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
      refine ⟨fun h => h.2, fun ht => ⟨?_, ht⟩⟩
      exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (by linarith) _)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (by linarith) _)
  · exact lapB_integrableOn hm

/-- **(E.IM, reverse Hölder)** (`main.tex` lines 3493–3509): `χ_i ≤ chiRatioBound(m)·Γ_i²` for
`2 < m ≤ k_i`. -/
theorem lengthChi_le (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.51)
    (i : Fin 7) {m : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i) :
    lengthChi x i ≤ chiRatioBound m * lengthGamma x i ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hm2 : (0:ℝ) < m - 2 := by linarith
  set B : ℝ := lapB m with hBdef
  have hBpos : 0 < B := lapB_pos hm.le
  set A : ℝ := ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t)) with hAdef
  have hbg : lengthGamma x i = (35/32) * A := bridgeGamma hx hsum hd i
  have hApos : 0 < A := by
    have h := lengthGamma_pos_lap hx hsum hd i
    rw [hbg] at h
    exact (mul_pos_iff_of_pos_left (show (0:ℝ) < 35/32 by norm_num)).mp h
  set bb : ℝ := (B / A) ^ 2 with hbbdef
  have hBApos : 0 < B / A := div_pos hBpos hApos
  have hbbpos : 0 < bb := by rw [hbbdef]; positivity
  -- `bb^{-1/2} = A/B`
  have hbbhalf : bb ^ (-(1:ℝ)/2) = A / B := by
    rw [hbbdef, ← Real.rpow_natCast (B / A) 2, ← Real.rpow_mul hBApos.le,
      show ((2:ℕ):ℝ) * (-(1:ℝ)/2) = -1 by norm_num, Real.rpow_neg_one, inv_div]
  -- the two `Z⁰` integrals
  have hZ0half : (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + bb * t) ^ (-m/2)) = A := by
    rw [tIntHalfM hbbpos, hbbhalf, ← hBdef, div_mul_cancel₀ _ hBpos.ne']
  have hZ0 : (∫ t in Ioi (0:ℝ), (1 + bb * t) ^ (-m/2)) = 2 * A ^ 2 / ((m - 2) * B ^ 2) := by
    rw [tIntM hbbpos hm, hbbdef]
    field_simp
  -- the single-crossing bound `∫ Z ≤ ∫ Z⁰`
  have hZle : (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t))
      ≤ ∫ t in Ioi (0:ℝ), (1 + bb * t) ^ (-m/2) := by
    refine intZ_le_of_convex (Z := fun t => jKer x t / (1 + x i * t))
      (Z0 := fun t => (1 + bb * t) ^ (-m/2)) (b := bb) (c := -(2:ℝ)/m)
      (by apply div_neg_of_neg_of_pos <;> [norm_num; exact hm0])
      (fun t ht => zOne_pos hx ht i)
      (fun t ht => Real.rpow_pos_of_pos (by nlinarith [mul_nonneg hbbpos.le ht]) _)
      (zOne_at_zero i) (fun t ht => ?_)
      (convexOn_zOne_rpow hx hsum i hm hmk)
      (integrable_jKerDiv1 hx hsum hd i) (integrable_bt hbbpos hm)
      (integrable_jKerSqrtDiv1 hx hsum hd i) (integrable_sqrtinv_bt hbbpos hm.le) ?_
    · -- `(Z⁰ t)^{-2/m} = 1 + bb t`
      have hbt : (0:ℝ) < 1 + bb * t := by nlinarith [mul_nonneg hbbpos.le ht]
      rw [← Real.rpow_mul hbt.le, show (-m/2) * (-(2:ℝ)/m) = (1:ℝ) from by field_simp,
        Real.rpow_one]
    · -- the first-moment equality
      rw [hZ0half, ← hAdef]
  -- assemble
  have hchiB : lengthChi x i = (7/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) :=
    bridgeChi hx hsum hd i
  have hZle2 : (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t)) ≤ 2 * A ^ 2 / ((m - 2) * B ^ 2) := by
    rw [← hZ0]; exact hZle
  have hD : (0:ℝ) < (m - 2) * B ^ 2 := by positivity
  rw [hchiB, hbg, chiRatioBound, ← hBdef]
  have hrhs : 7168 / 1225 / ((m - 2) * B ^ 2) * ((35/32) * A) ^ 2
      = 7 * A ^ 2 / ((m - 2) * B ^ 2) := by field_simp; ring
  rw [hrhs]
  calc (7/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t)
      ≤ (7/2) * (2 * A ^ 2 / ((m - 2) * B ^ 2)) :=
        mul_le_mul_of_nonneg_left hZle2 (by norm_num)
    _ = 7 * A ^ 2 / ((m - 2) * B ^ 2) := by ring

end HarmonicMap
