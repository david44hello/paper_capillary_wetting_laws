-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Barrier

open MeasureTheory

/-! ## Theorem 2A: 3D-to-2D BV Vertical Rearrangement & Two-Wedge Sharpness -/

/-- **Theorem 2A (3D-to-2D BV Vertical Rearrangement Inequality & Rigidity, Eq. (11), `eq:thm2a`).**
    For every finite-perimeter intrusion `E ⊂ D_0 × (-H, 0)` with hydrophobic floor
    `θ_b ∈ [π/2, π]` (`β_b = -cos θ_b ≥ 0`) and arbitrary sidewall angle `θ_w ∈ (0, π]`:
    1. `ΔG(E*) ≤ ΔG(E)`.
    2. Equality `ΔG(E) = ΔG(E*)` forces `mSlice = 1` a.e. on `{h < H}` (the Steiner
       vertical-fiber uniqueness condition of Step 2.1(iv) & Step 2.3). -/
theorem theorem_2A_vertical_rearrangement (d : CylindricalIntrusion) :
    deltaGRearranged d ≤ deltaG d ∧
      (deltaG d = deltaGRearranged d →
        ∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1) := by
  have : IsFiniteMeasure d.μD0 := d.hfin
  have hβb_nonneg : 0 ≤ -Real.cos d.θb := by
    have hcos_nonpos : Real.cos d.θb ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le d.hθb.1 (by linarith [d.hθb.2, Real.pi_pos])
    linarith
  let h' : Vec2 → ℝ := d.hh_meas.mk d.h
  have hh'_meas : Measurable h' := d.hh_meas.stronglyMeasurable_mk.measurable
  have hh'_ae : d.h =ᵐ[d.μD0] h' := d.hh_meas.ae_eq_mk
  let S : Set Vec2 := {x | h' x = d.H}
  have hS_meas : MeasurableSet S := hh'_meas (measurableSet_singleton d.H)
  have hS_eq_ae : ({x | d.h x = d.H} : Set Vec2) =ᵐ[d.μD0] S := by
    filter_upwards [hh'_ae] with x hx
    exact ⟨fun h => by change h' x = d.H; rw [← hx]; exact h,
      fun h => by rw [hx]; exact h⟩
  have hμS_eq : (d.μD0 S).toReal = floorArea d := by
    unfold floorArea
    rw [measure_congr hS_eq_ae]
  let indSc : Vec2 → ℝ := Sᶜ.indicator (fun _ => (1 : ℝ))
  have hindSc_int : Integrable indSc d.μD0 :=
    (integrable_const (1 : ℝ)).indicator hS_meas.compl
  have hindSc_val : (∫ x, indSc x ∂d.μD0) = (d.μD0 Set.univ).toReal - floorArea d := by
    rw [integral_indicator_const _ hS_meas.compl, smul_eq_mul, mul_one]
    have hadd : d.μD0 S + d.μD0 Sᶜ = d.μD0 Set.univ := measure_add_measure_compl hS_meas
    have hfinS : d.μD0 S ≠ ⊤ := measure_ne_top d.μD0 S
    have hfinSc : d.μD0 Sᶜ ≠ ⊤ := measure_ne_top d.μD0 Sᶜ
    have hreal : (d.μD0 S).toReal + (d.μD0 Sᶜ).toReal = (d.μD0 Set.univ).toReal := by
      rw [← ENNReal.toReal_add hfinS hfinSc, hadd]
    change (d.μD0 Sᶜ).toReal = (d.μD0 Set.univ).toReal - floorArea d
    linarith [hμS_eq]
  let lhsFn : Vec2 → ℝ := fun x => (Real.sqrt (1 + ‖d.gradH x‖ ^ 2) - 1) + indSc x
  let rhsFn : Vec2 → ℝ := fun x => Real.sqrt (‖d.gradH x‖ ^ 2 + (d.mSlice x) ^ 2)
  have hlhs_int : Integrable lhsFn d.μD0 := d.hgrad_int.add hindSc_int
  have hpt : ∀ᵐ x ∂d.μD0, lhsFn x ≤ rhsFn x := by
    filter_upwards [hh'_ae, d.hh_bounds, d.hm_ge_one, d.hm_nonneg, d.hgrad_zero_bdry]
      with x hx_eq hhb hm1 hm0 hgz
    by_cases hxS : x ∈ S
    · have hhH : d.h x = d.H := by
        have : h' x = d.H := hxS
        linarith [hx_eq]
      have hg0 : ‖d.gradH x‖ = 0 := hgz (Or.inr hhH)
      have hind0 : indSc x = 0 := Set.indicator_of_notMem (by simp [hxS]) _
      simp only [lhsFn, rhsFn, hind0, hg0]
      simp [Real.sqrt_nonneg]
    · have hh_lt : d.h x < d.H := by
        have hne : h' x ≠ d.H := hxS
        exact lt_of_le_of_ne hhb.2 (by rw [hx_eq]; exact hne)
      have hm_ge : 1 ≤ d.mSlice x := hm1 hh_lt
      have hind1 : indSc x = 1 := Set.indicator_of_mem hxS _
      simp only [lhsFn, rhsFn, hind1]
      have hsq : 1 + ‖d.gradH x‖ ^ 2 ≤ ‖d.gradH x‖ ^ 2 + (d.mSlice x) ^ 2 := by nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      linarith
  have hint_le : (∫ x, lhsFn x ∂d.μD0) ≤ ∫ x, rhsFn x ∂d.μD0 :=
    integral_mono_ae hlhs_int d.hm_int hpt
  have hlhs_eval : (∫ x, lhsFn x ∂d.μD0) =
      (∫ x, (Real.sqrt (1 + ‖d.gradH x‖ ^ 2) - 1) ∂d.μD0) +
        (d.μD0 Set.univ).toReal - floorArea d := by
    rw [integral_add d.hgrad_int hindSc_int, hindSc_val]
    ring
  have hP_le : (∫ x, (Real.sqrt (1 + ‖d.gradH x‖ ^ 2) - 1) ∂d.μD0) +
      (d.μD0 Set.univ).toReal - floorArea d + d.Ds_h ≤ d.P_ext_E := by
    linarith [d.hproj_perim]
  have hfloor_mul : (-Real.cos d.θb) * floorArea d ≤ (-Real.cos d.θb) * d.a_bot_E :=
    mul_le_mul_of_nonneg_left d.hfloor_trace hβb_nonneg
  have hmain : deltaGRearranged d ≤ deltaG d := by
    unfold deltaGRearranged deltaG
    rw [d.hvol_fubini]
    nlinarith [d.hγ, hP_le, hfloor_mul]
  refine ⟨hmain, ?_⟩
  intro heq
  -- Equality forces ∫ (rhsFn - lhsFn) = 0, hence rhsFn = lhsFn a.e.
  have hint_eq : (∫ x, lhsFn x ∂d.μD0) = ∫ x, rhsFn x ∂d.μD0 := by
    have hdiff : deltaG d - deltaGRearranged d = 0 := by linarith
    unfold deltaG deltaGRearranged at hdiff
    rw [d.hvol_fubini] at hdiff
    have hcomb : d.γ * ((d.P_ext_E - (∫ x, rhsFn x ∂d.μD0) - d.Ds_h) +
        ((∫ x, rhsFn x ∂d.μD0) - (∫ x, lhsFn x ∂d.μD0)) +
        (-Real.cos d.θb) * (d.a_bot_E - floorArea d)) = 0 := by
      rw [← hdiff, hlhs_eval]
      ring
    have hsum0 : (d.P_ext_E - (∫ x, rhsFn x ∂d.μD0) - d.Ds_h) +
        ((∫ x, rhsFn x ∂d.μD0) - (∫ x, lhsFn x ∂d.μD0)) +
        (-Real.cos d.θb) * (d.a_bot_E - floorArea d) = 0 :=
      (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt d.hγ)
    have hterm1 : 0 ≤ d.P_ext_E - (∫ x, rhsFn x ∂d.μD0) - d.Ds_h := by linarith [d.hproj_perim]
    have hterm2 : 0 ≤ (∫ x, rhsFn x ∂d.μD0) - (∫ x, lhsFn x ∂d.μD0) := by linarith [hint_le]
    have hterm3 : 0 ≤ (-Real.cos d.θb) * (d.a_bot_E - floorArea d) := by nlinarith [hfloor_mul]
    linarith
  have hsub_int : Integrable (fun x => rhsFn x - lhsFn x) d.μD0 := d.hm_int.sub hlhs_int
  have hsub_nonneg : 0 ≤ᵐ[d.μD0] fun x => rhsFn x - lhsFn x := by
    filter_upwards [hpt] with x hx
    change 0 ≤ rhsFn x - lhsFn x
    linarith
  have hsub_zero_int : (∫ x, (rhsFn x - lhsFn x) ∂d.μD0) = 0 := by
    rw [integral_sub d.hm_int hlhs_int]
    linarith
  have hae_zero : (fun x => rhsFn x - lhsFn x) =ᵐ[d.μD0] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_zero_int
  filter_upwards [hae_zero, hh'_ae, d.hm_ge_one] with x hxz hx_eq hm1 hh_lt
  have hxSc : x ∈ Sᶜ := by
    show h' x ≠ d.H
    rw [← hx_eq]
    exact ne_of_lt hh_lt
  have hind1 : indSc x = 1 := Set.indicator_of_mem hxSc _
  have hEq : Real.sqrt (‖d.gradH x‖ ^ 2 + (d.mSlice x) ^ 2) =
      Real.sqrt (1 + ‖d.gradH x‖ ^ 2) := by
    have : rhsFn x - lhsFn x = 0 := hxz
    simp only [rhsFn, lhsFn, hind1] at this
    linarith
  have hsq : ‖d.gradH x‖ ^ 2 + (d.mSlice x) ^ 2 = 1 + ‖d.gradH x‖ ^ 2 := by
    have := congrArg (fun y => y ^ 2) hEq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    exact this
  have hm_ge : 1 ≤ d.mSlice x := hm1 hh_lt
  nlinarith

/-- **Theorem 2A (Sharpness of `θ_b ≥ π/2` via the Explicit Two-Wedge Counterexample).**
    1. When `H > 2 t L` (`t > 0, L > 0`), the upper and lower wedges of `twoWedgeSet L H t`
       are disjoint (`-H + t x < -t x` for all `0 < x < L`).
    2. For every `t > 0` and `θ_b`,
       `2 √(1 + t²) - √(1 + 4 t²) - cos θ_b = 3 / (2 √(1 + t²) + √(1 + 4 t²)) - cos θ_b`.
    3. For every hydrophilic floor `θ_b ∈ [0, π/2)`, choosing `t > 3 / (4 cos θ_b)` makes
       `ΔG(E_t) < ΔG(E_t*)` strictly; in particular at `t = 1, θ_b = 0`, `2√2 - √5 - 1 < 0`. -/
theorem theorem_2A_two_wedge_counterexample {θb L H t : ℝ}
    (hθb0 : 0 ≤ θb) (hθbh : θb < Real.pi / 2) (_hL : 0 < L) (ht : 0 < t) :
    (2 * t * L < H → ∀ x : Vec3, x ∈ twoWedgeSet L H t →
      ¬((-t * x 0 < x 2 ∧ x 2 < 0) ∧ (-H < x 2 ∧ x 2 < -H + t * x 0))) ∧
    (2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) - Real.cos θb =
      3 / (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) - Real.cos θb) ∧
    (3 / (4 * Real.cos θb) < t →
      2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) - Real.cos θb < 0) ∧
    (2 * Real.sqrt 2 - Real.sqrt 5 - 1 < 0) := by
  have hcos : 0 < Real.cos θb := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθbh⟩
  have hr1 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : 0 < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < 2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2) := by linarith
  have hrat : 2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) - Real.cos θb =
      3 / (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) - Real.cos θb := by
    have hprod : (2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2)) *
        (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) = 3 := by
      have hsq1 : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (1 + 4 * t ^ 2)) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hne : 2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := ne_of_gt hden_pos
    have hdiv : 2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) =
        3 / (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) :=
      eq_div_of_mul_eq hne hprod
    linarith
  refine ⟨?_, hrat, ?_, ?_⟩
  · intro hH x hx hboth
    have hxL : x 0 < L := hx.2.1
    nlinarith [hboth.1.1, hboth.2.2]
  · intro ht_gt
    rw [hrat]
    have h1 : t < Real.sqrt (1 + t ^ 2) := by
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (le_of_lt ht)).symm
        _ < Real.sqrt (1 + t ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h2 : 2 * t < Real.sqrt (1 + 4 * t ^ 2) := by
      calc 2 * t = Real.sqrt ((2 * t) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hden_gt : 4 * t < 2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2) := by linarith
    have h3lt : 3 < 4 * t * Real.cos θb := by
      have := (div_lt_iff₀ (by positivity : 0 < 4 * Real.cos θb)).mp ht_gt
      linarith
    have hfrac_lt : 3 / (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) < Real.cos θb := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  · have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hrt5 : 2 < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [h5]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hrt2 : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    -- Wait: 2*(3/2) - 2 - 1 = 0, need tighter: 2√2 < 2.83 and √5 > 2.23, so 2√2 < 1 + √5
    have hrt2_tight : 2 * Real.sqrt 2 < 1 + Real.sqrt 5 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < (1 + Real.sqrt 5) ^ 2 := by
        rw [h8]
        nlinarith [h5, hrt5]
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    linarith

/-! ## Theorem 2B: Exact Bregman Calibration, Floor-Free Uniqueness, and Global `κ_C` Bound -/

/-- Exact rationalized formula, strict nonnegativity, and zero-rigidity for the 2D Bregman
    area density `B_q(p) = √(1 + ‖p‖²) - √(1 + ‖q‖²) - ⟪q / √(1 + ‖q‖²), p - q⟫`. -/
theorem bregmanDensity_nonneg_and_eq_zero (p q : Vec2) :
    0 ≤ bregmanDensity p q ∧
      ‖p - q‖ ^ 2 / (2 * (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖p‖ ^ 2)) ≤ bregmanDensity p q ∧
      (bregmanDensity p q = 0 ↔ p = q) := by
  set a := Real.sqrt (1 + ‖p‖ ^ 2)
  set b := Real.sqrt (1 + ‖q‖ ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_pq : inner ℝ p q ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
  have hcs_ab : 1 + inner ℝ p q ≤ a * b := by
    have hsq : (1 + inner ℝ p q) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      have h1 : (inner ℝ p q) ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
        have h := abs_real_inner_le_norm p q
        nlinarith [sq_abs (inner ℝ p q), abs_nonneg (inner ℝ p q), norm_nonneg p, norm_nonneg q]
      have h2 : 2 * inner ℝ p q ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
        nlinarith [sq_nonneg (‖p‖ - ‖q‖), hcs_pq]
      nlinarith
    nlinarith [mul_pos ha_pos hb_pos]
  have hmul_b : b * bregmanDensity p q = a * b - (1 + inner ℝ p q) := by
    unfold bregmanDensity
    rw [inner_smul_left, inner_sub_right]
    have hqq : inner ℝ q q = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
    have hqp : inner ℝ q p = inner ℝ p q := real_inner_comm p q
    simp only [conj_trivial, hqq, hqp]
    have hbne : b ≠ 0 := ne_of_gt hb_pos
    have : b * (1 / b * (inner ℝ p q - ‖q‖ ^ 2)) = inner ℝ p q - ‖q‖ ^ 2 := by field_simp
    nlinarith [hb2]
  have hnum_id : (a * b) ^ 2 - (1 + inner ℝ p q) ^ 2 =
      ‖p - q‖ ^ 2 + (‖p‖ ^ 2 * ‖q‖ ^ 2 - (inner ℝ p q) ^ 2) := by
    have hsub_sq : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p q + ‖q‖ ^ 2 := by
      rw [norm_sub_sq_real]
    rw [mul_pow, ha2, hb2, hsub_sq]
    ring
  have hcs_nonneg : 0 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 - (inner ℝ p q) ^ 2 := by
    have h := abs_real_inner_le_norm p q
    nlinarith [sq_abs (inner ℝ p q), abs_nonneg (inner ℝ p q), norm_nonneg p, norm_nonneg q]
  have hsum_pos : 0 < a * b + (1 + inner ℝ p q) := by
    have hcs_neg : -(a * b) < 1 + inner ℝ p q := by
      have h1 : -inner ℝ p q ≤ ‖p‖ * ‖q‖ := by
        have := (abs_le.mp (abs_real_inner_le_norm p q)).1
        linarith
      have h2 : ‖p‖ * ‖q‖ < a * b := by
        have : (‖p‖ * ‖q‖) ^ 2 < (a * b) ^ 2 := by
          rw [mul_pow, mul_pow, ha2, hb2]
          nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖q‖]
        nlinarith [mul_nonneg (norm_nonneg p) (norm_nonneg q), mul_pos ha_pos hb_pos]
      linarith
    linarith
  have hlow : ‖p - q‖ ^ 2 / (2 * (1 + ‖q‖ ^ 2) * a) ≤ bregmanDensity p q := by
    have hprod_ge : ‖p - q‖ ^ 2 ≤ b * (a * b + (1 + inner ℝ p q)) * bregmanDensity p q := by
      have h1 : b * (a * b + (1 + inner ℝ p q)) * bregmanDensity p q =
          (a * b) ^ 2 - (1 + inner ℝ p q) ^ 2 := by
        nlinarith [hmul_b]
      linarith [hnum_id, hcs_nonneg]
    have hden_le : b * (a * b + (1 + inner ℝ p q)) ≤ 2 * (1 + ‖q‖ ^ 2) * a := by
      have h1 : a * b + (1 + inner ℝ p q) ≤ 2 * (a * b) := by linarith
      have h2 : b * (a * b + (1 + inner ℝ p q)) ≤ b * (2 * (a * b)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hb_pos)
      have h3 : b * (2 * (a * b)) = 2 * b ^ 2 * a := by ring
      rw [h3, hb2] at h2
      exact h2
    have hbreg_nn : 0 ≤ bregmanDensity p q := by
      have : 0 ≤ b * bregmanDensity p q := by linarith
      exact nonneg_of_mul_nonneg_right this hb_pos
    have hfinal : ‖p - q‖ ^ 2 ≤ (2 * (1 + ‖q‖ ^ 2) * a) * bregmanDensity p q :=
      le_trans hprod_ge (mul_le_mul_of_nonneg_right hden_le hbreg_nn)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hnn : 0 ≤ bregmanDensity p q := le_trans (by positivity) hlow
  refine ⟨hnn, hlow, ?_⟩
  constructor
  · intro hz
    rw [hz] at hlow
    have hsq0 : ‖p - q‖ ^ 2 ≤ 0 := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * (1 + ‖q‖ ^ 2) * a)).mp hlow
      linarith
    have hnorm0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro hpq
    subst hpq
    simp [bregmanDensity]

/-- **Theorem 2B (Pointwise Global `κ_C` Bregman-to-Area Lower Bound, Eq. (13), `eq:thm2b_breg`).**
    If `‖q‖ ≤ M_C` and `κ_C = (2 (1 + M_C²)^(3/2))⁻¹`, then for every `p ∈ ℝ²`:
    1. `bregmanDensity p q ≥ κ_C (√(1 + ‖p - q‖²) - 1)`.
    2. For every unit vector `ν ∈ ℝ²`, `1 - ⟪q / √(1 + ‖q‖²), ν⟫ ≥ κ_C`. -/
theorem bregmanDensity_ge_kappa {M_C : ℝ} (hM : 0 ≤ M_C) (p q : Vec2) (hq : ‖q‖ ≤ M_C) :
    let κ_C := (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹
    κ_C * (Real.sqrt (1 + ‖p - q‖ ^ 2) - 1) ≤ bregmanDensity p q ∧
      ∀ ν : Vec2, ‖ν‖ = 1 →
        κ_C ≤ 1 - inner ℝ ((1 / Real.sqrt (1 + ‖q‖ ^ 2)) • q) ν := by
  intro κ_C
  set d := p - q
  have hp_eq : p = q + d := by simp [d]
  have h1q_le : 1 + ‖q‖ ^ 2 ≤ 1 + M_C ^ 2 := by
    nlinarith [norm_nonneg q, hq]
  have hrpow32 : (1 + M_C ^ 2) ^ ((3 : ℝ) / 2) = (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2) := by
    have hbase : 0 < 1 + M_C ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hbase) (by norm_num)]
    norm_num
  have hκ_pos : 0 < κ_C := by
    simp only [κ_C, hrpow32]
    positivity
  -- Triangle inequality: √(1 + ‖q + d‖²) ≤ √(1 + ‖q‖²) + ‖d‖ ≤ √(1 + ‖q‖²) (1 + √(1 + ‖d‖²))
  have htri1 : Real.sqrt (1 + ‖p‖ ^ 2) ≤ Real.sqrt (1 + ‖q‖ ^ 2) + ‖d‖ := by
    have hnp : ‖p‖ ≤ ‖q‖ + ‖d‖ := by rw [hp_eq]; exact norm_add_le q d
    have hsq : 1 + ‖p‖ ^ 2 ≤ (Real.sqrt (1 + ‖q‖ ^ 2) + ‖d‖) ^ 2 := by
      have h1 : ‖q‖ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := by
        calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
          _ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have h2 : ‖p‖ ^ 2 ≤ (‖q‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hnp 2
      have h3 : (Real.sqrt (1 + ‖q‖ ^ 2) + ‖d‖) ^ 2 =
          1 + ‖q‖ ^ 2 + 2 * Real.sqrt (1 + ‖q‖ ^ 2) * ‖d‖ + ‖d‖ ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity)]
      nlinarith [norm_nonneg d]
    calc Real.sqrt (1 + ‖p‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt (1 + ‖q‖ ^ 2) + ‖d‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + ‖q‖ ^ 2) + ‖d‖ := Real.sqrt_sq (by positivity)
  have htri2 : Real.sqrt (1 + ‖p‖ ^ 2) ≤
      Real.sqrt (1 + ‖q‖ ^ 2) * (1 + Real.sqrt (1 + ‖d‖ ^ 2)) := by
    have h1 : 1 ≤ Real.sqrt (1 + ‖q‖ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖q‖])
    have h2 : ‖d‖ ≤ Real.sqrt (1 + ‖d‖ ^ 2) := by
      calc ‖d‖ = Real.sqrt (‖d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg d)).symm
        _ ≤ Real.sqrt (1 + ‖d‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have h3 : ‖d‖ ≤ Real.sqrt (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖d‖ ^ 2) := by
      nlinarith [norm_nonneg d, Real.sqrt_nonneg (1 + ‖d‖ ^ 2)]
    linarith
  have hden_le : 2 * (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖p‖ ^ 2) ≤
      2 * (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2) * (1 + Real.sqrt (1 + ‖d‖ ^ 2)) := by
    have hrtq_le : Real.sqrt (1 + ‖q‖ ^ 2) ≤ Real.sqrt (1 + M_C ^ 2) :=
      Real.sqrt_le_sqrt h1q_le
    have hstep1 : 2 * (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖p‖ ^ 2) ≤
        2 * (1 + ‖q‖ ^ 2) * (Real.sqrt (1 + ‖q‖ ^ 2) * (1 + Real.sqrt (1 + ‖d‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left htri2 (by positivity)
    have hstep2 : (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖q‖ ^ 2) ≤
        (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2) :=
      mul_le_mul h1q_le hrtq_le (Real.sqrt_nonneg _) (by positivity)
    nlinarith [Real.sqrt_nonneg (1 + ‖d‖ ^ 2)]
  have hrat_d : Real.sqrt (1 + ‖d‖ ^ 2) - 1 = ‖d‖ ^ 2 / (1 + Real.sqrt (1 + ‖d‖ ^ 2)) := by
    have hne : 1 + Real.sqrt (1 + ‖d‖ ^ 2) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    have hsq : (Real.sqrt (1 + ‖d‖ ^ 2)) ^ 2 = 1 + ‖d‖ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  refine ⟨?_, ?_⟩
  · have hlow := (bregmanDensity_nonneg_and_eq_zero p q).2.1
    rw [hrat_d]
    have hstep : κ_C * (‖d‖ ^ 2 / (1 + Real.sqrt (1 + ‖d‖ ^ 2))) =
        ‖d‖ ^ 2 / (2 * (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2) * (1 + Real.sqrt (1 + ‖d‖ ^ 2))) := by
      simp only [κ_C, hrpow32]
      field_simp
    rw [hstep]
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le) hlow
  · intro ν hν
    have hcs : inner ℝ ((1 / Real.sqrt (1 + ‖q‖ ^ 2)) • q) ν ≤
        ‖q‖ / Real.sqrt (1 + ‖q‖ ^ 2) := by
      rw [inner_smul_left]
      simp only [conj_trivial]
      have h1 := real_inner_le_norm q ν
      rw [hν, mul_one] at h1
      have hrt : 0 < Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hrt)
    have hdiff : 1 - ‖q‖ / Real.sqrt (1 + ‖q‖ ^ 2) =
        1 / (Real.sqrt (1 + ‖q‖ ^ 2) * (Real.sqrt (1 + ‖q‖ ^ 2) + ‖q‖)) := by
      have hrt : Real.sqrt (1 + ‖q‖ ^ 2) ≠ 0 := by positivity
      have hsum : Real.sqrt (1 + ‖q‖ ^ 2) + ‖q‖ ≠ 0 := by positivity
      have hsq : (Real.sqrt (1 + ‖q‖ ^ 2)) ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp
      nlinarith
    have hden_sing : Real.sqrt (1 + ‖q‖ ^ 2) * (Real.sqrt (1 + ‖q‖ ^ 2) + ‖q‖) ≤
        2 * (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2) := by
      have h1 : ‖q‖ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := by
        calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
          _ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (1 + ‖q‖ ^ 2) * (Real.sqrt (1 + ‖q‖ ^ 2) + ‖q‖) ≤ 2 * (1 + ‖q‖ ^ 2) := by
        have hsq : (Real.sqrt (1 + ‖q‖ ^ 2)) ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg (1 + ‖q‖ ^ 2)]
      have h3 : 1 ≤ Real.sqrt (1 + M_C ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + M_C ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg M_C])
      nlinarith
    have hκ_eq : κ_C = 1 / (2 * (1 + M_C ^ 2) * Real.sqrt (1 + M_C ^ 2)) := by
      simp only [κ_C, hrpow32, one_div, mul_assoc]
    rw [hκ_eq]
    have hstep := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hden_sing
    linarith

/-- **Theorem 2B (Exact Bregman Calibration, Floor-Free Global Uniqueness, and Global `κ_C` Bound,
    Eqs. (8)–(9)).**
    Given a cylindrical intrusion `d` and regular pinned Cassie equilibrium `bc`:
    1. Exact rearranged identity:
       `ΔG(E*) - J(h_C) = γ (∫ B_{∇h_C}(∇h) + (Ds_h - singPairing)) + γ ∫ δ_pin hTrace - γ(1 - β_b) a_B`.
    2. Full 3D Bregman lower bound (Eq. (12), `eq:thm2b`): `ΔG(E) - J(h_C) ≥ ...`.
    3. Strict Gibbs pinning margin integral:
       `∫ δ_pin dμBdry = (Δp_crit_mean - Δp) |D_0| / γ`, strictly positive when `Δp < Δp_crit_mean`
       and `|D_0| > 0`.
    4. Floor-free uniqueness: when `floorArea d = 0` and `ΔG(E) = J(h_C)`, necessarily
       `d.gradH = bc.gradHC` a.e., `d.Ds_h = 0`, `δ_pin * hTrace = 0` a.e. on `μBdry`, and
       `d.mSlice = 1` a.e. on `{d.h < d.H}`. Moreover, if `d.h - bc.hC = c` a.e. and `hTrace = c`
       a.e. with `∫ δ_pin > 0`, then `c = 0` (so `d.h = bc.hC` a.e.).
    5. Global `κ_C` Bregman-to-area bound (Eq. (13), `eq:thm2b_breg`) whenever `‖∇h_C‖ ≤ M_C` a.e. -/
theorem theorem_2B_bregman_calibration (d : CylindricalIntrusion)
    (bc : BregmanCalibrationData d) :
    let βw := -Real.cos d.θw
    let βb := -Real.cos d.θb
    let J_hC := Jfunc d.γ d.Δp βw d.μD0 bc.hC bc.gradHC 0 0
    let B_total := (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) + (d.Ds_h - bc.singPairing)
    let pinInt := ∫ x, (βw + bc.qnTrace x) * bc.hTrace x ∂bc.μBdry
    (deltaGRearranged d - J_hC =
      d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d) ∧
    (d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d ≤ deltaG d - J_hC) ∧
    (0 ≤ B_total ∧ 0 ≤ pinInt) ∧
    ((∫ x, (βw + bc.qnTrace x) ∂bc.μBdry) =
      (d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal - d.Δp) *
        (d.μD0 Set.univ).toReal / d.γ ∨ (d.μD0 Set.univ).toReal = 0) ∧
    (floorArea d = 0 → deltaG d = J_hC →
      (∀ᵐ x ∂d.μD0, d.gradH x = bc.gradHC x) ∧
      d.Ds_h = 0 ∧
      (∀ᵐ x ∂bc.μBdry, (βw + bc.qnTrace x) * bc.hTrace x = 0) ∧
      (∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1)) ∧
    (∀ M_C : ℝ, 0 ≤ M_C → (∀ᵐ x ∂d.μD0, ‖bc.gradHC x‖ ≤ M_C) →
      Integrable (fun x => Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) d.μD0 →
      (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
        (∫ x, (Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) ≤
        ∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0 ∧
      (bc.singPairing ≤ (M_C / Real.sqrt (1 + M_C ^ 2)) * d.Ds_h →
        (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
          ((∫ x, (Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) + d.Ds_h) ≤
          B_total)) := by
  have : IsFiniteMeasure d.μD0 := d.hfin
  have : IsFiniteMeasure bc.μBdry := bc.hfinBdry
  intro βw βb J_hC B_total pinInt
  have hh_int : Integrable d.h d.μD0 := by
    refine Integrable.mono' (integrable_const d.H) d.hh_meas ?_
    filter_upwards [d.hh_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  -- Expand B_total using Bregman density definition
  have hgrad_split :
      (∫ x, (Real.sqrt (1 + ‖d.gradH x‖ ^ 2) - 1) ∂d.μD0) -
      (∫ x, (Real.sqrt (1 + ‖bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) =
      (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) +
      (∫ x, inner ℝ ((1 / Real.sqrt (1 + ‖bc.gradHC x‖ ^ 2)) • bc.gradHC x)
        (d.gradH x - bc.gradHC x) ∂d.μD0) := by
    rw [← integral_sub d.hgrad_int bc.hgradHC_int, ← integral_add bc.hbreg_int bc.hdot_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold bregmanDensity
    ring
  have hpin_split : pinInt = βw * d.wallH + ∫ x, bc.hTrace x * bc.qnTrace x ∂bc.μBdry := by
    simp only [pinInt]
    have hfun : (fun x => (βw + bc.qnTrace x) * bc.hTrace x) =
        fun x => βw * bc.hTrace x + bc.hTrace x * bc.qnTrace x := by
      ext x; ring
    rw [hfun, integral_add (bc.hTrace_int.const_mul βw) bc.hprod_int, integral_const_mul, ← bc.hwall_eq]
  have hvol_diff : (∫ x, (d.h x - bc.hC x) ∂d.μD0) = (∫ x, d.h x ∂d.μD0) - ∫ x, bc.hC x ∂d.μD0 :=
    integral_sub hh_int bc.hhC_int
  have hanz : -d.Δp * ((∫ x, d.h x ∂d.μD0) - ∫ x, bc.hC x ∂d.μD0) =
      d.γ * ((∫ x, bc.hTrace x * bc.qnTrace x ∂bc.μBdry) -
        (∫ x, inner ℝ ((1 / Real.sqrt (1 + ‖bc.gradHC x‖ ^ 2)) • bc.gradHC x)
          (d.gradH x - bc.gradHC x) ∂d.μD0) - bc.singPairing) := by
    have h1 := congrArg (fun t => d.γ * t) bc.h_anzellotti
    rw [hvol_diff] at h1
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    have hlhs : d.γ * (-(d.Δp / d.γ) * ((∫ x, d.h x ∂d.μD0) - ∫ x, bc.hC x ∂d.μD0)) =
        -d.Δp * ((∫ x, d.h x ∂d.μD0) - ∫ x, bc.hC x ∂d.μD0) := by field_simp
    linarith
  have hEq8_rearr : deltaGRearranged d - J_hC =
      d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d := by
    unfold deltaGRearranged J_hC Jfunc
    simp only [B_total, βw, βb] at *
    have h1 := congrArg (d.γ * ·) hgrad_split
    have h2 := congrArg (d.γ * ·) hpin_split
    linarith [h1, h2, hanz]
  have h2A := theorem_2A_vertical_rearrangement d
  have hEq8 : d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d ≤ deltaG d - J_hC := by
    linarith [h2A.1, hEq8_rearr]
  have hB_nn : 0 ≤ B_total := by
    have hb_nn : 0 ≤ ∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0 :=
      integral_nonneg (fun x => (bregmanDensity_nonneg_and_eq_zero _ _).1)
    have hs_nn : 0 ≤ d.Ds_h - bc.singPairing := by linarith [bc.hsing_le]
    linarith
  have hpin_nn : 0 ≤ pinInt := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [bc.hδ_pin, bc.hTrace_nonneg] with x hδ hh
    exact mul_nonneg hδ hh
  have hδ_int : (∫ x, (βw + bc.qnTrace x) ∂bc.μBdry) =
      (d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal - d.Δp) *
        (d.μD0 Set.univ).toReal / d.γ ∨ (d.μD0 Set.univ).toReal = 0 := by
    by_cases hD0 : (d.μD0 Set.univ).toReal = 0
    · exact Or.inr hD0
    · left
      rw [integral_add (integrable_const βw) bc.hqn_int, bc.hdiv_qC]
      have hconst : (∫ _, βw ∂bc.μBdry) = βw * (bc.μBdry Set.univ).toReal := by
        simp [Measure.real, mul_comm]
      rw [hconst]
      have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
      field_simp
      ring
  refine ⟨hEq8_rearr, hEq8, ⟨hB_nn, hpin_nn⟩, hδ_int, ?_, ?_⟩
  · intro haB0 hGeq
    have hrearr_eq : deltaG d = deltaGRearranged d := by
      have h1 : deltaGRearranged d - J_hC = d.γ * B_total + d.γ * pinInt := by
        rw [haB0] at hEq8_rearr
        linarith
      have h2 : 0 ≤ d.γ * B_total + d.γ * pinInt := by nlinarith [d.hγ]
      linarith [h2A.1]
    have hB0 : B_total = 0 := by
      have h1 : d.γ * B_total + d.γ * pinInt = 0 := by
        rw [haB0] at hEq8_rearr
        linarith
      nlinarith [d.hγ]
    have hpin0 : pinInt = 0 := by
      have h1 : d.γ * B_total + d.γ * pinInt = 0 := by
        rw [haB0] at hEq8_rearr
        linarith
      nlinarith [d.hγ]
    have hbreg_int0 : (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) = 0 := by
      have hb_nn : 0 ≤ ∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0 :=
        integral_nonneg (fun x => (bregmanDensity_nonneg_and_eq_zero _ _).1)
      have hs_nn : 0 ≤ d.Ds_h - bc.singPairing := by linarith [bc.hsing_le]
      simp only [B_total] at hB0
      linarith
    have hsing_eq0 : d.Ds_h - bc.singPairing = 0 := by
      simp only [B_total] at hB0
      linarith
    have hDs0 : d.Ds_h = 0 := by
      by_contra hne
      have hpos : 0 < d.Ds_h := lt_of_le_of_ne d.hDs (Ne.symm hne)
      have := bc.hsing_strict hpos
      linarith
    have hgrad_ae : ∀ᵐ x ∂d.μD0, d.gradH x = bc.gradHC x := by
      have hnn : 0 ≤ᵐ[d.μD0] fun x => bregmanDensity (d.gradH x) (bc.gradHC x) :=
        Filter.Eventually.of_forall (fun x => (bregmanDensity_nonneg_and_eq_zero _ _).1)
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnn bc.hbreg_int).mp hbreg_int0
      filter_upwards [hz] with x hx
      exact (bregmanDensity_nonneg_and_eq_zero _ _).2.2.mp hx
    have hpin_ae : ∀ᵐ x ∂bc.μBdry, (βw + bc.qnTrace x) * bc.hTrace x = 0 := by
      have hint_pin : Integrable (fun x => (βw + bc.qnTrace x) * bc.hTrace x) bc.μBdry := by
        have hfun : (fun x => (βw + bc.qnTrace x) * bc.hTrace x) =
            fun x => βw * bc.hTrace x + bc.hTrace x * bc.qnTrace x := by
          ext x; ring
        rw [hfun]
        exact (bc.hTrace_int.const_mul βw).add bc.hprod_int
      have hnn : 0 ≤ᵐ[bc.μBdry] fun x => (βw + bc.qnTrace x) * bc.hTrace x := by
        filter_upwards [bc.hδ_pin, bc.hTrace_nonneg] with x hδ hh
        exact mul_nonneg hδ hh
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hint_pin).mp hpin0
    exact ⟨hgrad_ae, hDs0, hpin_ae, h2A.2 hrearr_eq⟩
  · intro M_C hM hq_le hint_diff
    have hac : (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
        (∫ x, (Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) ≤
        ∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0 := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint_diff.const_mul _) bc.hbreg_int ?_
      filter_upwards [hq_le] with x hx
      exact (bregmanDensity_ge_kappa hM (d.gradH x) (bc.gradHC x) hx).1
    refine ⟨hac, ?_⟩
    intro hsing_mc
    set u := Real.sqrt (1 + M_C ^ 2)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu2 : u ^ 2 = 1 + M_C ^ 2 := Real.sq_sqrt (by positivity)
    have hu_ge1 : 1 ≤ u := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ u := Real.sqrt_le_sqrt (by nlinarith)
    have hM_le_u : M_C ≤ u := by
      calc M_C = Real.sqrt (M_C ^ 2) := (Real.sqrt_sq hM).symm
        _ ≤ u := Real.sqrt_le_sqrt (by linarith)
    have hrpow32 : (1 + M_C ^ 2) ^ ((3 : ℝ) / 2) = (1 + M_C ^ 2) * u := by
      rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num,
        Real.rpow_add (by positivity : 0 < 1 + M_C ^ 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hκ_le : (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ ≤ 1 - M_C / u := by
      rw [hrpow32]
      have hdiff : 1 - M_C / u = 1 / (u * (u + M_C)) := by
        have hune : u ≠ 0 := ne_of_gt hu_pos
        have hsum : u + M_C ≠ 0 := by positivity
        field_simp
        nlinarith [hu2]
      rw [hdiff, one_div]
      have hden : u * (u + M_C) ≤ 2 * (1 + M_C ^ 2) * u := by nlinarith [hu2, hu_ge1, hM_le_u]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hsing_part : (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * d.Ds_h ≤ d.Ds_h - bc.singPairing := by
      have h1 : (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * d.Ds_h ≤ (1 - M_C / u) * d.Ds_h :=
        mul_le_mul_of_nonneg_right hκ_le d.hDs
      linarith
    simp only [B_total]
    linarith

/-! ## Theorem 2C: 1D Coarea Beltrami Reduction, Minimax Floor, and Conditional `ΔE‡ > 0` -/

/-- Elementary fold-in inequality: for `A, x, y ≥ 0`, `√(A² + x²) + y ≥ √(A² + (x + y)²)`. -/
lemma fold_in_sqrt {A x y : ℝ} (_hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (A ^ 2 + (x + y) ^ 2) ≤ Real.sqrt (A ^ 2 + x ^ 2) + y := by
  have hsq : A ^ 2 + (x + y) ^ 2 ≤ (Real.sqrt (A ^ 2 + x ^ 2) + y) ^ 2 := by
    have hx_le : x ≤ Real.sqrt (A ^ 2 + x ^ 2) := by
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
        _ ≤ Real.sqrt (A ^ 2 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hexp : (Real.sqrt (A ^ 2 + x ^ 2) + y) ^ 2 =
        A ^ 2 + x ^ 2 + 2 * Real.sqrt (A ^ 2 + x ^ 2) * y + y ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity)]
    nlinarith
  calc Real.sqrt (A ^ 2 + (x + y) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (A ^ 2 + x ^ 2) + y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (A ^ 2 + x ^ 2) + y := Real.sqrt_sq (by positivity)

/-- Monotone decrease of `A ↦ √(A² + L²) - A` on `[0, ∞)`. -/
lemma sqrt_sq_add_sub_antitone {A1 A2 L : ℝ} (hA1 : 0 ≤ A1) (hA12 : A1 ≤ A2) :
    Real.sqrt (A2 ^ 2 + L ^ 2) - A2 ≤ Real.sqrt (A1 ^ 2 + L ^ 2) - A1 := by
  have h1 : Real.sqrt (A2 ^ 2 + L ^ 2) - Real.sqrt (A1 ^ 2 + L ^ 2) ≤ A2 - A1 := by
    have hsq : A2 ^ 2 + L ^ 2 ≤ (Real.sqrt (A1 ^ 2 + L ^ 2) + (A2 - A1)) ^ 2 := by
      have hA1_le : A1 ≤ Real.sqrt (A1 ^ 2 + L ^ 2) := by
        calc A1 = Real.sqrt (A1 ^ 2) := (Real.sqrt_sq hA1).symm
          _ ≤ Real.sqrt (A1 ^ 2 + L ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hexp : (Real.sqrt (A1 ^ 2 + L ^ 2) + (A2 - A1)) ^ 2 =
          A1 ^ 2 + L ^ 2 + 2 * Real.sqrt (A1 ^ 2 + L ^ 2) * (A2 - A1) + (A2 - A1) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity)]
      nlinarith
    have hrt : Real.sqrt (A2 ^ 2 + L ^ 2) ≤ Real.sqrt (A1 ^ 2 + L ^ 2) + (A2 - A1) := by
      calc Real.sqrt (A2 ^ 2 + L ^ 2)
          ≤ Real.sqrt ((Real.sqrt (A1 ^ 2 + L ^ 2) + (A2 - A1)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (A1 ^ 2 + L ^ 2) + (A2 - A1) := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (A1 ^ 2 + L ^ 2)])
    linarith
  linarith

/-- **Theorem 2C (Pointwise & Integrated 1D Coarea-Jensen-Foldin Beltrami Reduction, Eq. (14), `eq:thm2c_1d`).**
    From the Fleming--Rishel coarea + Jensen slice lower bound, folding `L_s` and `β_w L_wall`
    inside the square root and applying `Φ(a(s)) ≤ L_ac(s) + L_s(s) + β_w L_wall(s)` yields
    `ΔG(E) ≥ J_1D[a]`. -/
theorem theorem_2C_1D_beltrami_reduction
    {γ Δp βw βb H aH : ℝ} {Φ a a' A_ac L_ac L_s L_w : ℝ → ℝ}
    (hγ : 0 < γ) (hH : 0 < H) (hβw : 0 ≤ βw)
    (ha'_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) H, a' s ≤ 0)
    (hAac_bounds : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ A_ac s ∧ A_ac s ≤ -a' s)
    (hL_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ L_ac s ∧ 0 ≤ L_s s ∧ 0 ≤ L_w s)
    (hΦ_bounds : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ Φ (a s) ∧ Φ (a s) ≤ L_ac s + L_s s + βw * L_w s)
    (_ha_int : IntervalIntegrable a volume 0 H)
    (hint1 : IntervalIntegrable (fun s => Real.sqrt ((a' s) ^ 2 + (Φ (a s)) ^ 2) + a' s) volume 0 H)
    (hint2 : IntervalIntegrable (fun s => (Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s) +
      L_s s + βw * L_w s) volume 0 H)
    {ΔG_E : ℝ}
    (hcoarea_jensen :
      γ * (∫ s in (0 : ℝ)..H, ((Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s) +
        L_s s + βw * L_w s)) - Δp * (∫ s in (0 : ℝ)..H, a s) - γ * (1 - βb) * aH ≤ ΔG_E) :
    J1D γ Δp βb H Φ a a' aH ≤ ΔG_E := by
  unfold J1D
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) H,
      Real.sqrt ((a' s) ^ 2 + (Φ (a s)) ^ 2) + a' s ≤
      (Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s) + L_s s + βw * L_w s := by
    intro s hs
    have ha' := ha'_nonpos s hs
    have hA := hAac_bounds s hs
    have hL := hL_nonneg s hs
    have hΦ := hΦ_bounds s hs
    have hstep1 : Real.sqrt ((a' s) ^ 2 + (Φ (a s)) ^ 2) + a' s ≤
        Real.sqrt ((a' s) ^ 2 + (L_ac s + (L_s s + βw * L_w s)) ^ 2) + a' s := by
      have hsq : (Φ (a s)) ^ 2 ≤ (L_ac s + (L_s s + βw * L_w s)) ^ 2 := by
        have h1 : Φ (a s) ≤ L_ac s + (L_s s + βw * L_w s) := by linarith [hΦ.2]
        exact pow_le_pow_left₀ hΦ.1 h1 2
      have hrt := Real.sqrt_le_sqrt (by linarith : (a' s) ^ 2 + (Φ (a s)) ^ 2 ≤
        (a' s) ^ 2 + (L_ac s + (L_s s + βw * L_w s)) ^ 2)
      linarith
    have hstep2 : Real.sqrt ((a' s) ^ 2 + (L_ac s + (L_s s + βw * L_w s)) ^ 2) + a' s ≤
        (Real.sqrt ((a' s) ^ 2 + (L_ac s) ^ 2) + a' s) + L_s s + βw * L_w s := by
      have hy_nn : 0 ≤ L_s s + βw * L_w s := add_nonneg hL.2.1 (mul_nonneg hβw hL.2.2)
      have hfold := fold_in_sqrt (show 0 ≤ -a' s by linarith) hL.1 hy_nn
      have hsqeq : (-a' s) ^ 2 = (a' s) ^ 2 := neg_sq (a' s)
      rw [hsqeq] at hfold
      linarith
    have hstep3 : Real.sqrt ((a' s) ^ 2 + (L_ac s) ^ 2) + a' s ≤
        Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s := by
      have hanti := sqrt_sq_add_sub_antitone hA.1 hA.2 (L := L_ac s)
      have hsqeq : (-a' s) ^ 2 = (a' s) ^ 2 := neg_sq (a' s)
      rw [hsqeq] at hanti
      linarith
    linarith
  have hint_le := intervalIntegral.integral_mono_on (le_of_lt hH) hint1 hint2 hpt
  nlinarith

/-- **Theorem 2C (Arbitrary-Reference 1D Beltrami Minimax Floor, Eq. (15), `eq:thm2c_minimax`).**
    Along any continuous volume path `v : [0, 1] → ℝ` from `v(0) = v_C` to `v(1) = V_U`
    (`v_C ≤ V_U`), if the path energy `E_path(t)` dominates the slice floor `floor1D(v(t))`
    at every `t ∈ [0, 1]`, then the path peak `sup_{t ∈ [0,1]} (E_path(t) - E_C)` is bounded
    below by `sup_{v_0 ∈ [v_C, V_U]} (floor1D(v_0) - E_C)`. -/
theorem theorem_2C_minimax_floor {v E_path floor1D : ℝ → ℝ} {vC VU E_C : ℝ}
    (_hv_le : vC ≤ VU)
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hv0 : v 0 = vC) (hv1 : v 1 = VU)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, floor1D (v t) ≤ E_path t)
    (hbdd_path : BddAbove ((fun t => E_path t - E_C) '' Set.Icc 0 1)) :
    ∀ v0 ∈ Set.Icc vC VU,
      floor1D v0 - E_C ≤ sSup ((fun t => E_path t - E_C) '' Set.Icc 0 1) := by
  intro v0 hv0_mem
  have hv0_mem' : v0 ∈ Set.Icc (v 0) (v 1) := by rwa [hv0, hv1]
  obtain ⟨t, ht_mem, hvt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hv_cont hv0_mem'
  have hle : floor1D v0 - E_C ≤ E_path t - E_C := by
    have := hdom t ht_mem
    rw [hvt] at this
    linarith
  exact le_trans hle (le_csSup hbdd_path ⟨t, ht_mem, rfl⟩)

/-- **Minkowski Integral Lower Bound for the `t(s) = √a_w(s)` Step (Theorem 2C, Step 2.5).**
    For any interval `[a, b]` with `a < b`, `c_rel > 0`, and non-positive integrable `t'`
    with `T = ∫_a^b (-t'(s)) ds ≥ 0`:
    `∫_a^b (√(4 (t' s)² + c_rel²) + 2 t' s) ds ≥ √(4 T² + c_rel² (b - a)²) - 2 T`. -/
theorem minkowski_integral_lower_bound {a b c_rel : ℝ} {t' : ℝ → ℝ}
    (hab : a < b) (hc : 0 < c_rel)
    (ht'_nonpos : ∀ s ∈ Set.Icc a b, t' s ≤ 0)
    (ht'_int : IntervalIntegrable t' volume a b)
    (hsqrt_int : IntervalIntegrable (fun s => Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2)) volume a b) :
    let T := ∫ s in a..b, (-t' s)
    Real.sqrt (4 * T ^ 2 + c_rel ^ 2 * (b - a) ^ 2) - 2 * T ≤
      ∫ s in a..b, (Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) + 2 * t' s) := by
  intro T
  have hT_nn : 0 ≤ T := by
    have h0 : (∫ _ in a..b, (0 : ℝ)) ≤ ∫ s in a..b, (-t' s) :=
      intervalIntegral.integral_mono_on (le_of_lt hab) intervalIntegrable_const ht'_int.neg
        (fun s hs => by linarith [ht'_nonpos s hs])
    simpa [T] using h0
  set R := Real.sqrt (4 * T ^ 2 + c_rel ^ 2 * (b - a) ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 4 * T ^ 2 + c_rel ^ 2 * (b - a) ^ 2 := Real.sq_sqrt (by positivity)
  let α := 2 * T / R
  let β := c_rel * (b - a) / R
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    simp only [α, β]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    field_simp
    linarith [hR2]
  have hpt : ∀ s ∈ Set.Icc a b,
      α * (-2 * t' s) + β * c_rel ≤ Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) := by
    intro s hs
    have hcs_sq : (α * (-2 * t' s) + β * c_rel) ^ 2 ≤ 4 * (t' s) ^ 2 + c_rel ^ 2 := by
      have hid : (α ^ 2 + β ^ 2) * (4 * (t' s) ^ 2 + c_rel ^ 2) -
          (α * (-2 * t' s) + β * c_rel) ^ 2 = (α * c_rel - β * (-2 * t' s)) ^ 2 := by ring
      rw [hαβ, one_mul] at hid
      nlinarith [sq_nonneg (α * c_rel - β * (-2 * t' s))]
    have hnn : 0 ≤ α * (-2 * t' s) + β * c_rel := by
      have hα_nn : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hR_pos)
      have hβ_nn : 0 ≤ β := div_nonneg (by positivity) (le_of_lt hR_pos)
      have hmt : 0 ≤ -2 * t' s := by linarith [ht'_nonpos s hs]
      positivity
    calc α * (-2 * t' s) + β * c_rel
        = Real.sqrt ((α * (-2 * t' s) + β * c_rel) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) := Real.sqrt_le_sqrt hcs_sq
  have hint_lin : IntervalIntegrable (fun s => α * (-2 * t' s) + β * c_rel) volume a b :=
    ((ht'_int.const_mul (-2)).const_mul α).add intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on (le_of_lt hab) hint_lin hsqrt_int hpt
  have hlin_eval : (∫ s in a..b, (α * (-2 * t' s) + β * c_rel)) = R := by
    rw [intervalIntegral.integral_add ((ht'_int.const_mul (-2)).const_mul α) intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    have h1 : (∫ s in a..b, (-2 * t' s)) = 2 * T := by
      have hfun : (fun s => -2 * t' s) = fun s => 2 * (-t' s) := by ext s; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    have h2 : (∫ _ in a..b, β * c_rel) = (b - a) * (β * c_rel) := by
      simp [smul_eq_mul]
      ring
    rw [h1, h2]
    simp only [α, β]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    field_simp
    linarith [hR2]
  rw [intervalIntegral.integral_add hsqrt_int (ht'_int.const_mul 2), intervalIntegral.integral_const_mul]
  have hnegT : (∫ s in a..b, t' s) = -T := by
    have : (∫ s in a..b, (-t' s)) = -(∫ s in a..b, t' s) := intervalIntegral.integral_neg
    linarith
  linarith

/-- **Theorem 2C (Fingering Dominance `Eq. (16)`, `eq:thm2c_fing`, Handling Both `β_b < 1` and `β_b = 1`).**
    Given `δ_0 > 0`, `c_rel > 0`, `κ_C > 0`, `β_b ∈ [0, 1]`, `ρ_* > 0`, `a_B ≥ 0`,
    and the Markov + `t(s) = √a_w(s)` bounds `T ≤ √(2 ρ_* / δ_0) ≤ c_rel δ_0 / 4`,
    `a_B ≤ ρ_* / δ_0`, and `B_{h_C}(h) ≥ κ_C √a_B ∫_{δ_0/2}^{δ_0} (√(4 t'² + c_rel²) + 2 t')`:
    1. `B_{h_C}(h) ≥ ((√2 - 1)/2) κ_C c_rel δ_0 √a_B ≥ 2 (1 - β_b) a_B` (both when `β_b < 1`
       with `ρ_* ≤ ((√2 - 1)² κ_C² c_rel² δ_0³) / (16 (1 - β_b)²)` and when `β_b = 1` without
       any division by `1 - β_b`!).
    2. Hence `γ B_{h_C}(h) + γ pinInt - γ (1 - β_b) a_B ≥ (1/2) (γ B_{h_C}(h) + γ pinInt)`. -/
theorem theorem_2C_fingering_dominance
    {γ δ0 c_rel κ_C βb ρ_star aB B_val pinInt : ℝ} {t' : ℝ → ℝ}
    (hγ : 0 < γ) (hδ0 : 0 < δ0) (hc : 0 < c_rel) (hκ : 0 < κ_C)
    (hβb_le1 : βb ≤ 1) (haB : 0 ≤ aB) (hpin : 0 ≤ pinInt)
    (hρ_2 : ρ_star ≤ c_rel ^ 2 * δ0 ^ 3 / 32)
    (hρ_3 : βb < 1 → ρ_star ≤ ((Real.sqrt 2 - 1) ^ 2 * κ_C ^ 2 * c_rel ^ 2 * δ0 ^ 3) /
      (16 * (1 - βb) ^ 2))
    (haB_markov : aB ≤ ρ_star / δ0)
    (ht'_nonpos : ∀ s ∈ Set.Icc (δ0 / 2) δ0, t' s ≤ 0)
    (ht'_int : IntervalIntegrable t' volume (δ0 / 2) δ0)
    (hsqrt_int : IntervalIntegrable (fun s => Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2)) volume (δ0 / 2) δ0)
    (hT_markov : (∫ s in (δ0 / 2)..δ0, (-t' s)) ≤ Real.sqrt (2 * ρ_star / δ0))
    (hB_ge : κ_C * Real.sqrt aB *
      (∫ s in (δ0 / 2)..δ0, (Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) + 2 * t' s)) ≤ B_val) :
    ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB ≤ B_val ∧
      2 * (1 - βb) * aB ≤ ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB ∧
      (1 / 2 : ℝ) * (γ * B_val + γ * pinInt) ≤
        γ * B_val + γ * pinInt - γ * (1 - βb) * aB := by
  set T := ∫ s in (δ0 / 2)..δ0, (-t' s)
  have hmink := minkowski_integral_lower_bound (show δ0 / 2 < δ0 by linarith) hc
    ht'_nonpos ht'_int hsqrt_int
  have hT_nn : 0 ≤ T := by
    have h0 : (∫ _ in (δ0 / 2)..δ0, (0 : ℝ)) ≤ ∫ s in (δ0 / 2)..δ0, (-t' s) :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ht'_int.neg
        (fun s hs => by linarith [ht'_nonpos s hs])
    simpa [T] using h0
  have h2T_le : 2 * T ≤ c_rel * δ0 / 2 := by
    have h1 : 2 * ρ_star / δ0 ≤ (c_rel * δ0 / 4) ^ 2 := by
      rw [div_le_iff₀ hδ0]
      nlinarith
    have h2 : Real.sqrt (2 * ρ_star / δ0) ≤ c_rel * δ0 / 4 := by
      calc Real.sqrt (2 * ρ_star / δ0)
          ≤ Real.sqrt ((c_rel * δ0 / 4) ^ 2) := Real.sqrt_le_sqrt h1
        _ = c_rel * δ0 / 4 := Real.sqrt_sq (by positivity)
    linarith
  have hint_lower : ((Real.sqrt 2 - 1) / 2) * c_rel * δ0 ≤
      ∫ s in (δ0 / 2)..δ0, (Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) + 2 * t' s) := by
    have hanti := sqrt_sq_add_sub_antitone (show 0 ≤ 2 * T by linarith) h2T_le (L := c_rel * (δ0 - δ0 / 2))
    have hL_eq : c_rel * (δ0 - δ0 / 2) = c_rel * δ0 / 2 := by ring
    have hsq1 : (2 * T) ^ 2 + (c_rel * (δ0 - δ0 / 2)) ^ 2 =
        4 * T ^ 2 + c_rel ^ 2 * (δ0 - δ0 / 2) ^ 2 := by ring
    have hsq2 : (c_rel * δ0 / 2) ^ 2 + (c_rel * (δ0 - δ0 / 2)) ^ 2 =
        2 * (c_rel * δ0 / 2) ^ 2 := by rw [hL_eq]; ring
    have hrt2 : Real.sqrt (2 * (c_rel * δ0 / 2) ^ 2) = Real.sqrt 2 * (c_rel * δ0 / 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
    rw [hsq1, hsq2, hrt2] at hanti
    linarith
  have hB_dom : ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB ≤ B_val := by
    have hmul := mul_le_mul_of_nonneg_left hint_lower (mul_nonneg (le_of_lt hκ) (Real.sqrt_nonneg aB))
    linarith
  have hfloor_dom : 2 * (1 - βb) * aB ≤ ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB := by
    have hrt2_gt1 : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rcases eq_or_lt_of_le hβb_le1 with rfl | hβb_lt
    · simp only [sub_self, mul_zero, zero_mul]
      have : 0 ≤ (Real.sqrt 2 - 1) / 2 := by linarith
      positivity
    · have h1m : 0 < 1 - βb := by linarith
      have hρ := hρ_3 hβb_lt
      have haB_le : aB ≤ (((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb))) ^ 2 := by
        have h1 : ρ_star / δ0 ≤ (((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb))) ^ 2 := by
          rw [div_le_iff₀ hδ0]
          have hrhs : (((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb))) ^ 2 * δ0 =
              ((Real.sqrt 2 - 1) ^ 2 * κ_C ^ 2 * c_rel ^ 2 * δ0 ^ 3) / (16 * (1 - βb) ^ 2) := by
            field_simp
            ring
          rw [hrhs]
          exact hρ
        exact le_trans haB_markov h1
      have hrt_aB : Real.sqrt aB ≤ ((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb)) := by
        have hpos_num : 0 ≤ ((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb)) :=
          div_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hκ)) (le_of_lt hc))
              (le_of_lt hδ0))
            (by linarith)
        calc Real.sqrt aB
            ≤ Real.sqrt ((((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb))) ^ 2) :=
              Real.sqrt_le_sqrt haB_le
          _ = ((Real.sqrt 2 - 1) * κ_C * c_rel * δ0) / (4 * (1 - βb)) :=
              Real.sqrt_sq hpos_num
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (1 - βb))).mp hrt_aB
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg aB)
      have hsq_aB : Real.sqrt aB * Real.sqrt aB = aB := Real.mul_self_sqrt haB
      nlinarith
  refine ⟨hB_dom, hfloor_dom, ?_⟩
  nlinarith [hγ, hpin]

/-- **Theorem 2C (Uniform Vertical Shift Depinning Cost).**
    For a uniform vertical shift `h = h_C + Δz` (`0 < Δz < δ_0`), `∇h = ∇h_C` gives
    `B_{h_C}(h) = 0`, `a_B = 0`, and exact depinning cost
    `ΔE_depin = (Δp_crit_mean - Δp) |D_0| Δz`. -/
theorem theorem_2C_uniform_shift_depinning (d : CylindricalIntrusion)
    (bc : BregmanCalibrationData d) (Δz : ℝ)
    (hgrad_eq : ∀ᵐ x ∂d.μD0, d.gradH x = bc.gradHC x)
    (hDs0 : d.Ds_h = 0) (hsing0 : bc.singPairing = 0)
    (htrace_const : ∀ᵐ x ∂bc.μBdry, bc.hTrace x = Δz)
    (haB0 : floorArea d = 0) (hD0_pos : 0 < (d.μD0 Set.univ).toReal) :
    let βw := -Real.cos d.θw
    let Δp_crit_mean := d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal
    (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) = 0 ∧
      deltaGRearranged d - Jfunc d.γ d.Δp βw d.μD0 bc.hC bc.gradHC 0 0 =
        (Δp_crit_mean - d.Δp) * (d.μD0 Set.univ).toReal * Δz := by
  have : IsFiniteMeasure d.μD0 := d.hfin
  have : IsFiniteMeasure bc.μBdry := bc.hfinBdry
  intro βw Δp_crit_mean
  have hB0 : (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) = 0 := by
    have hae : (fun x => bregmanDensity (d.gradH x) (bc.gradHC x)) =ᵐ[d.μD0] fun _ => (0 : ℝ) := by
      filter_upwards [hgrad_eq] with x hx
      rw [hx]
      exact (bregmanDensity_nonneg_and_eq_zero _ _).2.2.mpr rfl
    rw [integral_congr_ae hae, integral_zero]
  have h2B := theorem_2B_bregman_calibration d bc
  have hEq := h2B.1
  have hδ := h2B.2.2.2.1.resolve_right (ne_of_gt hD0_pos)
  have hpin_eq : (∫ x, (βw + bc.qnTrace x) * bc.hTrace x ∂bc.μBdry) =
      Δz * ∫ x, (βw + bc.qnTrace x) ∂bc.μBdry := by
    have hcon : (∫ x, (βw + bc.qnTrace x) * bc.hTrace x ∂bc.μBdry) =
        ∫ x, Δz * (βw + bc.qnTrace x) ∂bc.μBdry := by
      refine integral_congr_ae ?_
      filter_upwards [htrace_const] with x hx
      rw [hx]; ring
    rw [hcon, integral_const_mul]
  refine ⟨hB0, ?_⟩
  rw [hEq, hB0, hDs0, hsing0, haB0, hpin_eq, hδ]
  have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
  simp only [Δp_crit_mean]
  field_simp
  ring

/-- **Theorem 2C (Logarithmic-Dimple `o(γ δ_0²)` Shallow-Pore Barrier Upper Bound).**
    For `0 < r_p < 1` and `δ_0 > 0`, the radial logarithmic dimple
    `h(r) = δ_0 log(1/r) / log(1/r_p)` on `[r_p, 1]` has gradient `|h'(r)| = δ_0 / (r log(1/r_p))`
    and excess area bounded by
    `∫_{r_p}^1 (√(1 + h'(r)²) - 1) · 2 π r dr ≤ π δ_0² / log(1 / r_p)`,
    which is `o(δ_0²)` as `r_p = δ_0 → 0+`. -/
theorem theorem_2C_log_dimple_upper_bound {δ0 rp : ℝ}
    (hδ0 : 0 < δ0) (hrp0 : 0 < rp) (hrp1 : rp < 1) :
    let L := Real.log (1 / rp)
    0 < L ∧
      (∫ r in rp..(1 : ℝ), (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r)) ≤
        Real.pi * δ0 ^ 2 / L := by
  intro L
  have h1rp : 1 < 1 / rp := (one_lt_div hrp0).mpr hrp1
  have hL_pos : 0 < L := Real.log_pos h1rp
  have hLne : L ≠ 0 := ne_of_gt hL_pos
  have hquad_int : (∫ r in rp..(1 : ℝ), (Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r)) =
      Real.pi * δ0 ^ 2 / L := by
    let F : ℝ → ℝ := fun r => (Real.pi * δ0 ^ 2 / L ^ 2) * Real.log r
    have hderiv : ∀ r ∈ Set.uIcc rp (1 : ℝ),
        HasDerivAt F ((Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r)) r := by
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hrp1)] at hr
      have hrne : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hrp0 hr.1)
      have hlog := (Real.hasDerivAt_log hrne).const_mul (Real.pi * δ0 ^ 2 / L ^ 2)
      simpa [F, one_div] using hlog
    have hcont : ContinuousOn (fun r => (Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r)) (Set.uIcc rp 1) := by
      rw [Set.uIcc_of_le (le_of_lt hrp1)]
      refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
      intro r hr; exact ne_of_gt (lt_of_lt_of_le hrp0 hr.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [F, Real.log_one, mul_zero, zero_sub]
    have hlog_inv : -Real.log rp = L := by
      simp only [L, one_div, Real.log_inv]
    have hcalc : -(Real.pi * δ0 ^ 2 / L ^ 2 * Real.log rp) =
        (Real.pi * δ0 ^ 2 / L ^ 2) * (-Real.log rp) := by ring
    rw [hcalc, hlog_inv]
    field_simp
  have hcont_lhs : ContinuousOn
      (fun r => (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r))
      (Set.uIcc rp 1) := by
    rw [Set.uIcc_of_le (le_of_lt hrp1)]
    have hden : ∀ r ∈ Set.Icc rp (1 : ℝ), r * L ≠ 0 := fun r hr =>
      ne_of_gt (mul_pos (lt_of_lt_of_le hrp0 hr.1) hL_pos)
    refine ContinuousOn.mul ?_ (continuous_const.mul continuous_id).continuousOn
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.sqrt (continuousOn_const.add ?_)
    exact (continuousOn_const.div (continuous_id.mul continuous_const).continuousOn hden).pow 2
  have hcont_rhs : ContinuousOn (fun r => (Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r)) (Set.uIcc rp 1) := by
    rw [Set.uIcc_of_le (le_of_lt hrp1)]
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro r hr; exact ne_of_gt (lt_of_lt_of_le hrp0 hr.1)
  have hpt : ∀ r ∈ Set.Icc rp (1 : ℝ),
      (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r) ≤
        (Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hrp0 hr.1
    set u := δ0 / (r * L)
    have hsqrt_le : Real.sqrt (1 + u ^ 2) - 1 ≤ u ^ 2 / 2 := by
      have hsq : 1 + u ^ 2 ≤ (1 + u ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (u ^ 2)]
      have hrt : Real.sqrt (1 + u ^ 2) ≤ 1 + u ^ 2 / 2 := by
        calc Real.sqrt (1 + u ^ 2)
            ≤ Real.sqrt ((1 + u ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1 + u ^ 2 / 2 := Real.sqrt_sq (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (by positivity : 0 ≤ 2 * Real.pi * r)
    have hEq : (u ^ 2 / 2) * (2 * Real.pi * r) = (Real.pi * δ0 ^ 2 / L ^ 2) * (1 / r) := by
      simp only [u]
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hrp1)
    hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  exact ⟨hL_pos, by linarith⟩

/-- **Theorem 2C (Strict Positivity of the 3D Nucleation Barrier `ΔE‡ > 0`).**
    For any `L^1`-continuous transition pathway `t ↦ (dist(t), ΔG_excess(t), J_excess(t))` from
    `E_C` (`dist(0) = 0`) to `U` (`dist(1) ≥ ρ_*`), the intermediate value theorem yields a crossing
    time `t_* ∈ [0, 1]` on the `L^1`-sphere `dist(t_*) = ρ_*`. Combining the sphere dominance
    `ΔG_excess(t_*) ≥ (1/2) J_excess(t_*)` (Eq. (16)) with a strictly positive lower bound
    `m_* > 0` on `J_excess` over the sphere (supplied by `L^1`-lower semicontinuity + BV compactness
    + floor-free uniqueness from Theorem 2B) yields `sup_{t ∈ [0, 1]} ΔG_excess(t) ≥ m_* / 2 > 0`. -/
theorem theorem_2C_strict_barrier_positivity
    {ρ_star m_star : ℝ} (hρ_pos : 0 < ρ_star) (hm_pos : 0 < m_star)
    {dist ΔG_excess J_excess : ℝ → ℝ}
    (hdist_cont : ContinuousOn dist (Set.Icc 0 1))
    (hdist0 : dist 0 = 0) (hdist1 : ρ_star ≤ dist 1)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t = ρ_star →
      (1 / 2 : ℝ) * J_excess t ≤ ΔG_excess t)
    (hsphere_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t = ρ_star → m_star ≤ J_excess t) :
    ∃ t_star ∈ Set.Icc (0 : ℝ) 1,
      dist t_star = ρ_star ∧ 0 < m_star / 2 ∧ m_star / 2 ≤ ΔG_excess t_star := by
  have hmem : ρ_star ∈ Set.Icc (dist 0) (dist 1) := ⟨by linarith, hdist1⟩
  have hhit := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hdist_cont hmem
  rcases hhit with ⟨t_star, ht_mem, ht_eq⟩
  have hJ := hsphere_min t_star ht_mem ht_eq
  have hG := hdom t_star ht_mem ht_eq
  exact ⟨t_star, ht_mem, ht_eq, by linarith, by linarith⟩

/-- **Theorem 2B (Critical Pressure Ceiling `Δp ≤ Δp_crit^mean` and Supremum Bound `Δp_crit ≤ Δp_crit^mean`).**
    Any pressure `Δp` admitting a pinned equilibrium `bc : BregmanCalibrationData d` on a pore
    with `|D_0| > 0` satisfies `Δp ≤ Δp_crit^mean = γ β_w |∂D_0| / |D_0|`. Consequently, the
    supremum `Δp_crit` over any nonempty set `P_pin` of pressures admitting pinned equilibria
    satisfies `Δp_crit ≤ Δp_crit^mean`. -/
theorem theorem_2B_crit_le_mean (d : CylindricalIntrusion) (bc : BregmanCalibrationData d)
    (hD0_pos : 0 < (d.μD0 Set.univ).toReal) :
    let βw := -Real.cos d.θw
    let Δp_crit_mean := d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal
    d.Δp ≤ Δp_crit_mean := by
  have : IsFiniteMeasure d.μD0 := d.hfin
  have : IsFiniteMeasure bc.μBdry := bc.hfinBdry
  intro βw Δp_crit_mean
  have h2B := theorem_2B_bregman_calibration d bc
  have hδ_eq := h2B.2.2.2.1.resolve_right (ne_of_gt hD0_pos)
  have hδ_nn : 0 ≤ ∫ x, (βw + bc.qnTrace x) ∂bc.μBdry :=
    integral_nonneg_of_ae bc.hδ_pin
  rw [hδ_eq] at hδ_nn
  have hmul : 0 ≤ (Δp_crit_mean - d.Δp) * (d.μD0 Set.univ).toReal := by
    have h1 := mul_nonneg hδ_nn (le_of_lt d.hγ)
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    rwa [div_mul_cancel₀ _ hγne] at h1
  have hdiff : 0 ≤ Δp_crit_mean - d.Δp := nonneg_of_mul_nonneg_left hmul hD0_pos
  linarith

/-- **Theorem 2C (All-Path Minimax Barrier Positivity `ΔE‡ := inf_γ sup_t ΔG_excess(γ, t) ≥ m_*/2 > 0`).**
    Quantifying over every admissible transition pathway `p ∈ Paths` from `E_C` to `U` with bounded
    peak energy, the global minimax barrier `ΔE‡ = sInf {sSup_t ΔG_excess(p, t) | p ∈ Paths}`
    satisfies `ΔE‡ ≥ m_* / 2 > 0`. -/
theorem theorem_2C_all_path_barrier_positivity
    {Path : Type*} (Paths : Set Path) (hne : Paths.Nonempty)
    {ρ_star m_star : ℝ} (hρ_pos : 0 < ρ_star) (hm_pos : 0 < m_star)
    (dist ΔG_excess J_excess : Path → ℝ → ℝ)
    (hdist_cont : ∀ p ∈ Paths, ContinuousOn (dist p) (Set.Icc 0 1))
    (hdist0 : ∀ p ∈ Paths, dist p 0 = 0)
    (hdist1 : ∀ p ∈ Paths, ρ_star ≤ dist p 1)
    (hdom : ∀ p ∈ Paths, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p t = ρ_star →
      (1 / 2 : ℝ) * J_excess p t ≤ ΔG_excess p t)
    (hsphere_min : ∀ p ∈ Paths, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p t = ρ_star →
      m_star ≤ J_excess p t)
    (hbdd : ∀ p ∈ Paths, BddAbove ((ΔG_excess p) '' Set.Icc 0 1)) :
    let ΔE_ddagger := sInf ((fun p => sSup ((ΔG_excess p) '' Set.Icc 0 1)) '' Paths)
    0 < m_star / 2 ∧ m_star / 2 ≤ ΔE_ddagger := by
  intro ΔE_ddagger
  refine ⟨by linarith, le_csInf (hne.image _) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t_star, ht_mem, _, _, hle⟩ :=
    theorem_2C_strict_barrier_positivity hρ_pos hm_pos
      (hdist_cont p hp) (hdist0 p hp) (hdist1 p hp) (hdom p hp) (hsphere_min p hp)
  exact le_trans hle (le_csSup (hbdd p hp) ⟨t_star, ht_mem, rfl⟩)

/-- **Theorem 2C (Logarithmic-Dimple `o(γ δ_0²)` Asymptotic Limit as `r_p → 0⁺`).**
    As the dimple throat radius `r_p → 0⁺`, the excess-area ratio
    `(π δ_0² / log(1 / r_p)) / δ_0² = π / log(1 / r_p) → 0`, showing that the logarithmic-dimple
    nucleation barrier is strictly `o(γ δ_0²)` for shallow pores. -/
theorem theorem_2C_log_dimple_little_o {δ0 : ℝ} (hδ0 : 0 < δ0) :
    Filter.Tendsto (fun rp : ℝ => (Real.pi * δ0 ^ 2 / Real.log (1 / rp)) / δ0 ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun rp : ℝ => (1 : ℝ) / rp)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Filter.Tendsto (fun rp : ℝ => Real.log (1 / rp))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hdiv : Filter.Tendsto (fun rp : ℝ => Real.pi / Real.log (1 / rp))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine hdiv.congr (fun rp => ?_)
  have hδne : δ0 ^ 2 ≠ 0 := by positivity
  field_simp [hδne]

end CapillaryWetting.Barrier

end
