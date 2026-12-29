-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Sessile

open MeasureTheory

/-- Bound `|vZ v| ≤ ‖v‖` via Cauchy–Schwarz with `‖ez‖ = 1`. -/
lemma abs_vZ_le_norm (v : Vec3) : |vZ v| ≤ ‖v‖ := by
  have hcs := abs_real_inner_le_norm v ez
  have hez : ‖ez‖ = 1 := by
    simp [ez]
  simpa [vZ, hez] using hcs

/-- For a unit vector `v`, `(vZ v)² ≤ 1`. -/
lemma vZ_sq_le_one {v : Vec3} (hv : ‖v‖ = 1) : (vZ v) ^ 2 ≤ 1 := by
  have h1 : |vZ v| ≤ 1 := by
    have := abs_vZ_le_norm v
    linarith
  nlinarith [sq_abs (vZ v), abs_nonneg (vZ v)]

/-- Exact derivative of the vertical scaling area functional `areaVertScale` at `λ = 1`:
    `d/dλ|_{λ=1} ∫_M √(λ² (1 - ν_z²) + ν_z²) dμ_M = ∫_M (1 - ν_z²) dμ_M`. -/
theorem hasDerivAt_areaVertScale
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1) :
    HasDerivAt (areaVertScale μM νE) (normalPerpSqIntegral μM νE) 1 := by
  let F : ℝ → Vec3 → ℝ := fun lam x =>
    Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2)
  let F' : ℝ → Vec3 → ℝ := fun lam x =>
    (lam * (1 - (vZ (νE x)) ^ 2)) /
      Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2)
  have hmeas2 : AEStronglyMeasurable (fun x => (vZ (νE x)) ^ 2) μM := hmeas.pow 2
  have hmeas1m : AEStronglyMeasurable (fun x => 1 - (vZ (νE x)) ^ 2) μM :=
    aestronglyMeasurable_const.sub hmeas2
  have hF_meas : ∀ᶠ lam in nhds (1 : ℝ), AEStronglyMeasurable (F lam) μM := by
    filter_upwards with lam
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hmeas1m.const_mul (lam ^ 2)).add hmeas2)
  have hF_int : Integrable (F 1) μM := by
    have hconst : Integrable (fun _ : Vec3 => (1 : ℝ)) μM := integrable_const 1
    refine hconst.congr ?_
    filter_upwards [hunit] with x _
    simp only [F, one_pow, one_mul, sub_add_cancel, Real.sqrt_one]
  have hF'_meas : AEStronglyMeasurable (F' 1) μM := by
    refine hmeas1m.congr ?_
    filter_upwards [hunit] with x _
    simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]
  have h_bound : ∀ᵐ x ∂μM, ∀ lam ∈ Metric.ball (1 : ℝ) (1 / 2), ‖F' lam x‖ ≤ (3 : ℝ) := by
    filter_upwards [hunit] with x hx lam hlam
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hlam_lo : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam).1]
    have hlam_hi : lam < (3 / 2 : ℝ) := by linarith [(abs_lt.mp hlam).2]
    have hnz : (vZ (νE x)) ^ 2 ≤ 1 := vZ_sq_le_one hx
    have hnz0 : 0 ≤ (vZ (νE x)) ^ 2 := sq_nonneg _
    have hlam2 : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hrad : (1 / 4 : ℝ) ≤ lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2 := by
      nlinarith
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by norm_num
        _ ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) :=
          Real.sqrt_le_sqrt hrad
    have hnum_nonneg : 0 ≤ lam * (1 - (vZ (νE x)) ^ 2) := by nlinarith
    have hden_pos : 0 < Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have h_diff : ∀ᵐ x ∂μM, ∀ lam ∈ Metric.ball (1 : ℝ) (1 / 2), HasDerivAt (fun t => F t x) (F' lam x) lam := by
    filter_upwards [hunit] with x hx lam hlam
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hlam_lo : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam).1]
    have hnz : (vZ (νE x)) ^ 2 ≤ 1 := vZ_sq_le_one hx
    have hnz0 : 0 ≤ (vZ (νE x)) ^ 2 := sq_nonneg _
    have hlam2 : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hrad_pos : 0 < lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2 := by nlinarith
    have hinner : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2)
        (2 * lam * (1 - (vZ (νE x)) ^ 2)) lam := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * lam) lam := by
        simpa using hasDerivAt_pow 2 lam
      have h2 := h1.mul_const (1 - (vZ (νE x)) ^ 2)
      simpa using h2.add_const ((vZ (νE x)) ^ 2)
    have hsqrt := hinner.sqrt hrad_pos.ne'
    have hder : (2 * lam * (1 - (vZ (νE x)) ^ 2)) /
        (2 * Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2)) = F' lam x := by
      simp only [F']; ring
    rw [hder] at hsqrt
    exact hsqrt
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    hF_meas hF_int hF'_meas h_bound (integrable_const (3 : ℝ)) h_diff
  have heq : (∫ x, F' 1 x ∂μM) = normalPerpSqIntegral μM νE := by
    refine integral_congr_ae ?_
    filter_upwards [hunit] with x _
    simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]
  have hres : HasDerivAt (areaVertScale μM νE) (∫ x, F' 1 x ∂μM) 1 := hmain.2
  rwa [heq] at hres

/-- Exact derivative of the horizontal scaling area functional `areaHorizScale` at `λ = 1`:
    `d/dλ|_{λ=1} ∫_M √(λ² (1 - ν_z²) + λ⁴ ν_z²) dμ_M = ∫_M (1 + ν_z²) dμ_M`. -/
theorem hasDerivAt_areaHorizScale
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1) :
    HasDerivAt (areaHorizScale μM νE) (surfaceArea μM + normalZSqIntegral μM νE) 1 := by
  let F : ℝ → Vec3 → ℝ := fun lam x =>
    Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2)
  let F' : ℝ → Vec3 → ℝ := fun lam x =>
    (lam * (1 - (vZ (νE x)) ^ 2) + 2 * lam ^ 3 * (vZ (νE x)) ^ 2) /
      Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2)
  have hmeas2 : AEStronglyMeasurable (fun x => (vZ (νE x)) ^ 2) μM := hmeas.pow 2
  have hmeas1m : AEStronglyMeasurable (fun x => 1 - (vZ (νE x)) ^ 2) μM :=
    aestronglyMeasurable_const.sub hmeas2
  have hF_meas : ∀ᶠ lam in nhds (1 : ℝ), AEStronglyMeasurable (F lam) μM := by
    filter_upwards with lam
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hmeas1m.const_mul (lam ^ 2)).add (hmeas2.const_mul (lam ^ 4)))
  have hF_int : Integrable (F 1) μM := by
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hunit] with x _
    simp only [F, one_pow, one_mul, sub_add_cancel, Real.sqrt_one]
  have hF'_meas : AEStronglyMeasurable (F' 1) μM := by
    have h1 : AEStronglyMeasurable (fun x => (1 : ℝ) + (vZ (νE x)) ^ 2) μM :=
      aestronglyMeasurable_const.add hmeas2
    refine h1.congr ?_
    filter_upwards [hunit] with x _
    simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]
    ring
  have h_bound : ∀ᵐ x ∂μM, ∀ lam ∈ Metric.ball (1 : ℝ) (1 / 2), ‖F' lam x‖ ≤ (40 : ℝ) := by
    filter_upwards [hunit] with x hx lam hlam
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hlam_lo : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam).1]
    have hlam_hi : lam < (3 / 2 : ℝ) := by linarith [(abs_lt.mp hlam).2]
    have hnz : (vZ (νE x)) ^ 2 ≤ 1 := vZ_sq_le_one hx
    have hnz0 : 0 ≤ (vZ (νE x)) ^ 2 := sq_nonneg _
    have hlam2 : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hlam4 : (1 / 16 : ℝ) ≤ lam ^ 4 := by nlinarith
    have hrad : (1 / 16 : ℝ) ≤ lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2 := by
      nlinarith
    have hsq_ge : (1 / 4 : ℝ) ≤
        Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) := by
      calc (1 / 4 : ℝ) = Real.sqrt (1 / 16 : ℝ) := by norm_num
        _ ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) :=
          Real.sqrt_le_sqrt hrad
    have hnum_nonneg : 0 ≤ lam * (1 - (vZ (νE x)) ^ 2) + 2 * lam ^ 3 * (vZ (νE x)) ^ 2 := by
      have hlam3 : 0 ≤ lam ^ 3 := by positivity
      nlinarith
    have hden_pos : 0 < Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) := by
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    rw [div_le_iff₀ hden_pos]
    have hlam3_hi : lam ^ 3 ≤ (27 / 8 : ℝ) := by nlinarith
    nlinarith
  have h_diff : ∀ᵐ x ∂μM, ∀ lam ∈ Metric.ball (1 : ℝ) (1 / 2), HasDerivAt (fun t => F t x) (F' lam x) lam := by
    filter_upwards [hunit] with x hx lam hlam
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hlam_lo : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam).1]
    have hnz : (vZ (νE x)) ^ 2 ≤ 1 := vZ_sq_le_one hx
    have hnz0 : 0 ≤ (vZ (νE x)) ^ 2 := sq_nonneg _
    have hlam2 : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hlam4 : (1 / 16 : ℝ) ≤ lam ^ 4 := by nlinarith
    have hrad_pos : 0 < lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - (vZ (νE x)) ^ 2))
        (2 * lam * (1 - (vZ (νE x)) ^ 2)) lam := by
      simpa using (hasDerivAt_pow 2 lam).mul_const (1 - (vZ (νE x)) ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 4 * (vZ (νE x)) ^ 2)
        (4 * lam ^ 3 * (vZ (νE x)) ^ 2) lam := by
      simpa using (hasDerivAt_pow 4 lam).mul_const ((vZ (νE x)) ^ 2)
    have hadd : HasDerivAt
        (fun t : ℝ => t ^ 2 * (1 - (vZ (νE x)) ^ 2) + t ^ 4 * (vZ (νE x)) ^ 2)
        (2 * lam * (1 - (vZ (νE x)) ^ 2) + 4 * lam ^ 3 * (vZ (νE x)) ^ 2) lam :=
      h1.add h2
    have hsqrt := hadd.sqrt hrad_pos.ne'
    have hder : (2 * lam * (1 - (vZ (νE x)) ^ 2) + 4 * lam ^ 3 * (vZ (νE x)) ^ 2) /
        (2 * Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2)) = F' lam x := by
      simp only [F']; ring
    rw [hder] at hsqrt
    exact hsqrt
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    hF_meas hF_int hF'_meas h_bound (integrable_const (40 : ℝ)) h_diff
  have hint_nz : Integrable (fun x => (vZ (νE x)) ^ 2) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.pow 2) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have heq : (∫ x, F' 1 x ∂μM) = surfaceArea μM + normalZSqIntegral μM νE := by
    have hpt : (∫ x, F' 1 x ∂μM) = ∫ x, ((1 : ℝ) + (vZ (νE x)) ^ 2) ∂μM := by
      refine integral_congr_ae ?_
      filter_upwards [hunit] with x _
      simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]
      ring
    rw [hpt, integral_add (integrable_const (1 : ℝ)) hint_nz]
    rfl
  have hres : HasDerivAt (areaHorizScale μM νE) (∫ x, F' 1 x ∂μM) 1 := hmain.2
  rwa [heq] at hres

/-- Partition identity `I_⊥ + I_z = |M|`. -/
lemma normalPerpSqIntegral_add_normalZSqIntegral
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1) :
    normalPerpSqIntegral μM νE + normalZSqIntegral μM νE = surfaceArea μM := by
  have hint_nz : Integrable (fun x => (vZ (νE x)) ^ 2) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.pow 2) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_perp : Integrable (fun x => 1 - (vZ (νE x)) ^ 2) μM :=
    (integrable_const (1 : ℝ)).sub hint_nz
  unfold normalPerpSqIntegral normalZSqIntegral surfaceArea
  rw [← integral_add hint_perp hint_nz]
  refine integral_congr_ae ?_
  filter_upwards with x
  ring

/-- Theorem 3A (Substrate-Independent Vertical Virial, Eq. (17), `eq:thm3a`):
    For every equilibrium 3D sessile drop (pinned or chemically patterned),
    `p_0 V = γ ∫_M (1 - ν_z²) dμ_M + 2 U_grav`. -/
theorem theorem_3A_vertical_virial (d : SessileDrop) :
    d.p0 * d.V = d.γ * normalPerpSqIntegral d.μM d.νE + 2 * d.Ugrav := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hA := hasDerivAt_areaVertScale d.μM d.νE d.hmeas d.hunit
  have hG : HasDerivAt (sessileGVert d.γ d.p0 d.V d.W_wet d.Ugrav d.μM d.νE)
      (d.γ * normalPerpSqIntegral d.μM d.νE + 2 * d.Ugrav - d.p0 * d.V) 1 := by
    have h1 := (hA.const_mul d.γ).sub_const (d.γ * d.W_wet)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * d.Ugrav) (2 * d.Ugrav) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const d.Ugrav
    have h3 : HasDerivAt (fun lam : ℝ => lam * (d.p0 * d.V)) (d.p0 * d.V) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (d.p0 * d.V)
    have hcomb := (h1.add h2).sub h3
    have hfun : (fun lam : ℝ =>
        d.γ * areaVertScale d.μM d.νE lam - d.γ * d.W_wet + lam ^ 2 * d.Ugrav - lam * (d.p0 * d.V)) =
        sessileGVert d.γ d.p0 d.V d.W_wet d.Ugrav d.μM d.νE := rfl
    rw [← hfun]
    exact hcomb
  have hzero := hG.deriv.symm.trans d.h_vert_stat
  linarith

/-- Horizontal virial derived directly from horizontal-dilation stationarity on a
    homogeneous free-contact-line flat plate (Step 3.2). -/
theorem sessile_horizontal_virial (d : HomogeneousSessileDrop) :
    d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
      2 * d.γ * Real.cos d.θY * d.A0 + 2 * d.Ugrav - 2 * d.p0 * d.V = 0 := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hA := hasDerivAt_areaHorizScale d.μM d.νE d.hmeas d.hunit
  have h1 := hA.const_mul d.γ
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.γ * Real.cos d.θY * d.A0))
      (2 * (d.γ * Real.cos d.θY * d.A0)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.γ * Real.cos d.θY * d.A0)
  have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * d.Ugrav) (2 * d.Ugrav) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const d.Ugrav
  have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.p0 * d.V)) (2 * (d.p0 * d.V)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.p0 * d.V)
  have hcomb := ((h1.sub h2).add h3).sub h4
  have hG : HasDerivAt (sessileGHoriz d.γ d.p0 d.V d.θY d.A0 d.Ugrav d.μM d.νE)
      (d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
        2 * d.γ * Real.cos d.θY * d.A0 + 2 * d.Ugrav - 2 * d.p0 * d.V) 1 := by
    have hfun : (fun lam : ℝ =>
        d.γ * areaHorizScale d.μM d.νE lam - lam ^ 2 * (d.γ * Real.cos d.θY * d.A0) +
          lam ^ 2 * d.Ugrav - lam ^ 2 * (d.p0 * d.V)) =
        sessileGHoriz d.γ d.p0 d.V d.θY d.A0 d.Ugrav d.μM d.νE := rfl
    have hderiv_eq :
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * (d.γ * Real.cos d.θY * d.A0) + 2 * d.Ugrav - 2 * (d.p0 * d.V) =
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * d.γ * Real.cos d.θY * d.A0 + 2 * d.Ugrav - 2 * d.p0 * d.V := by ring
    rw [← hfun, ← hderiv_eq]
    exact hcomb
  exact hG.deriv.symm.trans d.h_horiz_stat

/-- Theorem 3B (Exact All-Bond-Number Equipartition, Eq. (18), `eq:thm3b`):
    On a homogeneous flat plate with a free contact line,
    (1) `p_0 V = 2 γ (I_z - cos θ_Y A_0)`,
    (2) `U_grav = F_cap - (3/2) γ ∫_M (1 - ν_z²) dμ_M`, and
    (3) whenever `∫_M (1 - ν_z²) dμ_M > 0`, `U_grav < F_cap` strictly. -/
theorem theorem_3B_equipartition (d : HomogeneousSessileDrop) :
    d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) ∧
      d.Ugrav = Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE ∧
      (0 < normalPerpSqIntegral d.μM d.νE → d.Ugrav < Fcap d.γ d.μM d.W_wet) := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hvert := theorem_3A_vertical_virial d.toSessileDrop
  have hhoriz := sessile_horizontal_virial d
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral d.μM d.νE d.hmeas d.hunit
  have hγpart : d.γ * normalPerpSqIntegral d.μM d.νE + d.γ * normalZSqIntegral d.μM d.νE =
      d.γ * surfaceArea d.μM := by linear_combination d.γ * hpart
  have hFcap : Fcap d.γ d.μM d.W_wet = d.γ * (surfaceArea d.μM - Real.cos d.θY * d.A0) := by
    simp [Fcap, d.hW_wet]
  have hp0 : d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) := by
    linarith
  have hUg : d.Ugrav = Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE := by
    linarith
  refine ⟨hp0, hUg, ?_⟩
  intro hpos
  have hγ : 0 < d.γ := d.hγ
  nlinarith

/-- Theorem 3B (Zero-Gravity Spherical-Cap Exact Integral Identity):
    For every radius `R > 0` and Young angle `θ_Y`, the exact spherical-cap integral
    `(3/2) γ · (2 π R² ∫_{cos θ_Y}^1 (1 - u²) du)` equals `γ (2 π R² (1 - cos θ_Y) - cos θ_Y · π R² sin² θ_Y)`. -/
theorem theorem_3B_spherical_cap_integral (γ R θY : ℝ) :
    (3 / 2 : ℝ) * γ * (2 * Real.pi * R ^ 2 * ∫ u in Real.cos θY..(1 : ℝ), (1 - u ^ 2)) =
      γ * (2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
        Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2)) := by
  have hderiv : ∀ u ∈ Set.uIcc (Real.cos θY) (1 : ℝ),
      HasDerivAt (fun t : ℝ => t - t ^ 3 / 3) (1 - u ^ 2) u := by
    intro u _
    have h1 := hasDerivAt_id u
    have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
      have hp := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      convert hp using 1; ring
    exact h1.sub h2
  have hint : IntervalIntegrable (fun u : ℝ => 1 - u ^ 2) volume (Real.cos θY) 1 :=
    (continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin θY ^ 2 = 1 - Real.cos θY ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θY]
  rw [hsin]
  ring

/-- Helper identity: `1 - cos θ = 2 sin²(θ / 2)`. -/
lemma one_sub_cos_eq_two_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [hcos, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Helper: `puddleEnergy γ drho_g θY V = 2 * γ * sin(θY / 2) * V / √(γ / drho_g)` for `γ, drho_g > 0`, `θY ∈ (0, π)`. -/
lemma puddleEnergy_eq_capillary_length (γ drho_g θY V : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) :
    puddleEnergy γ drho_g θY V =
      2 * γ * Real.sin (θY / 2) * V / Real.sqrt (γ / drho_g) := by
  unfold puddleEnergy
  have hsin_pos : 0 < Real.sin (θY / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [one_sub_cos_eq_two_sin_sq_half]
  have hrad : 2 * γ * drho_g * (2 * Real.sin (θY / 2) ^ 2) =
      (2 * Real.sin (θY / 2)) ^ 2 * (γ * drho_g) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsq_div : Real.sqrt (γ / drho_g) = Real.sqrt γ / Real.sqrt drho_g :=
    Real.sqrt_div hγ.le drho_g
  have hsq_mul : Real.sqrt (γ * drho_g) = Real.sqrt γ * Real.sqrt drho_g :=
    Real.sqrt_mul hγ.le drho_g
  rw [hsq_div, hsq_mul]
  have hsγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsg : Real.sqrt drho_g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have hγsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  field_simp [hsγ, hsg]
  rw [hγsq]
  ring

/-- Theorem 3B (Zero-Gravity Winterbottom Exact Equality):
    At `g = 0`, any global minimizer `E_min(V)` satisfying the Winterbottom isoperimetric lower bound
    `F(E_min) ≥ γ c_cap(θ_Y) V^(2/3)` and comparison against the spherical cap `F(E_min) ≤ F(E_cap)`
    with `F(E_cap) = γ c_cap(θ_Y) V^(2/3)` attains exact equality
    `F(E_min) = F(E_cap) = γ c_cap(θ_Y) V^(2/3)`. -/
theorem theorem_3B_zero_gravity_winterbottom_equality
    (γ θY V F_min F_cap : ℝ)
    (_hV : 0 < V)
    (h_wb : γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) ≤ F_min)
    (h_le_cap : F_min ≤ F_cap)
    (h_cap_eq : F_cap = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)) :
    F_min = F_cap ∧ F_min = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
  constructor <;> linarith

/-- Theorem 3B (All-Bond-Number Global Energy Sandwich, Eq. (19), `eq:thm3b_sandwich`):
    For every global minimizer `E_min(V)` at `g > 0`,
    `max(γ c_cap(θ_Y) V^(2/3), √(2 γ Δρ g (1 - cos θ_Y)) V) ≤ F(E_min) ≤ min(F(E_cap), F(E_cyl))`. -/
theorem theorem_3B_all_bond_sandwich (m : GlobalSessileMinimizer) :
    max (m.γ * winterbottomConst m.θY * m.V ^ ((2 : ℝ) / 3))
        (puddleEnergy m.γ m.drho_g m.θY m.V) ≤ m.Fcap_val + m.Ugrav_val ∧
      m.Fcap_val + m.Ugrav_val ≤
        min m.F_cap_trial
          (puddleEnergy m.γ m.drho_g m.θY m.V +
            2 * Real.pi * m.γ *
              Real.sqrt (m.V / (Real.pi * puddleThickness m.γ m.drho_g m.θY)) *
              puddleThickness m.γ m.drho_g m.θY) := by
  constructor
  · apply max_le
    · linarith [m.h_winterbottom, m.hUgrav]
    · have hγ := m.hγ; have hg := m.hg; have hV := m.hV; have hA_proj := m.hA_proj
      have h1mcos : 0 < 1 - Real.cos m.θY := by
        have hsin : 0 < Real.sin (m.θY / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [m.hθ0]) (by linarith [m.hθpi, Real.pi_pos])
        rw [one_sub_cos_eq_two_sin_sq_half]; positivity
      have hprod : puddleEnergy m.γ m.drho_g m.θY m.V ^ 2 ≤ 4 * (m.Fcap_val * m.Ugrav_val) := by
        unfold puddleEnergy
        have hsq : Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 =
            2 * m.γ * m.drho_g * (1 - Real.cos m.θY) :=
          Real.sq_sqrt (by positivity)
        have hmul : (m.γ * (1 - Real.cos m.θY) * m.A_proj) *
            (m.drho_g * m.V ^ 2 / (2 * m.A_proj)) ≤ m.Fcap_val * m.Ugrav_val :=
          mul_le_mul m.h_slicing m.h_fiber (by positivity) (by linarith [m.h_slicing, show 0 ≤ m.γ * (1 - Real.cos m.θY) * m.A_proj by positivity])
        have hsimp : 4 * ((m.γ * (1 - Real.cos m.θY) * m.A_proj) *
            (m.drho_g * m.V ^ 2 / (2 * m.A_proj))) =
            2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * m.V ^ 2 := by
          have hA : m.A_proj ≠ 0 := m.hA_proj.ne'
          field_simp [hA]
          ring
        calc (Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) * m.V) ^ 2
            = Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 * m.V ^ 2 := by ring
          _ = 2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * m.V ^ 2 := by rw [hsq]
          _ = 4 * ((m.γ * (1 - Real.cos m.θY) * m.A_proj) *
                (m.drho_g * m.V ^ 2 / (2 * m.A_proj))) := hsimp.symm
          _ ≤ 4 * (m.Fcap_val * m.Ugrav_val) := by linarith
      have hFcap0 : 0 ≤ m.Fcap_val := by
        have : 0 ≤ m.γ * (1 - Real.cos m.θY) * m.A_proj := by positivity
        linarith [m.h_slicing]
      have hsum_sq : 4 * (m.Fcap_val * m.Ugrav_val) ≤ (m.Fcap_val + m.Ugrav_val) ^ 2 := by
        nlinarith [sq_nonneg (m.Fcap_val - m.Ugrav_val)]
      have hsq_le : puddleEnergy m.γ m.drho_g m.θY m.V ^ 2 ≤ (m.Fcap_val + m.Ugrav_val) ^ 2 :=
        le_trans hprod hsum_sq
      have hnonneg : 0 ≤ m.Fcap_val + m.Ugrav_val := add_nonneg hFcap0 m.hUgrav
      nlinarith [sq_nonneg (m.Fcap_val + m.Ugrav_val - puddleEnergy m.γ m.drho_g m.θY m.V),
        show 0 ≤ puddleEnergy m.γ m.drho_g m.θY m.V by unfold puddleEnergy; positivity]
  · exact le_min m.h_le_cap m.h_le_cyl

/-- Theorem 3B (Quantitative High-Bond-Number Equipartition and Puddle-Thickness Bounds):
    If `F(E_min) ≤ (1 + ε) F_pud` with `ε ≥ 0`, then:
    (1) `(√F_cap - √U_grav)² ≤ ε F_pud` (which yields `U_grav / F_cap = 1 - O(√ε) = 1 - O(Bo^{-3/8})`
        as `Bo → ∞` since `ε = O(Bo^{-3/4})`), and
    (2) with `x = h_eff / h_∞ = V / (h_∞ A_proj)`, `(1/2)(x + x⁻¹) ≤ 1 + ε` and
        `(x - 1)² ≤ 2 ε x` (which yields `h_eff / h_∞ = 1 + O(√ε) = 1 + O(Bo^{-3/8})`). -/
theorem theorem_3B_high_bond_asymptotics (m : GlobalSessileMinimizer) (ε : ℝ)
    (_hε : 0 ≤ ε)
    (hup : m.Fcap_val + m.Ugrav_val ≤ (1 + ε) * puddleEnergy m.γ m.drho_g m.θY m.V) :
    (Real.sqrt m.Fcap_val - Real.sqrt m.Ugrav_val) ^ 2 ≤
        ε * puddleEnergy m.γ m.drho_g m.θY m.V ∧
      let x := m.V / (puddleThickness m.γ m.drho_g m.θY * m.A_proj)
      (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + ε ∧ (x - 1) ^ 2 ≤ 2 * ε * x := by
  have hsin : 0 < Real.sin (m.θY / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [m.hθ0]) (by linarith [m.hθpi, Real.pi_pos])
  have h1mcos : 0 < 1 - Real.cos m.θY := by
    rw [one_sub_cos_eq_two_sin_sq_half]; positivity
  have hγ := m.hγ; have hg := m.hg; have hV := m.hV; have hA_proj := m.hA_proj
  have hFcap_pos : 0 < m.Fcap_val := lt_of_lt_of_le (by positivity) m.h_slicing
  have hUgrav_pos : 0 < m.Ugrav_val := lt_of_lt_of_le (by positivity) m.h_fiber
  have hFpud_pos : 0 < puddleEnergy m.γ m.drho_g m.θY m.V := by
    unfold puddleEnergy; positivity
  have hprod : puddleEnergy m.γ m.drho_g m.θY m.V ≤
      2 * Real.sqrt m.Fcap_val * Real.sqrt m.Ugrav_val := by
    have hsq_le : puddleEnergy m.γ m.drho_g m.θY m.V ^ 2 ≤
        (2 * Real.sqrt m.Fcap_val * Real.sqrt m.Ugrav_val) ^ 2 := by
      have hsq1 : Real.sqrt m.Fcap_val ^ 2 = m.Fcap_val := Real.sq_sqrt hFcap_pos.le
      have hsq2 : Real.sqrt m.Ugrav_val ^ 2 = m.Ugrav_val := Real.sq_sqrt hUgrav_pos.le
      have hsqP : Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) := Real.sq_sqrt (by positivity)
      have hmul : (m.γ * (1 - Real.cos m.θY) * m.A_proj) *
          (m.drho_g * m.V ^ 2 / (2 * m.A_proj)) ≤ m.Fcap_val * m.Ugrav_val :=
        mul_le_mul m.h_slicing m.h_fiber (by positivity) hFcap_pos.le
      have hA : m.A_proj ≠ 0 := m.hA_proj.ne'
      have hsimp : 4 * ((m.γ * (1 - Real.cos m.θY) * m.A_proj) *
          (m.drho_g * m.V ^ 2 / (2 * m.A_proj))) =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * m.V ^ 2 := by
        field_simp [hA]; ring
      unfold puddleEnergy
      calc (Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) * m.V) ^ 2
          = Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 * m.V ^ 2 := by ring
        _ = 2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * m.V ^ 2 := by rw [hsqP]
        _ ≤ 4 * (m.Fcap_val * m.Ugrav_val) := by linarith
        _ = (2 * Real.sqrt m.Fcap_val * Real.sqrt m.Ugrav_val) ^ 2 := by
            nlinarith [hsq1, hsq2]
    nlinarith [sq_nonneg (2 * Real.sqrt m.Fcap_val * Real.sqrt m.Ugrav_val -
      puddleEnergy m.γ m.drho_g m.θY m.V), show 0 ≤ 2 * Real.sqrt m.Fcap_val * Real.sqrt m.Ugrav_val by positivity]
  have hpart1 : (Real.sqrt m.Fcap_val - Real.sqrt m.Ugrav_val) ^ 2 ≤
      ε * puddleEnergy m.γ m.drho_g m.θY m.V := by
    have hsq1 : Real.sqrt m.Fcap_val ^ 2 = m.Fcap_val := Real.sq_sqrt hFcap_pos.le
    have hsq2 : Real.sqrt m.Ugrav_val ^ 2 = m.Ugrav_val := Real.sq_sqrt hUgrav_pos.le
    nlinarith [hsq1, hsq2]
  refine ⟨hpart1, ?_⟩
  dsimp only
  set h_inf := puddleThickness m.γ m.drho_g m.θY
  have hh_inf_pos : 0 < h_inf := by
    unfold h_inf puddleThickness
    have : 0 < Real.sqrt (m.γ / m.drho_g) := Real.sqrt_pos.mpr (div_pos m.hγ m.hg)
    positivity
  set x := m.V / (h_inf * m.A_proj)
  have hx_pos : 0 < x := div_pos m.hV (mul_pos hh_inf_pos m.hA_proj)
  have hsum_x : (1 / 2 : ℝ) * (x + x⁻¹) * puddleEnergy m.γ m.drho_g m.θY m.V =
      m.γ * (1 - Real.cos m.θY) * m.A_proj + m.drho_g * m.V ^ 2 / (2 * m.A_proj) := by
    rw [puddleEnergy_eq_capillary_length m.γ m.drho_g m.θY m.V m.hγ m.hg m.hθ0 m.hθpi]
    rw [one_sub_cos_eq_two_sin_sq_half]
    have hsq_gd : Real.sqrt (m.γ / m.drho_g) ^ 2 = m.γ / m.drho_g :=
      Real.sq_sqrt (div_nonneg m.hγ.le m.hg.le)
    have hsq_ne : Real.sqrt (m.γ / m.drho_g) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos m.hγ m.hg)).ne'
    have hA_ne : m.A_proj ≠ 0 := m.hA_proj.ne'
    have hV_ne : m.V ≠ 0 := m.hV.ne'
    have hsin_ne : Real.sin (m.θY / 2) ≠ 0 := hsin.ne'
    have hg_ne : m.drho_g ≠ 0 := m.hg.ne'
    have hγ_ne : m.γ ≠ 0 := m.hγ.ne'
    simp only [x, h_inf, puddleThickness]
    field_simp [hsq_ne, hA_ne, hV_ne, hsin_ne, hg_ne, hγ_ne]
    rw [hsq_gd]
    field_simp [hg_ne]
    ring
  have hhalf_le : (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + ε := by
    have h1 : (1 / 2 : ℝ) * (x + x⁻¹) * puddleEnergy m.γ m.drho_g m.θY m.V ≤
        (1 + ε) * puddleEnergy m.γ m.drho_g m.θY m.V := by
      rw [hsum_x]
      linarith [m.h_slicing, m.h_fiber, hup]
    exact le_of_mul_le_mul_right h1 hFpud_pos
  have hx_quad : (x - 1) ^ 2 ≤ 2 * ε * x := by
    have hmul : (1 / 2 : ℝ) * (x + x⁻¹) * (2 * x) ≤ (1 + ε) * (2 * x) :=
      mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hrew : (1 / 2 : ℝ) * (x + x⁻¹) * (2 * x) = x ^ 2 + 1 := by
      field_simp [hx_ne]
    rw [hrew] at hmul
    nlinarith
  exact ⟨hhalf_le, hx_quad⟩

/-- Exact cylindrical sidewall excess ratio `2 π γ R h_∞ / F_pud = C(θ_Y) * Bo^{-3/4}`,
    quantifying `ε = O(Bo^{-3/4})` in Theorem 3B. -/
theorem theorem_3B_cylinder_excess_rate (γ drho_g θY V : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V) :
    let h_inf := puddleThickness γ drho_g θY
    let R := Real.sqrt (V / (Real.pi * h_inf))
    (2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V =
      Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4) := by
  intro h_inf R
  have hsin : 0 < Real.sin (θY / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBo_pos : 0 < bondNumber γ drho_g V := by
    unfold bondNumber; positivity
  have h_inf_pos : 0 < h_inf := by
    unfold h_inf puddleThickness
    have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
    positivity
  have hFpud_pos : 0 < puddleEnergy γ drho_g θY V := by
    rw [puddleEnergy_eq_capillary_length γ drho_g θY V hγ hg hθ0 hθpi]
    have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
    positivity
  -- Compare 4th powers of both positive sides!
  have hL_pos : 0 < (2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V := by
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hV (mul_pos hpi h_inf_pos))
    positivity
  have hR_pos : 0 < Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
      (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4) := by
    have : 0 < Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) hsin)
    have : 0 < (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hBo_pos _
    positivity
  have h4 : ((2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V) ^ 4 =
      (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
        (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 := by
    rw [puddleEnergy_eq_capillary_length γ drho_g θY V hγ hg hθ0 hθpi]
    have hR2 : R ^ 2 = V / (Real.pi * h_inf) := Real.sq_sqrt (by positivity)
    have hsq_gd : Real.sqrt (γ / drho_g) ^ 2 = γ / drho_g := Real.sq_sqrt (by positivity)
    have hsq_c : Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) ^ 2 = 2 * Real.pi / Real.sin (θY / 2) :=
      Real.sq_sqrt (by positivity)
    have hBo4 : ((bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 = (bondNumber γ drho_g V) ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBo_pos.le]
      norm_num
    have hBo3 : (bondNumber γ drho_g V) ^ (-3 : ℝ) = (γ / (drho_g * V ^ ((2 : ℝ) / 3))) ^ 3 := by
      rw [Real.rpow_neg hBo_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← inv_pow]
      unfold bondNumber
      rw [inv_div]
      norm_num
    have hV2 : (V ^ ((2 : ℝ) / 3)) ^ 3 = V ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]
      norm_num
    have hRHS : (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
        (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 =
        (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * V ^ 2)) := by
      calc (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
              (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4
          = (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) ^ 2) ^ 2 *
              ((bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 := by ring
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ / (drho_g * V ^ ((2 : ℝ) / 3))) ^ 3 := by
              rw [hsq_c, hBo4, hBo3]
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * (V ^ ((2 : ℝ) / 3)) ^ 3)) := by
              ring
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * V ^ 2)) := by
              rw [hV2]
    rw [hRHS]
    have hLHS : ((2 * Real.pi * γ * R * h_inf) /
        (2 * γ * Real.sin (θY / 2) * V / Real.sqrt (γ / drho_g))) ^ 4 =
        (2 * Real.pi * γ) ^ 4 * (R ^ 2) ^ 2 * h_inf ^ 4 * (Real.sqrt (γ / drho_g) ^ 2) ^ 2 /
          (2 * γ * Real.sin (θY / 2) * V) ^ 4 := by
      have hsq_ne : Real.sqrt (γ / drho_g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hg)).ne'
      have hden_ne : 2 * γ * Real.sin (θY / 2) * V ≠ 0 := by positivity
      field_simp [hsq_ne, hden_ne]
    rw [hLHS, hR2, hsq_gd]
    have hh2 : h_inf ^ 2 = 4 * (γ / drho_g) * Real.sin (θY / 2) ^ 2 := by
      simp only [h_inf, puddleThickness]
      calc (2 * Real.sqrt (γ / drho_g) * Real.sin (θY / 2)) ^ 2
          = 4 * Real.sqrt (γ / drho_g) ^ 2 * Real.sin (θY / 2) ^ 2 := by ring
        _ = 4 * (γ / drho_g) * Real.sin (θY / 2) ^ 2 := by rw [hsq_gd]
    have h_inf_ne : h_inf ≠ 0 := h_inf_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hg_ne : drho_g ≠ 0 := hg.ne'
    have hV_ne : V ≠ 0 := hV.ne'
    have hsin_ne : Real.sin (θY / 2) ≠ 0 := hsin.ne'
    have hh4 : h_inf ^ 4 = (h_inf ^ 2) ^ 2 := by ring
    have hstep : (2 * Real.pi * γ) ^ 4 * (V / (Real.pi * h_inf)) ^ 2 * h_inf ^ 4 * (γ / drho_g) ^ 2 /
        (2 * γ * Real.sin (θY / 2) * V) ^ 4 =
        (Real.pi ^ 2 * γ ^ 2 * h_inf ^ 2) / (Real.sin (θY / 2) ^ 4 * V ^ 2 * drho_g ^ 2) := by
      field_simp [h_inf_ne, hpi_ne, hγ_ne, hg_ne, hV_ne, hsin_ne]
    rw [hstep, hh2]
    field_simp [hpi_ne, hγ_ne, hg_ne, hV_ne, hsin_ne]
    norm_num
  have h2 : ((2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V) ^ 2 =
      (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
        (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 2 := by
    nlinarith [sq_nonneg (((2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V) ^ 2 -
      (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 2)]
  nlinarith [sq_nonneg ((2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V -
    Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4))]

end CapillaryWetting.Sessile

end
