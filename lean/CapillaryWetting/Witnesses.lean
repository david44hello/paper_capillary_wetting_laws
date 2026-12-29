-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import CapillaryWetting.Proofs.PendantDuality
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory

namespace CapillaryWetting.Witnesses

/-!
# Concrete Non-Vacuous Witnesses for All Input Structures

This module constructs explicit compiled instances of every input structure defined in
`CapillaryWetting.Defs`, certifying that no hypothesis bundle is contradictory or vacuous.
-/

lemma norm_single_vec3 (i : Fin 3) (a : ℝ) :
    ‖(EuclideanSpace.single i a : Vec3)‖ = |a| := by
  have hsq : ‖(EuclideanSpace.single i a : Vec3)‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    fin_cases i <;> simp
  have hnn : 0 ≤ ‖(EuclideanSpace.single i a : Vec3)‖ := norm_nonneg _
  have habs : 0 ≤ |a| := abs_nonneg a
  nlinarith [sq_nonneg (‖(EuclideanSpace.single i a : Vec3)‖ - |a|)]

lemma norm_single_vec2 (i : Fin 2) (a : ℝ) :
    ‖(EuclideanSpace.single i a : Vec2)‖ = |a| := by
  have hsq : ‖(EuclideanSpace.single i a : Vec2)‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    fin_cases i <;> simp
  have hnn : 0 ≤ ‖(EuclideanSpace.single i a : Vec2)‖ := norm_nonneg _
  have habs : 0 ≤ |a| := abs_nonneg a
  nlinarith [sq_nonneg (‖(EuclideanSpace.single i a : Vec2)‖ - |a|)]

lemma vZ_single0 (a : ℝ) : vZ (EuclideanSpace.single (0 : Fin 3) a) = 0 := by
  unfold vZ ez
  rw [EuclideanSpace.inner_single_left]
  simp

lemma vZ_single1 (a : ℝ) : vZ (EuclideanSpace.single (1 : Fin 3) a) = 0 := by
  unfold vZ ez
  rw [EuclideanSpace.inner_single_left]
  simp

lemma vZ_single2 (a : ℝ) : vZ (EuclideanSpace.single (2 : Fin 3) a) = a := by
  unfold vZ ez
  rw [EuclideanSpace.inner_single_left]
  simp

lemma norm_add_single02 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖(EuclideanSpace.single (0 : Fin 3) a + EuclideanSpace.single (2 : Fin 3) b : Vec3)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single (0 : Fin 3) a + EuclideanSpace.single (2 : Fin 3) b : Vec3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, h]
  have hnn : 0 ≤ ‖(EuclideanSpace.single (0 : Fin 3) a + EuclideanSpace.single (2 : Fin 3) b : Vec3)‖ :=
    norm_nonneg _
  nlinarith [sq_nonneg (‖(EuclideanSpace.single (0 : Fin 3) a + EuclideanSpace.single (2 : Fin 3) b : Vec3)‖ - 1)]

/-- 1. Non-vacuous witness for `ContactMaxData` (Theorem 1A: horizontal overhang `ψ_2 = π`,
    `θ_2 = π/2`, `φ_2 = 2π/3 < π`, positive pressure `p_top = 1`). -/
noncomputable def witnessContactMaxData :
    ContactMaxData Set.univ (fun _ => Real.pi / 2) (fun _ => Real.pi) 1 where
  xStar := 0
  hxStar := trivial
  tΓ := EuclideanSpace.single 0 1
  n2 := EuclideanSpace.single 1 1
  ν2 := EuclideanSpace.single 2 (-1)
  ht_unit := by rw [norm_single_vec3]; norm_num
  hn_unit := by rw [norm_single_vec3]; norm_num
  hν_unit := by rw [norm_single_vec3]; norm_num
  ht_n := by rw [EuclideanSpace.inner_single_left]; simp
  ht_ν := by rw [EuclideanSpace.inner_single_left]; simp
  hn_ν := by rw [EuclideanSpace.inner_single_left]; simp
  ht_horiz := vZ_single0 1
  hn_down := by rw [show inner ℝ (EuclideanSpace.single (1 : Fin 3) 1) ez = vZ (EuclideanSpace.single 1 1) from rfl, vZ_single1]
  ψ2 := Real.pi
  hψ2_0 := le_of_lt Real.pi_pos
  hψ2_pi := le_refl _
  hν2_z := by
    rw [show inner ℝ (EuclideanSpace.single (2 : Fin 3) (-1)) ez = vZ (EuclideanSpace.single 2 (-1)) from rfl,
      vZ_single2, Real.cos_pi]
  hψ2_le := le_refl _
  θ2 := Real.pi / 2
  hθ2_0 := by linarith [Real.pi_pos]
  hθ2_le := le_refl _
  φ2 := 2 * Real.pi / 3
  hφ2_0 := by linarith [Real.pi_pos]
  hφ2_le := by linarith [Real.pi_pos]
  hφ2_hopf := fun _ => by linarith [Real.pi_pos]
  h_gibbs := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    have hnn : inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 1 1) = 1 := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hνn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) (EuclideanSpace.single 1 1) = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [hnn, hνn, Real.cos_pi_div_two]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    simp [hcos]

/-- 2. Non-vacuous witness for `OverhangEquilibrium` (Theorem 1A, `p_top = 1 > 0`). -/
noncomputable def witnessOverhangEquilibrium : OverhangEquilibrium where
  SigmaS := Set.univ
  θY_plus := fun _ => Real.pi / 2
  ψ_plus := fun _ => Real.pi
  γ := 1
  p_top := 1
  hγ := by norm_num
  hp_top := by norm_num
  hθ_pos := fun _ _ => by linarith [Real.pi_pos]
  hθ_lt := fun _ _ => by linarith [Real.pi_pos]
  hψ_bounds := fun _ _ => ⟨le_of_lt Real.pi_pos, le_refl _⟩
  hloc := MaxLocationData.contactLine witnessContactMaxData

/-- 3. Non-vacuous witness for `ProjectedForceData` (Theorem 1B, `Δp = 1`, `A_proj = 1`). -/
noncomputable def witnessProjectedForceData : ProjectedForceData where
  γ := 1
  Δp := 1
  μM := Measure.dirac 0
  νE := fun _ => EuclideanSpace.single 2 (-1)
  μΓ := Measure.dirac 0
  tΓ := fun _ => EuclideanSpace.single 0 1
  mM := fun _ => EuclideanSpace.single 2 1
  hγ := by norm_num
  hInt_proj := integrable_dirac (by finiteness)
  hfinΓ := inferInstance
  ht_meas := aestronglyMeasurable_const
  hm_meas := aestronglyMeasurable_const
  ht_unit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec3]; norm_num)
  hm_unit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec3]; norm_num)
  horth := Filter.Eventually.of_forall (fun _ => by rw [EuclideanSpace.inner_single_left]; simp)
  h_force_bal := by
    simp [vZ_single2]

/-- 4. Non-vacuous witness for `CylindricalIntrusion` (Theorem 2A: flat Cassie state on a
    hydrophobic pore `θ_w = θ_b = 3π/4`, `H = 1`, `Δp = 0`). -/
noncomputable def witnessCylindricalIntrusion : CylindricalIntrusion where
  γ := 1
  Δp := 0
  H := 1
  θw := 3 * Real.pi / 4
  θb := 3 * Real.pi / 4
  μD0 := Measure.dirac 0
  h := fun _ => 0
  gradH := fun _ => 0
  mSlice := fun _ => 1
  Ds_h := 0
  wallH := 0
  a_bot_E := 0
  P_ext_E := 1
  vol_E := 0
  hγ := by norm_num
  hΔp := by norm_num
  hH := by norm_num
  hθw := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hθb := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hfin := inferInstance
  hDs := le_refl _
  hh_bounds := Filter.Eventually.of_forall (fun _ => ⟨le_refl _, by norm_num⟩)
  hh_meas := aestronglyMeasurable_const
  hgrad_meas := aestronglyMeasurable_const
  hm_meas := aestronglyMeasurable_const
  hgrad_int := integrable_const _
  hm_int := integrable_const _
  hvol_fubini := by simp
  hm_ge_one := Filter.Eventually.of_forall (fun _ _ => le_refl _)
  hm_nonneg := Filter.Eventually.of_forall (fun _ => by norm_num)
  hgrad_zero_bdry := Filter.Eventually.of_forall (fun _ _ => by simp)
  hfloor_trace := by simp
  hproj_perim := by simp

/-- 5. Non-vacuous witness for `BregmanCalibrationData` (Theorem 2B on `witnessCylindricalIntrusion`). -/
noncomputable def witnessBregmanCalibrationData :
    BregmanCalibrationData witnessCylindricalIntrusion where
  hC := fun _ => 0
  gradHC := fun _ => 0
  d_max := 0
  μBdry := Measure.dirac 0
  hTrace := fun _ => 0
  qnTrace := fun _ => 0
  singPairing := 0
  hθw_strict := by
    show Real.pi / 2 < 3 * Real.pi / 4
    linarith [Real.pi_pos]
  hdmax := by show (0 : ℝ) < 1; norm_num
  hhC_le := Filter.Eventually.of_forall (fun _ => ⟨le_refl _, le_refl _⟩)
  hhC_int := by
    have : IsFiniteMeasure witnessCylindricalIntrusion.μD0 := witnessCylindricalIntrusion.hfin
    exact integrable_const _
  hgradHC_int := by
    have : IsFiniteMeasure witnessCylindricalIntrusion.μD0 := witnessCylindricalIntrusion.hfin
    exact integrable_const _
  hbreg_int := by
    change Integrable _ (Measure.dirac (0 : Vec2))
    exact integrable_dirac (by finiteness)
  hdot_int := by
    show Integrable (fun _ : Vec2 => inner ℝ ((1 / Real.sqrt (1 + ‖(0 : Vec2)‖ ^ 2)) • (0 : Vec2)) ((0 : Vec2) - 0))
      (Measure.dirac (0 : Vec2))
    exact integrable_dirac (by finiteness)
  hfinBdry := inferInstance
  hTrace_nonneg := Filter.Eventually.of_forall (fun _ => le_refl _)
  hTrace_int := integrable_const _
  hwall_eq := by show (0 : ℝ) = ∫ _, (0 : ℝ) ∂Measure.dirac 0; simp
  hqn_int := integrable_const _
  hprod_int := integrable_const _
  hδ_pin := Filter.Eventually.of_forall (fun _ => by
    show 0 ≤ -Real.cos (3 * Real.pi / 4) + 0
    have hcos : Real.cos (3 * Real.pi / 4) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith)
  hdiv_qC := by
    show (∫ _, (0 : ℝ) ∂Measure.dirac 0) = -(0 / 1) * (Measure.dirac (0 : Vec2) Set.univ).toReal
    simp
  hsing_le := le_refl _
  hsing_strict := fun h => absurd h (by show ¬((0 : ℝ) < 0); norm_num)
  h_anzellotti := by
    show -(0 / 1) * (∫ x, ((0 : ℝ) - 0) ∂Measure.dirac 0) =
      (∫ x, ((0 : ℝ) * 0) ∂Measure.dirac 0) -
        (∫ x, inner ℝ ((1 / Real.sqrt (1 + ‖(0 : Vec2)‖ ^ 2)) • (0 : Vec2)) ((0 : Vec2) - 0) ∂Measure.dirac 0) - 0
    simp

/-- Helper unit normal with `ν_z = √(1/3)` (exact zero-gravity hemisphere balance `I_⊥ = 2 I_z`). -/
noncomputable def sessNormal : Vec3 :=
  EuclideanSpace.single 0 (Real.sqrt (2 / 3)) + EuclideanSpace.single 2 (Real.sqrt (1 / 3))

lemma norm_sessNormal : ‖sessNormal‖ = 1 := by
  apply norm_add_single02
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

lemma vZ_sessNormal : vZ sessNormal = Real.sqrt (1 / 3) := by
  unfold sessNormal vZ ez
  rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- 6 & 7. Non-vacuous witness for `HomogeneousSessileDrop` (and `SessileDrop`, Theorems 3A & 3B):
    neutral plate `θ_Y = π/2`, `g = 0`, `p_0 = 2/3`, `V = 1`, `ν_z² = 1/3`, satisfying both
    vertical and horizontal scaling stationarity with `deriv = 0` identically. -/
noncomputable def witnessHomogeneousSessileDrop : HomogeneousSessileDrop where
  γ := 1
  p0 := 2 / 3
  V := 1
  A0 := 1
  W_wet := 0
  Ugrav := 0
  μM := Measure.dirac 0
  νE := fun _ => sessNormal
  hγ := by norm_num
  hV := by norm_num
  hA0 := by norm_num
  hUgrav := by norm_num
  hfin := inferInstance
  hmeas := aestronglyMeasurable_const
  hunit := Filter.Eventually.of_forall (fun _ => norm_sessNormal)
  h_vert_stat := by
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale
      (Measure.dirac (0 : Vec3)) (fun _ => sessNormal) aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => norm_sessNormal))
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * 0)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((2 / 3 : ℝ) * 1)) ((2 / 3 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (sessileGVert 1 (2 / 3) 1 0 0 (Measure.dirac 0) (fun _ => sessNormal))
        (1 * normalPerpSqIntegral (Measure.dirac 0) (fun _ => sessNormal) + 2 * 0 - (2 / 3) * 1) 1 :=
      (h1.add h2).sub h3
    rw [hG.deriv]
    unfold normalPerpSqIntegral
    rw [integral_dirac, vZ_sessNormal, Real.sq_sqrt (by norm_num)]
    norm_num
  θY := Real.pi / 2
  hθ0 := by linarith [Real.pi_pos]
  hθpi := by linarith [Real.pi_pos]
  hW_wet := by rw [Real.cos_pi_div_two]; ring
  h_horiz_stat := by
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaHorizScale
      (Measure.dirac (0 : Vec3)) (fun _ => sessNormal) aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => norm_sessNormal))
    have h1 := hA.const_mul (1 : ℝ)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (1 * Real.cos (Real.pi / 2) * 1))
        (2 * (1 * Real.cos (Real.pi / 2) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 * Real.cos (Real.pi / 2) * 1)
    have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * ((2 / 3 : ℝ) * 1)) (2 * ((2 / 3 : ℝ) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (sessileGHoriz 1 (2 / 3) 1 (Real.pi / 2) 1 0 (Measure.dirac 0) (fun _ => sessNormal))
        (1 * (surfaceArea (Measure.dirac 0) + normalZSqIntegral (Measure.dirac 0) (fun _ => sessNormal)) -
          2 * (1 * Real.cos (Real.pi / 2) * 1) + 2 * 0 - 2 * ((2 / 3 : ℝ) * 1)) 1 :=
      ((h1.sub h2).add h3).sub h4
    rw [hG.deriv]
    unfold surfaceArea normalZSqIntegral
    rw [integral_dirac, integral_dirac, vZ_sessNormal, Real.sq_sqrt (by norm_num), Real.cos_pi_div_two]
    norm_num

/-- Concrete `SessileDrop` witness extracted from `witnessHomogeneousSessileDrop`. -/
noncomputable def witnessSessileDrop : SessileDrop :=
  witnessHomogeneousSessileDrop.toSessileDrop

/-- 8. Non-vacuous witness for `GlobalSessileMinimizer` (Theorem 3B: `γ = Δρ g = 1`, `θ_Y = π/2`,
    large volume `V = 1000`, `A_proj = 1000 / √2`, `F_cap = U_grav = 1000 / √2 + 1`). -/
noncomputable def witnessGlobalSessileMinimizer : GlobalSessileMinimizer where
  γ := 1
  drho_g := 1
  θY := Real.pi / 2
  V := 1000
  Fcap_val := 1000 / Real.sqrt 2 + 1
  Ugrav_val := 1000 / Real.sqrt 2 + 1
  A_proj := 1000 / Real.sqrt 2
  F_cap_trial := 2000
  hγ := by norm_num
  hg := by norm_num
  hθ0 := by linarith [Real.pi_pos]
  hθpi := by linarith [Real.pi_pos]
  hV := by norm_num
  hA_proj := by positivity
  hUgrav := by positivity
  h_winterbottom := by
    have hrt2_lt : Real.sqrt 2 < 1.5 := by
      have hsq : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 < Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
        _ = 1.5 := Real.sqrt_sq (by norm_num)
    have hpi_lt : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hwb_lt : winterbottomConst (Real.pi / 2) < 4 := by
      unfold winterbottomConst
      rw [Real.cos_pi_div_two]
      have harg : 9 * Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3) < (4 : ℝ) ^ 3 := by nlinarith
      have harg_nn : 0 ≤ 9 * Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3) := by positivity
      calc (9 * Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3)) ^ ((1 : ℝ) / 3)
          < ((4 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            apply Real.rpow_lt_rpow harg_nn (by norm_num at harg ⊢; linarith) (by norm_num)
        _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hVpow : (1000 : ℝ) ^ ((2 : ℝ) / 3) = 100 := by
      have h1 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hVpow]
    have hfrac : (600 : ℝ) < 1000 / Real.sqrt 2 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      nlinarith
    nlinarith
  h_slicing := by rw [Real.cos_pi_div_two]; linarith
  h_fiber := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hcalc : 1 * (1000 : ℝ) ^ 2 / (2 * (1000 / Real.sqrt 2)) = 1000 / Real.sqrt 2 := by
      field_simp [hne]
      nlinarith [hsq2]
    linarith
  h_le_cap := by
    have hgt : (1.4 : ℝ) < Real.sqrt 2 := by
      have hsq : (1.4 : ℝ) ^ 2 < 2 := by norm_num
      calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) hsq
    have hfrac : 1000 / Real.sqrt 2 < 800 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      nlinarith
    linarith
  h_le_cyl := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hpe : puddleEnergy 1 1 (Real.pi / 2) 1000 = 1000 / Real.sqrt 2 + 1000 / Real.sqrt 2 := by
      unfold puddleEnergy
      rw [Real.cos_pi_div_two]
      have h1 : 2 * (1 : ℝ) * 1 * (1 - 0) = 2 := by norm_num
      rw [h1]
      field_simp [hne]
      nlinarith [hsq2]
    have hpt : puddleThickness 1 1 (Real.pi / 2) = Real.sqrt 2 := by
      unfold puddleThickness
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      simp
      ring
    rw [hpe, hpt]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1000 / (Real.pi * Real.sqrt 2)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      rw [one_le_div (by positivity)]
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hrt : Real.sqrt 2 < 2 := by
        calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hrt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hrt_gt1 : 1 < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hprod : (6 : ℝ) ≤ 2 * Real.pi * 1 * Real.sqrt (1000 / (Real.pi * Real.sqrt 2)) * Real.sqrt 2 := by
      have h2pi : (6 : ℝ) < 2 * Real.pi := by linarith
      have h12 : (1 : ℝ) ≤ Real.sqrt (1000 / (Real.pi * Real.sqrt 2)) * Real.sqrt 2 := by nlinarith
      nlinarith
    linarith

/-- Helper pendant normal with `ν_z = -1/2` (`1 - ν_z² = 3/4`). -/
noncomputable def pendNormal : Vec3 :=
  EuclideanSpace.single 0 (Real.sqrt (3 / 4)) + EuclideanSpace.single 2 (-1 / 2)

lemma norm_pendNormal : ‖pendNormal‖ = 1 := by
  apply norm_add_single02
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

lemma vZ_pendNormal : vZ pendNormal = -1 / 2 := by
  unfold pendNormal vZ ez
  rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- 9. Non-vacuous witness for `PendantDrop` (Theorem 4A: zero-gravity pressure-stable pendant drop
    with `p_0 = 3/4 > 0`, `A_0 = 1/2`, `Q = 1/2 > 0`). -/
noncomputable def witnessPendantDrop : PendantDrop where
  γ := 1
  drho_g := 0
  p0 := 3 / 4
  V := 1
  A0 := 1 / 2
  P0 := 2
  W_wet := 0
  hBar := 1 / 4
  S_Gamma := 3 / 8
  μM := Measure.dirac (EuclideanSpace.single 2 (-1))
  νE := fun _ => pendNormal
  A_M_sq := fun _ => 1 / 2
  hγ := by norm_num
  hg := by norm_num
  hV := by norm_num
  hA0 := by norm_num
  hP0 := by norm_num
  hhBar := by norm_num
  hM_pos := by unfold surfaceArea; simp
  hS_le := by norm_num
  hfin := inferInstance
  hmeas := aestronglyMeasurable_const
  hunit := Filter.Eventually.of_forall (fun _ => norm_pendNormal)
  hA_sq_int := integrable_dirac (by finiteness)
  hQ_pos := by
    rw [integral_dirac, vZ_single2]
    norm_num
  h_tate_bal := by norm_num
  h_proj_A0 := by rw [integral_dirac, vZ_pendNormal]; norm_num
  h_div_z2 := by rw [integral_dirac, vZ_pendNormal, vZ_single2]; norm_num
  h_vert_stat := by
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale
      (Measure.dirac (EuclideanSpace.single (2 : Fin 3) (-1))) (fun _ => pendNormal)
      aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => norm_pendNormal))
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * 0)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 * 1 * (1 / 4 : ℝ))) (2 * (0 * 1 * (1 / 4 : ℝ))) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 * 1 * (1 / 4 : ℝ))
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((3 / 4 : ℝ) * 1)) ((3 / 4 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((3 / 4 : ℝ) * 1)
    have hG : HasDerivAt (pendantGVert 1 (3 / 4) 1 0 (0 * 1 * (1 / 4))
        (Measure.dirac (EuclideanSpace.single 2 (-1))) (fun _ => pendNormal))
        (1 * normalPerpSqIntegral (Measure.dirac (EuclideanSpace.single 2 (-1))) (fun _ => pendNormal) -
          2 * (0 * 1 * (1 / 4)) - (3 / 4) * 1) 1 :=
      (h1.sub h2).sub h3
    rw [hG.deriv]
    unfold normalPerpSqIntegral
    rw [integral_dirac, vZ_pendNormal]
    norm_num
  h_jacobi_z := by
    unfold normalPerpSqIntegral
    rw [integral_dirac, integral_dirac, vZ_pendNormal, vZ_single2]
    norm_num

/-- Helper downward-facing hemisphere-balance normal `ν_z = -√(1/3)`. -/
noncomputable def homPendNormal : Vec3 :=
  EuclideanSpace.single 0 (Real.sqrt (2 / 3)) + EuclideanSpace.single 2 (-Real.sqrt (1 / 3))

lemma norm_homPendNormal : ‖homPendNormal‖ = 1 := by
  apply norm_add_single02
  rw [neg_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

lemma vZ_homPendNormal : vZ homPendNormal = -Real.sqrt (1 / 3) := by
  unfold homPendNormal vZ ez
  rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- 10. Non-vacuous witness for `HomogeneousPendantDrop` (Theorem 4B: `θ_Y = π/2`, `g = 0`,
    `p_0 = 2/3`, `V = 1`, `ν_z = -√(1/3)`). -/
noncomputable def witnessHomogeneousPendantDrop : HomogeneousPendantDrop where
  γ := 1
  drho_g := 0
  θY := Real.pi / 2
  p0 := 2 / 3
  V := 1
  A0 := Real.sqrt (1 / 3)
  P0 := (2 / 3) * Real.sqrt (1 / 3)
  Up := 0
  μM := Measure.dirac 0
  νE := fun _ => homPendNormal
  hγ := by norm_num
  hg := by norm_num
  hθ0 := by linarith [Real.pi_pos]
  hθpi := by linarith [Real.pi_pos]
  hV := by norm_num
  hA0 := by positivity
  hP0 := by positivity
  hUp := by norm_num
  hM_pos := by unfold surfaceArea; simp
  hfin := inferInstance
  hmeas := aestronglyMeasurable_const
  hunit := Filter.Eventually.of_forall (fun _ => norm_homPendNormal)
  h_proj_A0 := by rw [integral_dirac, vZ_homPendNormal]; ring
  h_tate_bal := by rw [Real.sin_pi_div_two]; ring
  h_vert_stat := by
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale
      (Measure.dirac (0 : Vec3)) (fun _ => homPendNormal) aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => norm_homPendNormal))
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * (Real.cos (Real.pi / 2) * Real.sqrt (1 / 3)))
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((2 / 3 : ℝ) * 1)) ((2 / 3 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (pendantGVert 1 (2 / 3) 1 (Real.cos (Real.pi / 2) * Real.sqrt (1 / 3)) 0
        (Measure.dirac 0) (fun _ => homPendNormal))
        (1 * normalPerpSqIntegral (Measure.dirac 0) (fun _ => homPendNormal) - 2 * 0 - (2 / 3) * 1) 1 :=
      (h1.sub h2).sub h3
    rw [hG.deriv]
    unfold normalPerpSqIntegral
    rw [integral_dirac, vZ_homPendNormal, neg_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  h_horiz_stat := by
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaHorizScale
      (Measure.dirac (0 : Vec3)) (fun _ => homPendNormal) aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => norm_homPendNormal))
    have h1 := hA.const_mul (1 : ℝ)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (1 * Real.cos (Real.pi / 2) * Real.sqrt (1 / 3)))
        (2 * (1 * Real.cos (Real.pi / 2) * Real.sqrt (1 / 3))) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 * Real.cos (Real.pi / 2) * Real.sqrt (1 / 3))
    have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * ((2 / 3 : ℝ) * 1)) (2 * ((2 / 3 : ℝ) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (pendantGHoriz 1 (2 / 3) 1 (Real.pi / 2) (Real.sqrt (1 / 3)) 0
        (Measure.dirac 0) (fun _ => homPendNormal))
        (1 * (surfaceArea (Measure.dirac 0) + normalZSqIntegral (Measure.dirac 0) (fun _ => homPendNormal)) -
          2 * (1 * Real.cos (Real.pi / 2) * Real.sqrt (1 / 3)) - 2 * 0 - 2 * ((2 / 3 : ℝ) * 1)) 1 :=
      ((h1.sub h2).sub h3).sub h4
    rw [hG.deriv]
    unfold surfaceArea normalZSqIntegral
    rw [integral_dirac, integral_dirac, vZ_homPendNormal, neg_sq, Real.sq_sqrt (by norm_num), Real.cos_pi_div_two]
    norm_num

/-- 11. Non-vacuous witness for `VolumeConstrainedPendant` (Theorem 4C: vertical-wall zero-gravity
    configuration with explicit `z`-derivative squared gradient operator). -/
noncomputable def witnessVolumeConstrainedPendant : VolumeConstrainedPendant where
  γ := 1
  drho_g := 0
  E := {EuclideanSpace.single 2 (-1)}
  μM := Measure.dirac (EuclideanSpace.single 2 (-1))
  νE := fun _ => EuclideanSpace.single 0 1
  A_M_sq := fun _ => 0
  hγ := by norm_num
  hg := by norm_num
  hE_meas := (measurableSet_singleton _).nullMeasurableSet
  hfin := inferInstance
  hz_int := integrable_dirac (by finiteness)
  hz2_int := integrable_dirac (by finiteness)
  hxz_int := integrable_dirac (by finiteness)
  hyz_int := integrable_dirac (by finiteness)
  hz_neg := by rw [integral_dirac, vZ_single2]; norm_num
  hz2_pos := by rw [integral_dirac, vZ_single2]; norm_num
  isAdmissibleH01 := fun _ => True
  gradSq := fun φ x =>
    (deriv (fun t : ℝ => φ (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1) +
      EuclideanSpace.single 2 t)) (x 2)) ^ 2
  hadm_pinch := fun _ => trivial
  hadm_x := fun _ => trivial
  hadm_y := fun _ => trivial
  h_curv_int := fun _ _ => integrable_dirac (by finiteness)
  h_grad_int := fun _ _ => integrable_dirac (by finiteness)
  h_grav_int := fun _ _ => integrable_dirac (by finiteness)
  h_pinch_rhs_int := fun _ => integrable_dirac (by finiteness)
  h_vol_pinch_int := fun _ => by
    unfold IntegrableOn
    rw [Measure.restrict_singleton]
    simp
  h_vol_tilt_int := fun _ _ => by
    unfold IntegrableOn
    rw [Measure.restrict_singleton]
    simp
  h_pinch_grad := fun c => by
    rw [integral_dirac, integral_dirac, vZ_single0, vZ_single2]
    have hfun : (fun t : ℝ =>
        vZ (EuclideanSpace.single (0 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 0) +
            EuclideanSpace.single (1 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 1) +
            EuclideanSpace.single (2 : Fin 3) t) *
          (vZ (EuclideanSpace.single (0 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 0) +
            EuclideanSpace.single (1 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 1) +
            EuclideanSpace.single (2 : Fin 3) t) - c)) =
        fun t : ℝ => t * (t - c) := by
      ext t
      have hv : vZ (EuclideanSpace.single (0 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 0) +
          EuclideanSpace.single (1 : Fin 3) ((EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 1) +
          EuclideanSpace.single (2 : Fin 3) t) = t := by
        unfold vZ ez
        rw [inner_add_left, inner_add_left, EuclideanSpace.inner_single_left,
          EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      rw [hv]
    rw [hfun]
    have hder : HasDerivAt (fun t : ℝ => t * (t - c)) (2 * (-1 : ℝ) - c) (-1 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 (-1 : ℝ) := hasDerivAt_id (-1)
      have h2 : HasDerivAt (fun t : ℝ => t - c) 1 (-1 : ℝ) := (hasDerivAt_id (-1)).sub_const c
      have hm := h1.mul h2
      convert hm using 1
      ring
    have hx2 : (EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) 2 = -1 := by simp
    rw [hx2, hder.deriv]
    ring
  h_div_pinch := fun c => by
    rw [integral_dirac, vZ_single0]
    simp [Measure.restrict_singleton]
  h_div_tilt := fun xBar yBar => by
    rw [integral_dirac, integral_dirac, vZ_single0]
    simp [Measure.restrict_singleton]
  h_stab := fun φ _ _ => by
    rw [integral_dirac, integral_dirac, integral_dirac, vZ_single0]
    simp [sq_nonneg]

/-- 12. Non-vacuous witness for `CapillaryBridge` (Theorem 5A: exact zero-gravity vertical cylinder
    of radius `R = 1/π`, height `H = 1`, `V = 1/π`, `|M| = 2`, `p_0 = π`, `F_top = F_bot = 1`). -/
noncomputable def witnessCapillaryBridge : CapillaryBridge where
  γ := 1
  drho_g := 0
  p0 := Real.pi
  H := 1
  V := 1 / Real.pi
  zBar := 1 / 2
  B0 := 0
  BH := 0
  F_top := 1
  F_bot := 1
  μM := Measure.dirac 0 + Measure.dirac 0
  νE := fun _ => EuclideanSpace.single 0 1
  hγ := by norm_num
  hg := by norm_num
  hH := by norm_num
  hV := div_pos (by norm_num) Real.pi_pos
  hfin := inferInstance
  hmeas := aestronglyMeasurable_const
  hunit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec3]; norm_num)
  h_bal := by ring
  h_vert_virial := by
    unfold normalPerpSqIntegral
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, vZ_single0]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  h_horiz_virial := by
    unfold surfaceArea normalZSqIntegral
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac, vZ_single0]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring

/-- 13. Non-vacuous witness for `BridgeDirichletStability` (Theorem 5B, Eq. (29)):
    realizes the pinned Rayleigh--Plateau cylinder limit `R = 1`, `H = 2 π`, `γ = 1`, `p_0 = 1`,
    `κ_1 = 1`, `κ_2 = 0`, `λ_1 = 1/4`, `λ_2 = 1 = p_0² / γ²` with exact equality. -/
noncomputable def witnessBridgeDirichletStability : BridgeDirichletStability where
  γ := 1
  p0 := 1
  Mset := {(0 : Vec3), EuclideanSpace.single 2 1}
  μM := Measure.dirac (0 : Vec3) + Measure.dirac (EuclideanSpace.single 2 1)
  κ1 := fun _ => 1
  κ2 := fun _ => 0
  lam1 := 1 / 4
  lam2 := 1
  u1 := fun _ => 1 / Real.sqrt 2
  u2 := fun x => if x = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
  hγ := by norm_num
  hfin := inferInstance
  hM_pos := by
    unfold surfaceArea
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    norm_num
  hM_ne := ⟨0, Set.mem_insert _ _⟩
  hM_supp := by
    have hmeas : MeasurableSet ({(0 : Vec3), EuclideanSpace.single 2 1} : Set Vec3) :=
      (measurableSet_singleton _).insert _
    rw [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · exact (ae_dirac_iff hmeas).mpr (Set.mem_insert _ _)
    · exact (ae_dirac_iff hmeas).mpr (Set.mem_insert_of_mem _ rfl)
  hYL := fun _ _ => by norm_num
  hlam_le := by norm_num
  hu1_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu2_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_l2_int := fun _ _ => (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_curv_int := fun _ _ => (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_l2_norm := fun c1 c2 => by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := by
      intro h
      have h2 := congrArg (fun v : Vec3 => v 2) h
      simp at h2
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    simp only [↓reduceIte, hne]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hrt]
    nlinarith [hsq2]
  h_dir_stab := fun c1 c2 hmean => by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := by
      intro h
      have h2 := congrArg (fun v : Vec3 => v 2) h
      simp at h2
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac] at hmean ⊢
    simp only [↓reduceIte, hne] at hmean ⊢
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc1 : c1 = 0 := by
      have h1 : c1 * (2 / Real.sqrt 2) = 0 := by
        calc c1 * (2 / Real.sqrt 2)
            = c1 * (1 / Real.sqrt 2) + c2 * (1 / Real.sqrt 2) +
                (c1 * (1 / Real.sqrt 2) + c2 * -(1 / Real.sqrt 2)) := by ring
          _ = 0 := hmean
      have hpos : (2 : ℝ) / Real.sqrt 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_right hpos
    rw [hc1]
    field_simp [hrt]
    nlinarith [hsq2]

/-- 14. Non-vacuous witness for `BridgeNeumannStability` (Theorem 5B, Eq. (30)):
    realizes the Athanassenas--Vogel neutral-plate cylinder ceiling `H = π`, `R = 1` with exact
    equality on the symmetric two-point slice `{z = π/4, z = 3π/4}`. -/
noncomputable def witnessBridgeNeumannStability : BridgeNeumannStability where
  H := Real.pi
  μM := Measure.dirac (EuclideanSpace.single 2 (Real.pi / 4)) +
    Measure.dirac (EuclideanSpace.single 2 (3 * Real.pi / 4))
  νE := fun _ => EuclideanSpace.single 0 1
  A_M_sq := fun _ => 1
  hH := Real.pi_pos
  hfin := inferInstance
  hM_pos := by
    unfold surfaceArea
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    norm_num
  hcos_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  isAdmissibleNeumann := fun φ => ∃ c : ℝ, φ = fun x => Real.cos (Real.pi * vZ x / Real.pi) - c
  gradSq := fun _ x =>
    (Real.pi / Real.pi) ^ 2 * ((Real.sin (Real.pi * vZ x / Real.pi)) ^ 2 *
      (1 - (vZ (EuclideanSpace.single (0 : Fin 3) 1)) ^ 2))
  hadm_cos := fun c => ⟨c, rfl⟩
  h_curv_int := fun _ =>
    (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_grad_int := fun _ =>
    (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_sin_int :=
    (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_cos_grad := fun _ => by
    rw [integral_const_mul]
  h_neu_stab := fun φ ⟨c, hφ⟩ hmean => by
    subst hφ
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac] at hmean
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp only [vZ_single2, vZ_single0, mul_div_cancel_left₀ _ hpine, div_self hpine] at hmean ⊢
    have hcos3 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
    have hc0 : c = 0 := by linarith [hcos3]
    rw [hc0, hcos3, hsin3, Real.cos_pi_div_four, Real.sin_pi_div_four]
    norm_num

/-- 15. Non-vacuous witness for `PeriodicHomogenizationData` (Theorem 5D, Eq. (32)). -/
noncomputable def witnessPeriodicHomogenizationData : PeriodicHomogenizationData where
  γ := 1
  freeArea := 1
  Ugrav := 0
  cosθ_CB := 0
  μW := Measure.dirac 0
  μBdryW := Measure.dirac 0
  cosθ_Y := fun _ => 0
  wField := fun _ => 0
  nOut := fun _ => EuclideanSpace.single 0 1
  wInf := 1
  hγ := by norm_num
  hwInf := by norm_num
  hfinW := inferInstance
  hfinBdry := inferInstance
  hcos_int := integrable_const _
  hflux_meas := aestronglyMeasurable_const
  hw_bound := Filter.Eventually.of_forall (fun _ => by norm_num)
  hn_unit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec2]; norm_num)
  h_gauss_green := by simp

/-- Summary theorem certifying that all 15 input structures in `CapillaryWetting.Defs` are inhabited. -/
theorem all_input_structures_nonempty :
    Nonempty OverhangEquilibrium ∧
    Nonempty ProjectedForceData ∧
    Nonempty CylindricalIntrusion ∧
    Nonempty (BregmanCalibrationData witnessCylindricalIntrusion) ∧
    Nonempty SessileDrop ∧
    Nonempty HomogeneousSessileDrop ∧
    Nonempty GlobalSessileMinimizer ∧
    Nonempty PendantDrop ∧
    Nonempty HomogeneousPendantDrop ∧
    Nonempty VolumeConstrainedPendant ∧
    Nonempty CapillaryBridge ∧
    Nonempty BridgeDirichletStability ∧
    Nonempty BridgeNeumannStability ∧
    Nonempty PeriodicHomogenizationData :=
  ⟨⟨witnessOverhangEquilibrium⟩, ⟨witnessProjectedForceData⟩, ⟨witnessCylindricalIntrusion⟩,
   ⟨witnessBregmanCalibrationData⟩, ⟨witnessSessileDrop⟩, ⟨witnessHomogeneousSessileDrop⟩,
   ⟨witnessGlobalSessileMinimizer⟩, ⟨witnessPendantDrop⟩, ⟨witnessHomogeneousPendantDrop⟩,
   ⟨witnessVolumeConstrainedPendant⟩, ⟨witnessCapillaryBridge⟩,
   ⟨witnessBridgeDirichletStability⟩, ⟨witnessBridgeNeumannStability⟩,
   ⟨witnessPeriodicHomogenizationData⟩⟩

end CapillaryWetting.Witnesses

end
