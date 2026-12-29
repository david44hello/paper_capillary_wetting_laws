-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import CapillaryWetting.Proofs.PendantDuality
public import CapillaryWetting.Proofs.BridgePinning
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory

namespace CapillaryWetting.Witnesses

/-!
# Concrete Non-Vacuous Witnesses for All Input Structures

This module constructs explicit compiled instances of every input structure defined in
`CapillaryWetting.Defs`, certifying that no hypothesis bundle is contradictory or vacuous.
-/

lemma continuous_coord2 (i : Fin 2) : Continuous (fun x : Vec2 => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

lemma continuous_coord3 (i : Fin 3) : Continuous (fun x : Vec3 => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

lemma continuous_vZ : Continuous (fun x : Vec3 => vZ x) :=
  continuous_inner.comp (continuous_id.prodMk continuous_const)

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

/-- Unit-area 2D disk `W_unit = {xy : ℝ² | x² + y² < (1/√π)²}` (`|W_unit| = 1`). -/
noncomputable def unitDisk2D : Set Vec2 :=
  {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < (1 / Real.sqrt Real.pi) ^ 2}

/-- Unit-volume 3D cylinder `W_unit × (a, b)`. -/
noncomputable def unitCyl3D (a b : ℝ) : Set Vec3 :=
  {x : Vec3 | x 0 ^ 2 + x 1 ^ 2 < (1 / Real.sqrt Real.pi) ^ 2 ∧ a < x 2 ∧ x 2 < b}

lemma measurableSet_unitDisk2D : MeasurableSet unitDisk2D := by
  unfold unitDisk2D
  have hc : Continuous (fun xy : Vec2 => xy 0 ^ 2 + xy 1 ^ 2) :=
    ((continuous_coord2 0).pow 2).add ((continuous_coord2 1).pow 2)
  exact measurableSet_lt hc.measurable measurable_const

lemma measurableSet_unitCyl3D (a b : ℝ) : MeasurableSet (unitCyl3D a b) := by
  unfold unitCyl3D
  have hc : Continuous (fun x : Vec3 => x 0 ^ 2 + x 1 ^ 2) :=
    ((continuous_coord3 0).pow 2).add ((continuous_coord3 1).pow 2)
  exact (measurableSet_lt hc.measurable measurable_const).inter
    ((measurableSet_lt measurable_const (continuous_coord3 2).measurable).inter
      (measurableSet_lt (continuous_coord3 2).measurable measurable_const))

lemma volume_unitDisk2D : volume unitDisk2D = 1 := by
  unfold unitDisk2D
  rw [CapillaryWetting.Sessile.volume_disk2D (1 / Real.sqrt Real.pi) (by positivity)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (1 / Real.sqrt Real.pi) ^ 2 = 1 / Real.pi := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpi)]
  rw [hsq, mul_one_div_cancel (ne_of_gt hpi)]
  simp

lemma volume_unitDisk2D_toReal : (volume unitDisk2D).toReal = 1 := by
  rw [volume_unitDisk2D]; simp

lemma unitCyl3D_preimage (a b : ℝ) :
    CapillaryWetting.Sessile.vec3Split ⁻¹' (unitDisk2D ×ˢ Set.Ioo a b) = unitCyl3D a b := by
  ext x
  simp [unitDisk2D, unitCyl3D, CapillaryWetting.Sessile.vec3Split_apply]

lemma volume_unitCyl3D (a b : ℝ) :
    volume (unitCyl3D a b) = ENNReal.ofReal (b - a) := by
  rw [← unitCyl3D_preimage]
  rw [CapillaryWetting.Sessile.volume_preserving_vec3Split.measure_preimage
    (measurableSet_unitDisk2D.prod measurableSet_Ioo).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitDisk2D, one_mul, Real.volume_Ioo]

lemma volume_unitCyl3D_ne_top (a b : ℝ) : volume (unitCyl3D a b) ≠ ⊤ := by
  rw [volume_unitCyl3D a b]
  exact ENNReal.ofReal_ne_top

lemma volume_unitCyl3D_toReal (a b : ℝ) (hab : a ≤ b) : (volume (unitCyl3D a b)).toReal = b - a := by
  rw [volume_unitCyl3D a b, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Fundamental 3D vertical divergence identity on any cylinder `unitCyl3D a b` (`a < b`):
    `∫_{unitCyl3D a b} ∂_z g dV = ∫_{unitDisk2D} (g(xy, b) - g(xy, a)) dxy`. -/
lemma unitCyl3D_vert_ftc {a b : ℝ} (hab : a < b) (g dg_dz : Vec3 → ℝ)
    (hderiv : ∀ x : Vec3,
      HasDerivAt (fun z => g (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dg_dz x) (vZ x))
    (hint : IntegrableOn dg_dz (unitCyl3D a b) volume) :
    (∫ x in unitCyl3D a b, dg_dz x) =
      ∫ xy in unitDisk2D, (g (vec3Pack xy b) - g (vec3Pack xy a)) := by
  let e := CapillaryWetting.Sessile.vec3Split
  have hmp := CapillaryWetting.Sessile.volume_preserving_vec3Split
  have hpre : e ⁻¹' (unitDisk2D ×ˢ Set.Ioo a b) = unitCyl3D a b := unitCyl3D_preimage a b
  have hinv_comp : ∀ x : Vec3, dg_dz (vec3Pack (e x).1 (e x).2) = dg_dz x := fun x => by
    have h1 : vec3Pack (e x).1 (e x).2 = e.symm (e x) :=
      (CapillaryWetting.Sessile.vec3Split_symm_apply (e x)).symm
    rw [h1, e.symm_apply_apply]
  have hint_prod : IntegrableOn (fun p : Vec2 × ℝ => dg_dz (vec3Pack p.1 p.2))
      (unitDisk2D ×ˢ Set.Ioo a b) volume := by
    have hcomp : IntegrableOn ((fun p : Vec2 × ℝ => dg_dz (vec3Pack p.1 p.2)) ∘ e)
        (e ⁻¹' (unitDisk2D ×ˢ Set.Ioo a b)) volume := by
      rw [hpre]
      exact hint.congr_fun (fun x _ => (hinv_comp x).symm) (measurableSet_unitCyl3D a b)
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hcomp
  have hint_eq : (∫ x in unitCyl3D a b, dg_dz x) =
      ∫ p in unitDisk2D ×ˢ Set.Ioo a b, dg_dz (vec3Pack p.1 p.2) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_unitCyl3D a b) (fun x _ => ?_)
    exact (hinv_comp x).symm
  rw [hint_eq, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hae_int : ∀ᵐ xy ∂(volume.restrict unitDisk2D),
      IntegrableOn (fun z => dg_dz (vec3Pack xy z)) (Set.Ioo a b) volume := by
    have h1 : Integrable (fun p : Vec2 × ℝ => dg_dz (vec3Pack p.1 p.2))
        ((volume.restrict unitDisk2D).prod (volume.restrict (Set.Ioo a b))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h1.prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hae_int] with xy hxy_int
  have hxy_ii : IntervalIntegrable (fun z => dg_dz (vec3Pack xy z)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hab)).mpr hxy_int
  have hxy_der : ∀ z ∈ Set.uIcc a b,
      HasDerivAt (fun t => g (vec3Pack xy t)) (dg_dz (vec3Pack xy z)) z := by
    intro z _
    have hd := hderiv (vec3Pack xy z)
    have hxy_eq : (WithLp.toLp 2 ![(vec3Pack xy z) 0, (vec3Pack xy z) 1] : Vec2) = xy := by
      ext i; fin_cases i <;> simp [vec3Pack]
    have hvz : vZ (vec3Pack xy z) = z := by
      rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [vec3Pack]
    rw [hxy_eq, hvz] at hd
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hxy_der hxy_ii
  rw [intervalIntegral.integral_of_le (le_of_lt hab), integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

/-- Bottom-cap surface measure on `unitDisk2D × {z0}` with `|μ| = 1`. -/
noncomputable def flatDiskMeasure (z0 : ℝ) : Measure Vec3 :=
  Measure.map (fun xy : Vec2 => vec3Pack xy z0) (volume.restrict unitDisk2D)

lemma measurable_vec3Pack_const (z0 : ℝ) : Measurable (fun xy : Vec2 => vec3Pack xy z0) := by
  have hcont : Continuous (fun xy : Vec2 => vec3Pack xy z0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_coord2 0
    · exact continuous_coord2 1
    · exact continuous_const
  exact hcont.measurable

lemma isFiniteMeasure_flatDiskMeasure (z0 : ℝ) : IsFiniteMeasure (flatDiskMeasure z0) := by
  constructor
  unfold flatDiskMeasure
  rw [Measure.map_apply (measurable_vec3Pack_const z0) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, volume_unitDisk2D]
  exact ENNReal.one_lt_top

lemma integral_flatDiskMeasure (z0 : ℝ) (f : Vec3 → ℝ)
    (hf : AEStronglyMeasurable f (flatDiskMeasure z0)) :
    (∫ x, f x ∂flatDiskMeasure z0) = ∫ xy in unitDisk2D, f (vec3Pack xy z0) := by
  unfold flatDiskMeasure
  exact integral_map (measurable_vec3Pack_const z0).aemeasurable hf

/-- Universal `PendantDiv3D` holds on `unitCyl3D (-1) 0` for `μM = flatDiskMeasure (-1) + μ_side`
    whenever `νE = -ez` on `unitDisk2D × {-1}` and `vZ (νE x) = 0` a.e. on `μ_side`. -/
lemma pendantDiv3D_unitCyl (μ_side : Measure Vec3) (νE : Vec3 → Vec3)
    (hν_bot : ∀ xy ∈ unitDisk2D, νE (vec3Pack xy (-1)) = -ez)
    (hν_side_zero : ∀ᵐ x ∂μ_side, vZ (νE x) = 0) :
    PendantDiv3D (unitCyl3D (-1) 0) unitDisk2D (flatDiskMeasure (-1) + μ_side) νE := by
  intro g dg_dz hderiv hintM hintW hintE
  have hint_bot : Integrable (fun x => vZ (νE x) * g x) (flatDiskMeasure (-1)) :=
    hintM.left_of_add_measure
  have hint_side : Integrable (fun x => vZ (νE x) * g x) μ_side :=
    hintM.right_of_add_measure
  rw [integral_add_measure hint_bot hint_side]
  have hside0 : (∫ x, vZ (νE x) * g x ∂μ_side) = 0 := by
    have hae : (fun x => vZ (νE x) * g x) =ᵐ[μ_side] fun _ => (0 : ℝ) := by
      filter_upwards [hν_side_zero] with x hx
      simp [hx]
    rw [integral_congr_ae hae, integral_zero]
  rw [hside0, add_zero]
  rw [integral_flatDiskMeasure (-1) _ hint_bot.aestronglyMeasurable]
  have hbot_eq : (∫ xy in unitDisk2D, vZ (νE (vec3Pack xy (-1))) * g (vec3Pack xy (-1))) =
      -∫ xy in unitDisk2D, g (vec3Pack xy (-1)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_unitDisk2D (fun xy hxy => ?_)
    rw [hν_bot xy hxy]
    have hvz_neg : vZ (-ez) = -1 := by
      unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
    rw [hvz_neg]; ring
  have hint_gbot : IntegrableOn (fun xy => g (vec3Pack xy (-1))) unitDisk2D volume := by
    have hcomp : Integrable (fun xy => vZ (νE (vec3Pack xy (-1))) * g (vec3Pack xy (-1)))
        (volume.restrict unitDisk2D) :=
      (integrable_map_measure hint_bot.aestronglyMeasurable
        (measurable_vec3Pack_const (-1)).aemeasurable).mp hint_bot
    have hneg : Integrable (fun xy => -(vZ (νE (vec3Pack xy (-1))) * g (vec3Pack xy (-1))))
        (volume.restrict unitDisk2D) := hcomp.neg
    refine hneg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_unitDisk2D] with xy hxy
    rw [hν_bot xy hxy]
    have hvz_neg : vZ (-ez) = -1 := by
      unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
    rw [hvz_neg]; ring
  rw [hbot_eq, unitCyl3D_vert_ftc (by norm_num : (-1 : ℝ) < 0) g dg_dz hderiv hintE,
    integral_sub hintW hint_gbot]
  ring

/-- 1. Non-vacuous witness for `ContactMaxData` (Theorem 1A). -/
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
  H_M := fun _ => 1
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
  hYL := Filter.Eventually.of_forall (fun _ => by norm_num)
  h_surf_div_ez := by simp [vZ_single2]

/-- 4. Non-vacuous witness for `CylindricalIntrusion` (Theorem 2A). -/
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

/-- 5. Non-vacuous witness for `BregmanCalibrationData` (Theorem 2B). -/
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

/-- 6 & 7. Non-vacuous witness for `HomogeneousSessileDrop` (and `SessileDrop`, Theorems 3A & 3B)
    on the actual 3D unit-volume cylinder `unitCyl3D 0 1 ⊂ {z > 0}` and unit-area disk `unitDisk2D`. -/
noncomputable def witnessHomogeneousSessileDrop : HomogeneousSessileDrop where
  γ := 1
  drho_g := 0
  p0 := 2 / 3
  W_wet := 0
  E := unitCyl3D 0 1
  μM := Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))
  νE := fun _ => sessNormal
  hγ := by norm_num
  hg := by norm_num
  hE_meas := measurableSet_unitCyl3D 0 1
  hE_pos := fun x hx => by
    show 0 < vZ x
    rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact hx.2.1
  hE_fin := volume_unitCyl3D_ne_top 0 1
  hV_pos := by rw [volume_unitCyl3D_toReal 0 1 (by norm_num)]; norm_num
  hz_int := by
    have hE_fin : volume (unitCyl3D 0 1) < ⊤ := (volume_unitCyl3D_ne_top 0 1).lt_top
    have : IsFiniteMeasure (volume.restrict (unitCyl3D 0 1)) := ⟨by simpa using hE_fin⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) continuous_vZ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCyl3D 0 1)] with x hx
    rw [CapillaryWetting.Sessile.vZ_eq_apply, Real.norm_eq_abs, abs_of_pos hx.2.1]
    exact le_of_lt hx.2.2
  hfin := inferInstance
  hmeas := aestronglyMeasurable_const
  hunit := Filter.Eventually.of_forall (fun _ => norm_sessNormal)
  h_vert_stat := by
    have heq : sessileGVertReal 1 0 (2 / 3) 0 (unitCyl3D 0 1)
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal) =ᶠ[nhds 1]
      sessileGVert 1 (2 / 3) 1 0 0
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [CapillaryWetting.Sessile.sessileGVertReal_eq_sessileGVert _ _ _ _ _
        (measurableSet_unitCyl3D 0 1) _ _ lam hlam,
        volume_unitCyl3D_toReal 0 1 (by norm_num), zero_mul]
      norm_num
    rw [heq.deriv_eq]
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale
      (Measure.dirac (EuclideanSpace.single (0 : Fin 3) (Real.sqrt (3 / 2)))) (fun _ => sessNormal)
      aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => norm_sessNormal))
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * 0)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((2 / 3 : ℝ) * 1)) ((2 / 3 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (sessileGVert 1 (2 / 3) 1 0 0
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal))
        (1 * normalPerpSqIntegral (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2))))
          (fun _ => sessNormal) + 2 * 0 - (2 / 3) * 1) 1 :=
      (h1.add h2).sub h3
    rw [hG.deriv]
    unfold normalPerpSqIntegral
    rw [integral_dirac, vZ_sessNormal, Real.sq_sqrt (by norm_num)]
    norm_num
  θY := Real.pi / 2
  W := unitDisk2D
  hθ0 := by linarith [Real.pi_pos]
  hθpi := by linarith [Real.pi_pos]
  hW_meas := measurableSet_unitDisk2D
  hW_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
  hW_wet := by rw [Real.cos_pi_div_two]; ring
  h_horiz_stat := by
    have heq : sessileGHorizReal 1 0 (2 / 3) (Real.pi / 2) (unitCyl3D 0 1) unitDisk2D
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal) =ᶠ[nhds 1]
      sessileGHoriz 1 (2 / 3) 1 (Real.pi / 2) 1 0
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [CapillaryWetting.Sessile.sessileGHorizReal_eq_sessileGHoriz _ _ _ _ _
        (measurableSet_unitCyl3D 0 1) _ _ _ lam hlam,
        volume_unitCyl3D_toReal 0 1 (by norm_num), volume_unitDisk2D_toReal, zero_mul]
      norm_num
    rw [heq.deriv_eq]
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaHorizScale
      (Measure.dirac (EuclideanSpace.single (0 : Fin 3) (Real.sqrt (3 / 2)))) (fun _ => sessNormal)
      aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => norm_sessNormal))
    have h1 := hA.const_mul (1 : ℝ)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (1 * Real.cos (Real.pi / 2) * 1))
        (2 * (1 * Real.cos (Real.pi / 2) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 * Real.cos (Real.pi / 2) * 1)
    have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * ((2 / 3 : ℝ) * 1)) (2 * ((2 / 3 : ℝ) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((2 / 3 : ℝ) * 1)
    have hG : HasDerivAt (sessileGHoriz 1 (2 / 3) 1 (Real.pi / 2) 1 0
        (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) (fun _ => sessNormal))
        (1 * (surfaceArea (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2)))) +
            normalZSqIntegral (Measure.dirac (EuclideanSpace.single 0 (Real.sqrt (3 / 2))))
              (fun _ => sessNormal)) -
          2 * (1 * Real.cos (Real.pi / 2) * 1) + 2 * 0 - 2 * ((2 / 3) * 1)) 1 :=
      ((h1.sub h2).add h3).sub h4
    rw [hG.deriv]
    unfold surfaceArea normalZSqIntegral
    rw [integral_dirac, integral_dirac, vZ_sessNormal, Real.sq_sqrt (by norm_num), Real.cos_pi_div_two]
    norm_num
  h_div_x := by
    rw [volume_unitCyl3D_toReal 0 1 (by norm_num), integral_dirac]
    have hx0 : (EuclideanSpace.single (0 : Fin 3) (Real.sqrt (3 / 2))) 0 = Real.sqrt (3 / 2) := by simp
    have hν0 : sessNormal 0 = Real.sqrt (2 / 3) := by unfold sessNormal; simp
    rw [hx0, hν0, ← Real.sqrt_mul (by norm_num)]
    norm_num

/-- Concrete `SessileDrop` witness extracted from `witnessHomogeneousSessileDrop`. -/
noncomputable def witnessSessileDrop : SessileDrop :=
  witnessHomogeneousSessileDrop.toSessileDrop

/-- 8. Non-vacuous witness for `GlobalSessileMinimizer` (Theorem 3B: constructed 3D puddle
    cylinder `cylinderSet R h_inf` at `γ = Δρ g = 1`, `θ_Y = π/2`, `V = 10^6`). -/
noncomputable def witnessGlobalSessileMinimizer : GlobalSessileMinimizer := by
  let V : ℝ := 1000000
  let h_inf : ℝ := puddleThickness 1 1 (Real.pi / 2)
  let R : ℝ := Real.sqrt (V / (Real.pi * h_inf))
  have hh_eq : h_inf = Real.sqrt 2 := by
    show puddleThickness 1 1 (Real.pi / 2) = Real.sqrt 2
    unfold puddleThickness
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    simp; ring
  have hh_pos : 0 < h_inf := by rw [hh_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = V / (Real.pi * h_inf) := Real.sq_sqrt (by positivity)
  let E : Set Vec3 := cylinderSet R h_inf
  let W : Set Vec2 := {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < R ^ 2}
  let areaVal : ℝ := Real.pi * R ^ 2 + 2 * Real.pi * R * h_inf
  have harea_pos : 0 < areaVal := by positivity
  let μM : Measure Vec3 := ENNReal.ofReal areaVal • Measure.dirac 0
  have hE_meas : MeasurableSet E := by
    unfold E cylinderSet
    have hc : Continuous (fun x : Vec3 => x 0 ^ 2 + x 1 ^ 2) :=
      ((continuous_coord3 0).pow 2).add ((continuous_coord3 1).pow 2)
    exact (measurableSet_lt hc.measurable measurable_const).inter
      ((measurableSet_lt measurable_const (continuous_coord3 2).measurable).inter
        (measurableSet_lt (continuous_coord3 2).measurable measurable_const))
  have hW_meas : MeasurableSet W := by
    unfold W
    have hc : Continuous (fun xy : Vec2 => xy 0 ^ 2 + xy 1 ^ 2) :=
      ((continuous_coord2 0).pow 2).add ((continuous_coord2 1).pow 2)
    exact measurableSet_lt hc.measurable measurable_const
  have hvol_cyl := CapillaryWetting.Sessile.cylinderSet_volume_and_gravity R h_inf hR_pos hh_pos
  have hvolE_eq : (volume E).toReal = V := by
    rw [hvol_cyl.1, hR_sq]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hhne : h_inf ≠ 0 := ne_of_gt hh_pos
    field_simp [hpi, hhne]
  have hE_pre : CapillaryWetting.Sessile.vec3Split ⁻¹' (W ×ˢ Set.Ioo 0 h_inf) = E := by
    ext x; simp [E, W, cylinderSet, CapillaryWetting.Sessile.vec3Split_apply]
  have hE_fin : volume E ≠ ⊤ := by
    rw [← hE_pre, CapillaryWetting.Sessile.volume_preserving_vec3Split.measure_preimage
      (hW_meas.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod,
      CapillaryWetting.Sessile.volume_disk2D R (le_of_lt hR_pos), Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS_eq : projectedSupport E = W := by
    ext xy
    simp only [projectedSupport, Set.mem_ofPred_eq, fiberHeight]
    by_cases hxy : xy ∈ W
    · have hfib : {z : ℝ | vec3Pack xy z ∈ E} = Set.Ioo 0 h_inf := by
        ext z; simp [E, cylinderSet, vec3Pack, show xy 0 ^ 2 + xy 1 ^ 2 < R ^ 2 from hxy]
      rw [hfib, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (le_of_lt hh_pos)]
      exact iff_of_true hh_pos hxy
    · have hfib : {z : ℝ | vec3Pack xy z ∈ E} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem; exact hxy hmem.1
      rw [hfib, measure_empty, ENNReal.toReal_zero]
      exact iff_of_false (lt_irrefl 0) hxy
  have hW_fin : volume W ≠ ⊤ := by
    rw [CapillaryWetting.Sessile.volume_disk2D R (le_of_lt hR_pos)]
    exact ENNReal.ofReal_ne_top
  have hsurf : surfaceArea μM = areaVal := by
    unfold surfaceArea μM
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (le_of_lt harea_pos), smul_eq_mul, mul_one]
  have hFcap : Fcap 1 μM (Real.cos (Real.pi / 2) * (volume W).toReal) = areaVal := by
    unfold Fcap; rw [hsurf, Real.cos_pi_div_two]; ring
  refine
    { γ := 1, drho_g := 1, θY := Real.pi / 2, E := E, W := W, μM := μM, νE := fun _ => ez
      hγ := by norm_num
      hg := by norm_num
      hθ0 := by linarith [Real.pi_pos]
      hθpi := by linarith [Real.pi_pos]
      hE_meas := hE_meas
      hE_pos := fun x hx => by
        show 0 < vZ x
        rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact hx.2.1
      hE_bdd := ⟨h_inf, fun x hx => by rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact le_of_lt hx.2.2⟩
      hE_fin := hE_fin
      hV_pos := by rw [hvolE_eq]; norm_num [V]
      hz_int := by
        have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE_fin.lt_top⟩
        refine Integrable.mono' (integrable_const h_inf) continuous_vZ.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hE_meas] with x hx
        rw [CapillaryWetting.Sessile.vZ_eq_apply, Real.norm_eq_abs, abs_of_pos hx.2.1]
        exact le_of_lt hx.2.2
      hS_fin := by rw [hS_eq]; exact hW_fin
      hW_meas := hW_meas
      hW_sub := by rw [hS_eq]
      hW_trace := fun xy hxy => by
        have hfib : {z : ℝ | vec3Pack xy z ∈ E} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hmem; exact hxy hmem.1
        rw [hfib, closure_empty]; simp
      hfin := by
        constructor
        show (ENNReal.ofReal areaVal • Measure.dirac (0 : Vec3)) Set.univ < ⊤
        simp [ENNReal.ofReal_lt_top]
      hmeas := aestronglyMeasurable_const
      hunit := Filter.Eventually.of_forall (fun _ => by unfold ez; rw [norm_single_vec3]; norm_num)
      h_winterbottom := ?_
      h_proj_coarea := ?_
      h_le_cap := ?_
      h_le_cyl := ?_ }
  · -- h_winterbottom
    rw [hvolE_eq, hFcap]
    have hpi_lt : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hwb_lt : winterbottomConst (Real.pi / 2) < 4 := by
      unfold winterbottomConst; rw [Real.cos_pi_div_two]
      have harg : 9 * Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3) < (4 : ℝ) ^ 3 := by nlinarith
      calc (9 * Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3)) ^ ((1 : ℝ) / 3)
          < ((4 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (by positivity) (by norm_num at harg ⊢; linarith) (by norm_num)
        _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hVpow : V ^ ((2 : ℝ) / 3) = 10000 := by
      have h1 : V = (100 : ℝ) ^ (3 : ℝ) := by norm_num [V]
      rw [h1, ← Real.rpow_mul (by norm_num)]; norm_num
    have hrt2_lt : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hbase : 500000 < Real.pi * R ^ 2 := by
      rw [hR_sq, hh_eq]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hcalc : Real.pi * (V / (Real.pi * Real.sqrt 2)) = V / Real.sqrt 2 := by field_simp [hpi]
      rw [hcalc, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      norm_num [V]; linarith
    rw [hVpow]
    have hside : 0 ≤ 2 * Real.pi * R * h_inf := by positivity
    nlinarith
  · -- h_proj_coarea
    refine ⟨fun _ => (1 : ℝ), ?_, ?_, ?_⟩
    · rw [hS_eq]
      have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hW_fin.lt_top⟩
      exact integrable_const 1
    · intro xy hxy F hF
      rw [hS_eq] at hxy
      have hfib : {z : ℝ | vec3Pack xy z ∈ E} = Set.Ioo 0 h_inf := by
        ext z; simp [E, cylinderSet, vec3Pack, show xy 0 ^ 2 + xy 1 ^ 2 < R ^ 2 from hxy]
      have hfr : frontier (Set.Ioo (0 : ℝ) h_inf) ∩ Set.Ioi (0 : ℝ) ⊆ {h_inf} := by
        intro z hz
        rw [frontier_Ioo hh_pos] at hz
        rcases hz.1 with rfl | rfl
        · exact absurd hz.2 (lt_irrefl 0)
        · rfl
      rw [hfib] at hF
      have hsub : (↑F : Set ℝ) ⊆ ({h_inf} : Set ℝ) := Set.Subset.trans hF hfr
      have hcard : F.card ≤ ({h_inf} : Finset ℝ).card := Finset.card_le_card (by
        intro z hz; simpa using hsub (Finset.mem_coe.mpr hz))
      simpa using (Nat.cast_le (α := ℝ)).mpr hcard
    · rw [hS_eq, setIntegral_const, smul_eq_mul, mul_one,
        show (volume.real W) = (volume W).toReal from rfl,
        CapillaryWetting.Sessile.volume_disk2D R (le_of_lt hR_pos),
        ENNReal.toReal_ofReal (by positivity)]
      have hμ_eval : (∫ _ : Vec3, |vZ ez| ∂μM) = areaVal := by
        have hvz1 : |vZ ez| = 1 := by unfold ez; rw [vZ_single2]; norm_num
        simp only [hvz1]
        exact hsurf
      rw [hμ_eval]
      have hside : 0 ≤ 2 * Real.pi * R * h_inf := by positivity
      linarith
  · -- h_le_cap
    rw [hvolE_eq, hFcap]
    have hcyl_eq : areaVal + 1 * (∫ x in E, vZ x) = cylinderEnergy 1 1 (Real.pi / 2) V := by
      unfold cylinderEnergy
      rw [Real.cos_pi_div_two]
      simp only [areaVal, E, R, h_inf]
      ring
    rw [hcyl_eq]
    have hcyl_up : cylinderEnergy 1 1 (Real.pi / 2) V < 2 * V := by
      rw [(CapillaryWetting.Sessile.cylinderEnergy_eq_puddle_plus_sidewall 1 1 (Real.pi / 2) V
        (by norm_num) (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num [V])).2]
      have hpe : puddleEnergy 1 1 (Real.pi / 2) V = Real.sqrt 2 * V := by
        unfold puddleEnergy; rw [Real.cos_pi_div_two]; ring_nf
      rw [hpe, show puddleThickness 1 1 (Real.pi / 2) = h_inf from rfl, hh_eq]
      have hrt2_lt : Real.sqrt 2 < 1.5 := by
        calc Real.sqrt 2 < Real.sqrt (1.5 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 1.5 := Real.sqrt_sq (by norm_num)
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      have hpi_lt : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hrt2_gt : 1 < Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hR_lt : Real.sqrt (V / (Real.pi * Real.sqrt 2)) < 1000 := by
        calc Real.sqrt (V / (Real.pi * Real.sqrt 2))
            < Real.sqrt (1000 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by
              rw [div_lt_iff₀ (by positivity)]
              have : (1 : ℝ) < Real.pi * Real.sqrt 2 := by nlinarith
              norm_num [V]; nlinarith)
          _ = 1000 := Real.sqrt_sq (by norm_num)
      have h2pi_rt2 : 2 * Real.pi * Real.sqrt 2 < 12 := by nlinarith
      have hside_lt : 2 * Real.pi * 1 * Real.sqrt (V / (Real.pi * Real.sqrt 2)) * Real.sqrt 2 < 12000 := by
        nlinarith [Real.sqrt_nonneg (V / (Real.pi * Real.sqrt 2)), h2pi_rt2]
      norm_num [V] at hside_lt ⊢
      nlinarith
    let Rcap := sphericalCapRadius (Real.pi / 2) V
    have hRcap_cube : Rcap ^ 3 = 3 * V / (2 * Real.pi) := by
      unfold Rcap sphericalCapRadius
      rw [Real.cos_pi_div_two]
      have hbase_nn : 0 ≤ 3 * V / (Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3)) := by positivity
      have h3 : ((3 * V / (Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3))) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
          3 * V / (Real.pi * (2 - 3 * 0 + (0 : ℝ) ^ 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]; norm_num
      rw [h3]; ring
    have hRcap_gt : 64 < Rcap := by
      have hpi_lt : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hcube_gt : (64 : ℝ) ^ 3 < Rcap ^ 3 := by
        rw [hRcap_cube, lt_div_iff₀ (by positivity)]
        norm_num [V]; nlinarith
      by_contra hle; push Not at hle
      have hRnn : 0 ≤ Rcap := Real.rpow_nonneg (by rw [Real.cos_pi_div_two]; positivity) _
      have := pow_le_pow_left₀ hRnn hle 3
      linarith
    have hRcap_pos : 0 < Rcap := by linarith
    have hsub_cap : cylinderSet (Rcap / 2) (Rcap / 2) ⊆ sphericalCapSet Rcap (Real.pi / 2) := by
      intro x hx
      refine ⟨hx.2.1, ?_⟩
      rw [Real.cos_pi_div_two, mul_zero, add_zero]
      have hx2 : x 2 ^ 2 < (Rcap / 2) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
      nlinarith [hx.1, hx2]
    have hcap_meas : MeasurableSet (sphericalCapSet Rcap (Real.pi / 2)) := by
      unfold sphericalCapSet
      have hc : Continuous (fun x : Vec3 => x 0 ^ 2 + x 1 ^ 2 + (x 2 + Rcap * Real.cos (Real.pi / 2)) ^ 2) :=
        (((continuous_coord3 0).pow 2).add ((continuous_coord3 1).pow 2)).add
          (((continuous_coord3 2).add continuous_const).pow 2)
      exact (measurableSet_lt measurable_const (continuous_coord3 2).measurable).inter
        (measurableSet_lt hc.measurable measurable_const)
    have hcap_int : IntegrableOn vZ (sphericalCapSet Rcap (Real.pi / 2)) volume := by
      have hsub_ball : sphericalCapSet Rcap (Real.pi / 2) ⊆ Metric.ball (0 : Vec3) (2 * Rcap) := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖x‖ ^ 2 < Rcap ^ 2 := by
          rw [CapillaryWetting.Sessile.norm_sq_vec3]
          have := hx.2; rw [Real.cos_pi_div_two, mul_zero, add_zero] at this; exact this
        have hn : ‖x‖ < Rcap := by nlinarith [norm_nonneg x]
        linarith
      have hfin_cap : volume (sphericalCapSet Rcap (Real.pi / 2)) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsub_ball) measure_ball_lt_top
      have : IsFiniteMeasure (volume.restrict (sphericalCapSet Rcap (Real.pi / 2))) :=
        ⟨by simpa using hfin_cap⟩
      refine Integrable.mono' (integrable_const Rcap) continuous_vZ.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hcap_meas] with x hx
      rw [CapillaryWetting.Sessile.vZ_eq_apply, Real.norm_eq_abs, abs_of_pos hx.1]
      have := hx.2; rw [Real.cos_pi_div_two, mul_zero, add_zero] at this
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hgrav_ge : (∫ x in cylinderSet (Rcap / 2) (Rcap / 2), vZ x) ≤
        ∫ x in sphericalCapSet Rcap (Real.pi / 2), vZ x := by
      refine setIntegral_mono_set hcap_int ?_ (Filter.Eventually.of_forall hsub_cap)
      filter_upwards [ae_restrict_mem hcap_meas] with x hx
      rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact le_of_lt hx.1
    have hgrav_val := (CapillaryWetting.Sessile.cylinderSet_volume_and_gravity (Rcap / 2) (Rcap / 2)
      (by linarith) (by linarith)).2
    have hgrav_gt : 2 * V ≤ ∫ x in sphericalCapSet Rcap (Real.pi / 2), vZ x := by
      have hcalc : Real.pi * (Rcap / 2) ^ 2 * (Rcap / 2) ^ 2 / 2 = (3 / 64 : ℝ) * Rcap * V := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have h3 : Real.pi * Rcap ^ 3 = (3 / 2 : ℝ) * V := by
          rw [hRcap_cube]; field_simp [hpi]
        calc Real.pi * (Rcap / 2) ^ 2 * (Rcap / 2) ^ 2 / 2
            = (Real.pi * Rcap ^ 3) * Rcap / 32 := by ring
          _ = ((3 / 2 : ℝ) * V) * Rcap / 32 := by rw [h3]
          _ = (3 / 64 : ℝ) * Rcap * V := by ring
      have : 2 * V ≤ (3 / 64 : ℝ) * Rcap * V := by nlinarith [show (0 : ℝ) < V by norm_num [V]]
      linarith [hgrav_ge, hgrav_val, hcalc]
    have hcap_ge : 2 * V ≤ sphericalCapEnergy 1 1 (Real.pi / 2) V := by
      unfold sphericalCapEnergy
      rw [Real.cos_pi_div_two]
      have harea_nn : 0 ≤ 1 * (2 * Real.pi * Rcap ^ 2 * (1 - 0) - 0 * (Real.pi * Rcap ^ 2 * Real.sin (Real.pi / 2) ^ 2)) := by
        ring_nf; positivity
      linarith
    linarith
  · -- h_le_cyl
    rw [hvolE_eq, hFcap]
    unfold cylinderEnergy
    rw [Real.cos_pi_div_two]
    simp only [areaVal, E, R, h_inf]
    linarith

/-- Helper pendant witness normal: `-ez` on `{z = -1}` and `e_0` elsewhere. -/
noncomputable def cylPendNormal (x : Vec3) : Vec3 :=
  if vZ x = -1 then -ez else EuclideanSpace.single 0 1

lemma norm_cylPendNormal (x : Vec3) : ‖cylPendNormal x‖ = 1 := by
  unfold cylPendNormal
  split_ifs
  · rw [norm_neg]; unfold ez; rw [norm_single_vec3]; norm_num
  · rw [norm_single_vec3]; norm_num

lemma vZ_cylPendNormal_eq (x : Vec3) :
    vZ (cylPendNormal x) = if vZ x = -1 then (-1 : ℝ) else 0 := by
  unfold cylPendNormal
  split_ifs
  · unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
  · exact vZ_single0 1

lemma aestronglyMeasurable_vZ_cylPendNormal (μ : Measure Vec3) :
    AEStronglyMeasurable (fun x => vZ (cylPendNormal x)) μ := by
  have hfun : (fun x : Vec3 => vZ (cylPendNormal x)) =
      fun x => if vZ x = -1 then (-1 : ℝ) else 0 := funext vZ_cylPendNormal_eq
  rw [hfun]
  have hmeas : Measurable (fun x : Vec3 => if vZ x = -1 then (-1 : ℝ) else 0) :=
    Measurable.ite (continuous_vZ.measurable (measurableSet_singleton (-1 : ℝ)))
      measurable_const measurable_const
  exact hmeas.aestronglyMeasurable

noncomputable def cylPend_sidePt : Vec3 := vec3Pack (EuclideanSpace.single 0 1) (-1 / 2)

lemma cylPend_sidePt_vZ : vZ cylPend_sidePt = -1 / 2 := by
  rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [cylPend_sidePt, vec3Pack]

lemma cylPend_sidePt_norm_le : ‖cylPend_sidePt‖ ≤ 3 := by
  have hsq : ‖cylPend_sidePt‖ ^ 2 ≤ 9 := by
    rw [CapillaryWetting.Sessile.norm_sq_vec3]
    simp [cylPend_sidePt, vec3Pack]; norm_num
  nlinarith [norm_nonneg cylPend_sidePt]

lemma cylPend_unitCyl_norm_le (x : Vec3) (hx : x ∈ unitCyl3D (-1) 0) : ‖x‖ ≤ 3 := by
  have hsq : ‖x‖ ^ 2 ≤ 2 := by
    rw [CapillaryWetting.Sessile.norm_sq_vec3]
    have h1 : (1 / Real.sqrt Real.pi) ^ 2 < 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
      exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    linarith [hx.1, h1, h2]
  nlinarith [norm_nonneg x]

lemma cylPend_flatDisk_norm_le : ∀ᵐ x ∂flatDiskMeasure (-1), ‖x‖ ≤ 3 := by
  unfold flatDiskMeasure
  rw [ae_map_iff (measurable_vec3Pack_const (-1)).aemeasurable
    (isClosed_le continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_restrict_mem measurableSet_unitDisk2D] with xy hxy
  have hsq : ‖vec3Pack xy (-1)‖ ^ 2 ≤ 2 := by
    rw [CapillaryWetting.Sessile.norm_sq_vec3]
    simp only [vec3Pack, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / Real.sqrt Real.pi) ^ 2 < 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
      exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have : xy 0 ^ 2 + xy 1 ^ 2 < 1 := lt_trans hxy h1
    linarith
  nlinarith [norm_nonneg (vec3Pack xy (-1))]

lemma cylPend_flatDisk_vZ_le : ∀ᵐ x ∂flatDiskMeasure (-1), vZ x ≤ 0 := by
  unfold flatDiskMeasure
  rw [ae_map_iff (measurable_vec3Pack_const (-1)).aemeasurable
    (isClosed_le continuous_vZ continuous_const).measurableSet]
  filter_upwards with xy
  rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [vec3Pack]

lemma cylPendNormal_bot (xy : Vec2) (_hxy : xy ∈ unitDisk2D) :
    cylPendNormal (vec3Pack xy (-1)) = -ez := by
  have hv : vZ (vec3Pack xy (-1)) = -1 := by
    rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [vec3Pack]
  simp [cylPendNormal, hv]

lemma cylPendNormal_side : cylPendNormal cylPend_sidePt = EuclideanSpace.single 0 1 := by
  have hne : vZ cylPend_sidePt ≠ -1 := by rw [cylPend_sidePt_vZ]; norm_num
  simp [cylPendNormal, hne]

lemma cylPend_bot_vZ_sq_int :
    Integrable (fun x => (1 / 2 : ℝ) * (vZ x) ^ 2) (flatDiskMeasure (-1)) := by
  have : IsFiniteMeasure (flatDiskMeasure (-1)) := isFiniteMeasure_flatDiskMeasure (-1)
  have hc : Continuous (fun x : Vec3 => (1 / 2 : ℝ) * (vZ x) ^ 2) :=
    continuous_const.mul (continuous_vZ.pow 2)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable ?_
  have hset : MeasurableSet {x : Vec3 | ‖(1 / 2 : ℝ) * (vZ x) ^ 2‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp hc) continuous_const).measurableSet
  refine (ae_map_iff (measurable_vec3Pack_const (-1)).aemeasurable hset).mpr ?_
  filter_upwards with xy
  show ‖(1 / 2 : ℝ) * (vZ (vec3Pack xy (-1))) ^ 2‖ ≤ 1
  rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [vec3Pack]; norm_num

lemma cylPend_dirac_vZ_zero : ∀ᵐ x ∂Measure.dirac cylPend_sidePt, vZ (cylPendNormal x) = 0 := by
  have hfun : (fun x : Vec3 => vZ (cylPendNormal x)) = fun x => if vZ x = -1 then (-1 : ℝ) else 0 :=
    funext vZ_cylPendNormal_eq
  have hm : Measurable (fun x : Vec3 => vZ (cylPendNormal x)) := by
    rw [hfun]
    exact Measurable.ite (continuous_vZ.measurable (measurableSet_singleton (-1 : ℝ)))
      measurable_const measurable_const
  refine (ae_dirac_iff (hm (measurableSet_singleton (0 : ℝ)))).mpr ?_
  show vZ (cylPendNormal cylPend_sidePt) = 0
  rw [cylPendNormal_side, vZ_single0]

/-- 9. Non-vacuous witness for `PendantDrop` (Theorem 4A) on `unitCyl3D (-1) 0` with universal
    `PendantDiv3D` and real `surfGradSq` Dirichlet pressure stability. -/
noncomputable def witnessPendantDrop : PendantDrop := by
  let μM : Measure Vec3 := flatDiskMeasure (-1) + Measure.dirac cylPend_sidePt
  haveI : IsFiniteMeasure (flatDiskMeasure (-1)) := isFiniteMeasure_flatDiskMeasure (-1)
  haveI : IsFiniteMeasure μM := inferInstance
  have hIperp : normalPerpSqIntegral μM cylPendNormal = 1 := by
    unfold normalPerpSqIntegral μM
    have hbot_int : Integrable (fun x => 1 - (vZ (cylPendNormal x)) ^ 2) (flatDiskMeasure (-1)) :=
      (integrable_const 1).sub
        (Integrable.mono' (integrable_const 1) ((aestronglyMeasurable_vZ_cylPendNormal _).pow 2)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact CapillaryWetting.Sessile.vZ_sq_le_one (norm_cylPendNormal x)))
    have hside_int : Integrable (fun x => 1 - (vZ (cylPendNormal x)) ^ 2) (Measure.dirac cylPend_sidePt) :=
      integrable_dirac (by finiteness)
    rw [integral_add_measure hbot_int hside_int,
      integral_flatDiskMeasure (-1) _ hbot_int.aestronglyMeasurable,
      integral_dirac, cylPendNormal_side, vZ_single0]
    have hbot0 : (∫ xy in unitDisk2D, (1 - (vZ (cylPendNormal (vec3Pack xy (-1)))) ^ 2)) = 0 := by
      have : ∀ xy ∈ unitDisk2D, 1 - (vZ (cylPendNormal (vec3Pack xy (-1)))) ^ 2 = 0 := fun xy hxy => by
        rw [cylPendNormal_bot xy hxy]; unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
      rw [setIntegral_congr_fun measurableSet_unitDisk2D this, integral_zero]
    rw [hbot0]; norm_num
  refine
    { γ := 1, drho_g := 0, p0 := 1, P0 := 2, W_wet := 0, S_Gamma := 1
      E := unitCyl3D (-1) 0, W := unitDisk2D, μM := μM
      νE := cylPendNormal, H_M := fun _ => 1, A_M_sq := fun _ => 1 / 2
      hγ := by norm_num
      hg := by norm_num
      hP0 := by norm_num
      hS_le := by norm_num
      hE_meas := measurableSet_unitCyl3D (-1) 0
      hE_neg := fun x hx => by
        show vZ x < 0
        rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact hx.2.2
      hE_fin := volume_unitCyl3D_ne_top (-1) 0
      hV_pos := by rw [volume_unitCyl3D_toReal (-1) 0 (by norm_num)]; norm_num
      hW_meas := measurableSet_unitDisk2D
      hW_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
      hA0_pos := by rw [volume_unitDisk2D_toReal]; norm_num
      h_bdd := ⟨3, cylPend_unitCyl_norm_le, by
        rw [ae_add_measure_iff]
        exact ⟨cylPend_flatDisk_norm_le,
          (ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet).mpr cylPend_sidePt_norm_le⟩⟩
      hM_neg := by
        rw [ae_add_measure_iff]
        exact ⟨cylPend_flatDisk_vZ_le,
          (ae_dirac_iff (isClosed_le continuous_vZ continuous_const).measurableSet).mpr
            (by rw [cylPend_sidePt_vZ]; norm_num)⟩
      hM_pos := by
        unfold surfaceArea μM
        rw [integral_add_measure (integrable_const 1) (integrable_const 1),
          integral_flatDiskMeasure (-1) _ aestronglyMeasurable_const,
          integral_dirac, setIntegral_const, smul_eq_mul, mul_one,
          show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
        norm_num
      hfin := inferInstance
      hmeas := aestronglyMeasurable_vZ_cylPendNormal μM
      hunit := Filter.Eventually.of_forall norm_cylPendNormal
      hA_sq_int := cylPend_bot_vZ_sq_int.add_measure (integrable_dirac (by finiteness))
      hA_sq_ge := Filter.Eventually.of_forall (fun _ => by norm_num)
      hYL := Filter.Eventually.of_forall (fun _ => by norm_num)
      h_div3D := pendantDiv3D_unitCyl (Measure.dirac cylPend_sidePt) cylPendNormal cylPendNormal_bot
        cylPend_dirac_vZ_zero
      h_div_x := ?_
      h_surf_div_ez := ?_
      h_vert_stat := ?_
      isAdmissibleH01 := fun φ => φ = vZ
      hadm_z := rfl
      h_dirichlet_stab := ?_ }
  · -- h_div_x
    rw [volume_unitCyl3D_toReal (-1) 0 (by norm_num)]
    have hmeas_fun : Measurable (fun x : Vec3 => x 0 * (cylPendNormal x 0)) := by
      have hcoord : (fun x : Vec3 => cylPendNormal x 0) = fun x => if vZ x = -1 then (0 : ℝ) else 1 := by
        ext x; unfold cylPendNormal; split_ifs <;> simp [ez]
      have hm0 : Measurable (fun x : Vec3 => cylPendNormal x 0) := by
        rw [hcoord]
        exact Measurable.ite (continuous_vZ.measurable (measurableSet_singleton (-1 : ℝ)))
          measurable_const measurable_const
      exact (continuous_coord3 0).measurable.mul hm0
    have hbot_int : Integrable (fun x => x 0 * (cylPendNormal x 0)) (flatDiskMeasure (-1)) := by
      have h0 : (fun x => x 0 * (cylPendNormal x 0)) =ᵐ[flatDiskMeasure (-1)] fun _ => (0 : ℝ) := by
        refine (ae_map_iff (measurable_vec3Pack_const (-1)).aemeasurable
          (measurableSet_eq_fun hmeas_fun measurable_const)).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_unitDisk2D] with xy hxy
        show (vec3Pack xy (-1)) 0 * (cylPendNormal (vec3Pack xy (-1)) 0) = 0
        rw [cylPendNormal_bot xy hxy]; unfold ez; simp
      exact (integrable_zero _ _ _).congr h0.symm
    have hside_int : Integrable (fun x => x 0 * (cylPendNormal x 0)) (Measure.dirac cylPend_sidePt) :=
      integrable_dirac (by finiteness)
    rw [integral_add_measure hbot_int hside_int,
      integral_flatDiskMeasure (-1) _ hbot_int.aestronglyMeasurable,
      integral_dirac, cylPendNormal_side]
    have hbot0 : (∫ xy in unitDisk2D, (vec3Pack xy (-1)) 0 * (cylPendNormal (vec3Pack xy (-1)) 0)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun xy hxy => ?_)
      rw [cylPendNormal_bot xy hxy]; unfold ez; simp
    rw [hbot0]
    simp [cylPend_sidePt, vec3Pack]
  · -- h_surf_div_ez
    have hbot_int : Integrable (fun x => (1 : ℝ) * vZ (cylPendNormal x)) (flatDiskMeasure (-1)) :=
      Integrable.mono' (integrable_const 1)
        ((aestronglyMeasurable_vZ_cylPendNormal _).const_mul 1)
        (Filter.Eventually.of_forall fun x => by
          rw [one_mul, Real.norm_eq_abs]
          have := CapillaryWetting.Sessile.vZ_sq_le_one (norm_cylPendNormal x)
          nlinarith [sq_abs (vZ (cylPendNormal x)), abs_nonneg (vZ (cylPendNormal x))])
    have hside_int : Integrable (fun x => (1 : ℝ) * vZ (cylPendNormal x)) (Measure.dirac cylPend_sidePt) :=
      integrable_dirac (by finiteness)
    rw [integral_add_measure hbot_int hside_int,
      integral_flatDiskMeasure (-1) _ hbot_int.aestronglyMeasurable,
      integral_dirac, cylPendNormal_side, vZ_single0]
    have hbot : (∫ xy in unitDisk2D, (1 : ℝ) * vZ (cylPendNormal (vec3Pack xy (-1)))) = -1 := by
      have : ∀ xy ∈ unitDisk2D, (1 : ℝ) * vZ (cylPendNormal (vec3Pack xy (-1))) = -1 := fun xy hxy => by
        rw [cylPendNormal_bot xy hxy]; unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
      rw [setIntegral_congr_fun measurableSet_unitDisk2D this, setIntegral_const, smul_eq_mul,
        show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
      norm_num
    rw [hbot]; norm_num
  · -- h_vert_stat
    have heq : pendantGVertReal 1 0 1 0 (unitCyl3D (-1) 0) μM cylPendNormal =ᶠ[nhds 1]
        pendantGVert 1 1 1 0 0 μM cylPendNormal := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [CapillaryWetting.Pendant.pendantGVertReal_eq_pendantGVert _ _ _ _ _
        (measurableSet_unitCyl3D (-1) 0) _ _ lam hlam,
        volume_unitCyl3D_toReal (-1) 0 (by norm_num), zero_mul, neg_zero]
      norm_num
    rw [heq.deriv_eq]
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale μM cylPendNormal
      (aestronglyMeasurable_vZ_cylPendNormal μM) (Filter.Eventually.of_forall norm_cylPendNormal)
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * 0)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((1 : ℝ) * 1)) ((1 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((1 : ℝ) * 1)
    have hG : HasDerivAt (pendantGVert 1 1 1 0 0 μM cylPendNormal)
        (1 * normalPerpSqIntegral μM cylPendNormal - 2 * 0 - 1 * 1) 1 :=
      (h1.sub h2).sub h3
    rw [hG.deriv, hIperp]
    norm_num
  · -- h_dirichlet_stab
    intro φ hφ
    subst hφ
    have hgrad : (∫ x, surfGradSq cylPendNormal vZ x ∂μM) = 1 := by
      have : (fun x => surfGradSq cylPendNormal vZ x) = fun x => 1 - (vZ (cylPendNormal x)) ^ 2 := by
        ext x; exact CapillaryWetting.Pendant.surfGradSq_vZ cylPendNormal x (norm_cylPendNormal x)
      rw [this]; exact hIperp
    have hcurv : (∫ x, (1 / 2 : ℝ) * (vZ x) ^ 2 ∂μM) = 5 / 8 := by
      rw [integral_add_measure cylPend_bot_vZ_sq_int (integrable_dirac (by finiteness)),
        integral_flatDiskMeasure (-1) _ cylPend_bot_vZ_sq_int.aestronglyMeasurable,
        integral_dirac, cylPend_sidePt_vZ]
      have hbot_v : (∫ xy in unitDisk2D, (1 / 2 : ℝ) * (vZ (vec3Pack xy (-1))) ^ 2) = 1 / 2 := by
        have : ∀ xy ∈ unitDisk2D, (1 / 2 : ℝ) * (vZ (vec3Pack xy (-1))) ^ 2 = 1 / 2 := fun xy _ => by
          rw [CapillaryWetting.Sessile.vZ_eq_apply]; simp [vec3Pack]
        rw [setIntegral_congr_fun measurableSet_unitDisk2D this, setIntegral_const, smul_eq_mul,
          show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
        norm_num
      rw [hbot_v]; norm_num
    rw [hgrad, hcurv]; norm_num

/-- 10. Non-vacuous witness for `HomogeneousPendantDrop` (Theorem 4B: `θ_Y = π/2`, `g = 0`,
    `p_0 = 2`, `|E| = 1`, `|W| = 1`, `I_z = 1`, `I_⊥ = 2`, `|M| = 3`). -/
noncomputable def witnessHomogeneousPendantDrop : HomogeneousPendantDrop := by
  let μ_side : Measure Vec3 := Measure.dirac cylPend_sidePt + Measure.dirac cylPend_sidePt
  let μM : Measure Vec3 := flatDiskMeasure (-1) + μ_side
  haveI : IsFiniteMeasure (flatDiskMeasure (-1)) := isFiniteMeasure_flatDiskMeasure (-1)
  haveI : IsFiniteMeasure μ_side := inferInstance
  haveI : IsFiniteMeasure μM := inferInstance
  have hM_val : surfaceArea μM = 3 := by
    unfold surfaceArea μM μ_side
    rw [integral_add_measure (integrable_const 1) (integrable_const 1),
      integral_add_measure (integrable_const 1) (integrable_const 1),
      integral_flatDiskMeasure (-1) _ aestronglyMeasurable_const,
      integral_dirac, setIntegral_const, smul_eq_mul, mul_one,
      show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
    norm_num
  have hIz : normalZSqIntegral μM cylPendNormal = 1 := by
    unfold normalZSqIntegral μM μ_side
    have hbot_int : Integrable (fun x => (vZ (cylPendNormal x)) ^ 2) (flatDiskMeasure (-1)) :=
      Integrable.mono' (integrable_const 1) ((aestronglyMeasurable_vZ_cylPendNormal _).pow 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact CapillaryWetting.Sessile.vZ_sq_le_one (norm_cylPendNormal x))
    have hd_int : Integrable (fun x => (vZ (cylPendNormal x)) ^ 2) (Measure.dirac cylPend_sidePt) :=
      integrable_dirac (by finiteness)
    rw [integral_add_measure hbot_int (hd_int.add_measure hd_int),
      integral_add_measure hd_int hd_int,
      integral_flatDiskMeasure (-1) _ hbot_int.aestronglyMeasurable,
      integral_dirac, cylPendNormal_side, vZ_single0]
    have hbot1 : (∫ xy in unitDisk2D, (vZ (cylPendNormal (vec3Pack xy (-1)))) ^ 2) = 1 := by
      have : ∀ xy ∈ unitDisk2D, (vZ (cylPendNormal (vec3Pack xy (-1)))) ^ 2 = 1 := fun xy hxy => by
        rw [cylPendNormal_bot xy hxy]; unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
      rw [setIntegral_congr_fun measurableSet_unitDisk2D this, setIntegral_const, smul_eq_mul, mul_one,
        show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
    rw [hbot1]; norm_num
  have hIperp : normalPerpSqIntegral μM cylPendNormal = 2 := by
    have hsum := CapillaryWetting.Sessile.normalPerpSqIntegral_add_normalZSqIntegral μM cylPendNormal
      (aestronglyMeasurable_vZ_cylPendNormal μM) (Filter.Eventually.of_forall norm_cylPendNormal)
    linarith
  refine
    { γ := 1, drho_g := 0, θY := Real.pi / 2, p0 := 2, P0 := 2
      E := unitCyl3D (-1) 0, W := unitDisk2D, μM := μM
      νE := cylPendNormal, H_M := fun _ => 2
      hγ := by norm_num
      hg := by norm_num
      hθ0 := by linarith [Real.pi_pos]
      hθpi := by linarith [Real.pi_pos]
      hP0 := by norm_num
      hE_meas := measurableSet_unitCyl3D (-1) 0
      hE_neg := fun x hx => by
        show vZ x < 0
        rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact hx.2.2
      hE_fin := volume_unitCyl3D_ne_top (-1) 0
      hV_pos := by rw [volume_unitCyl3D_toReal (-1) 0 (by norm_num)]; norm_num
      hW_meas := measurableSet_unitDisk2D
      hW_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
      hA0_pos := by rw [volume_unitDisk2D_toReal]; norm_num
      h_bdd := ⟨3, cylPend_unitCyl_norm_le, by
        have hdn : ∀ᵐ x ∂Measure.dirac cylPend_sidePt, ‖x‖ ≤ 3 :=
          (ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet).mpr cylPend_sidePt_norm_le
        rw [ae_add_measure_iff, ae_add_measure_iff]
        exact ⟨cylPend_flatDisk_norm_le, hdn, hdn⟩⟩
      hM_pos := by rw [hM_val]; norm_num
      hfin := inferInstance
      hmeas := aestronglyMeasurable_vZ_cylPendNormal μM
      hunit := Filter.Eventually.of_forall norm_cylPendNormal
      hYL := Filter.Eventually.of_forall (fun _ => by norm_num)
      h_div3D := pendantDiv3D_unitCyl μ_side cylPendNormal cylPendNormal_bot
        (by rw [ae_add_measure_iff]; exact ⟨cylPend_dirac_vZ_zero, cylPend_dirac_vZ_zero⟩)
      h_surf_div_ez := ?_
      h_vert_stat := ?_
      h_horiz_stat := ?_ }
  · -- h_surf_div_ez
    have hbot_int : Integrable (fun x => (2 : ℝ) * vZ (cylPendNormal x)) (flatDiskMeasure (-1)) :=
      Integrable.mono' (integrable_const 2)
        ((aestronglyMeasurable_vZ_cylPendNormal _).const_mul 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := CapillaryWetting.Sessile.vZ_sq_le_one (norm_cylPendNormal x)
          nlinarith [sq_abs (vZ (cylPendNormal x)), abs_nonneg (vZ (cylPendNormal x))])
    have hd_int : Integrable (fun x => (2 : ℝ) * vZ (cylPendNormal x)) (Measure.dirac cylPend_sidePt) :=
      integrable_dirac (by finiteness)
    rw [integral_add_measure hbot_int (hd_int.add_measure hd_int),
      integral_add_measure hd_int hd_int,
      integral_flatDiskMeasure (-1) _ hbot_int.aestronglyMeasurable,
      integral_dirac, cylPendNormal_side, vZ_single0, Real.sin_pi_div_two]
    have hbot : (∫ xy in unitDisk2D, (2 : ℝ) * vZ (cylPendNormal (vec3Pack xy (-1)))) = -2 := by
      have : ∀ xy ∈ unitDisk2D, (2 : ℝ) * vZ (cylPendNormal (vec3Pack xy (-1))) = -2 := fun xy hxy => by
        rw [cylPendNormal_bot xy hxy]; unfold vZ ez; rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
      rw [setIntegral_congr_fun measurableSet_unitDisk2D this, setIntegral_const, smul_eq_mul,
        show volume.real unitDisk2D = (volume unitDisk2D).toReal from rfl, volume_unitDisk2D_toReal]
      norm_num
    rw [hbot]; norm_num
  · -- h_vert_stat
    have heq : pendantGVertReal 1 0 2 (Real.cos (Real.pi / 2) * (volume unitDisk2D).toReal)
        (unitCyl3D (-1) 0) μM cylPendNormal =ᶠ[nhds 1]
        pendantGVert 1 2 1 0 0 μM cylPendNormal := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [CapillaryWetting.Pendant.pendantGVertReal_eq_pendantGVert _ _ _ _ _
        (measurableSet_unitCyl3D (-1) 0) _ _ lam hlam,
        volume_unitCyl3D_toReal (-1) 0 (by norm_num), Real.cos_pi_div_two, zero_mul, zero_mul, neg_zero]
      norm_num
    rw [heq.deriv_eq]
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaVertScale μM cylPendNormal
      (aestronglyMeasurable_vZ_cylPendNormal μM) (Filter.Eventually.of_forall norm_cylPendNormal)
    have h1 := (hA.const_mul (1 : ℝ)).sub_const ((1 : ℝ) * 0)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h3 : HasDerivAt (fun lam : ℝ => lam * ((2 : ℝ) * 1)) ((2 : ℝ) * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((2 : ℝ) * 1)
    have hG : HasDerivAt (pendantGVert 1 2 1 0 0 μM cylPendNormal)
        (1 * normalPerpSqIntegral μM cylPendNormal - 2 * 0 - 2 * 1) 1 :=
      (h1.sub h2).sub h3
    rw [hG.deriv, hIperp]; norm_num
  · -- h_horiz_stat
    have heq : pendantGHorizReal 1 0 2 (Real.pi / 2) (unitCyl3D (-1) 0) unitDisk2D μM cylPendNormal =ᶠ[nhds 1]
        pendantGHoriz 1 2 1 (Real.pi / 2) 1 0 μM cylPendNormal := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [CapillaryWetting.Pendant.pendantGHorizReal_eq_pendantGHoriz _ _ _ _ _
        (measurableSet_unitCyl3D (-1) 0) _ _ _ lam hlam,
        volume_unitCyl3D_toReal (-1) 0 (by norm_num), volume_unitDisk2D_toReal, zero_mul, neg_zero]
      norm_num
    rw [heq.deriv_eq]
    have hA := CapillaryWetting.Sessile.hasDerivAt_areaHorizScale μM cylPendNormal
      (aestronglyMeasurable_vZ_cylPendNormal μM) (Filter.Eventually.of_forall norm_cylPendNormal)
    have h1 := hA.const_mul (1 : ℝ)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (1 * Real.cos (Real.pi / 2) * 1))
        (2 * (1 * Real.cos (Real.pi / 2) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 * Real.cos (Real.pi / 2) * 1)
    have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (0 : ℝ)) (2 * (0 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (0 : ℝ)
    have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * ((2 : ℝ) * 1)) (2 * ((2 : ℝ) * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((2 : ℝ) * 1)
    have hG : HasDerivAt (pendantGHoriz 1 2 1 (Real.pi / 2) 1 0 μM cylPendNormal)
        (1 * (surfaceArea μM + normalZSqIntegral μM cylPendNormal) -
          2 * (1 * Real.cos (Real.pi / 2) * 1) - 2 * 0 - 2 * (2 * 1)) 1 :=
      ((h1.sub h2).sub h3).sub h4
    rw [hG.deriv, hM_val, hIz, Real.cos_pi_div_two]
    norm_num

/-- 11. Non-vacuous witness for `VolumeConstrainedPendant` (Theorem 4C: `unitCyl3D (-1) 0` with
    universal `PendantDiv3D` and real `surfGradSq`). -/
noncomputable def witnessVolumeConstrainedPendant : VolumeConstrainedPendant := by
  let μM : Measure Vec3 := flatDiskMeasure (-1) + Measure.dirac cylPend_sidePt
  haveI : IsFiniteMeasure (flatDiskMeasure (-1)) := isFiniteMeasure_flatDiskMeasure (-1)
  haveI : IsFiniteMeasure μM := inferInstance
  exact
    { γ := 1, drho_g := 0, E := unitCyl3D (-1) 0, W := unitDisk2D, μM := μM
      νE := cylPendNormal, A_M_sq := fun _ => 0
      hγ := by norm_num
      hg := by norm_num
      hE_meas := measurableSet_unitCyl3D (-1) 0
      hE_neg := fun x hx => by
        show vZ x < 0
        rw [CapillaryWetting.Sessile.vZ_eq_apply]; exact hx.2.2
      hE_fin := volume_unitCyl3D_ne_top (-1) 0
      hV_pos := by rw [volume_unitCyl3D_toReal (-1) 0 (by norm_num)]; norm_num
      hW_meas := measurableSet_unitDisk2D
      hW_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
      h_bdd := ⟨3, cylPend_unitCyl_norm_le, by
        rw [ae_add_measure_iff]
        exact ⟨cylPend_flatDisk_norm_le,
          (ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet).mpr cylPend_sidePt_norm_le⟩⟩
      hM_neg := by
        rw [ae_add_measure_iff]
        exact ⟨cylPend_flatDisk_vZ_le,
          (ae_dirac_iff (isClosed_le continuous_vZ continuous_const).measurableSet).mpr
            (by rw [cylPend_sidePt_vZ]; norm_num)⟩
      hfin := inferInstance
      hmeas := aestronglyMeasurable_vZ_cylPendNormal μM
      hunit := Filter.Eventually.of_forall norm_cylPendNormal
      h_div3D := pendantDiv3D_unitCyl (Measure.dirac cylPend_sidePt) cylPendNormal cylPendNormal_bot
        cylPend_dirac_vZ_zero
      isAdmissibleH01 := fun _ => True
      hadm_pinch := fun _ => trivial
      hadm_x := fun _ => trivial
      hadm_y := fun _ => trivial
      h_stab := fun φ _ _ => by
        simp only [zero_mul, integral_zero, sub_zero, one_mul, add_zero]
        exact integral_nonneg (fun x => sq_nonneg _) }

/-- 12. Non-vacuous witness for `CapillaryBridge` (Theorem 5A: actual 3D unit-volume cylinder
    `unitCyl3D 0 1` with universal `BridgeDiv3DVert`). -/
noncomputable def witnessCapillaryBridge : CapillaryBridge := by
  let p_side : Vec3 := vec3Pack (EuclideanSpace.single 0 2) (1 / 2)
  let μM : Measure Vec3 := Measure.dirac p_side
  refine
    { γ := 1, drho_g := 0, p0 := 1, H := 1, S0 := 1, SH := 1, B0 := -1 / 4, BH := -1 / 4
      E := unitCyl3D 0 1, W0 := unitDisk2D, WH := unitDisk2D, μM := μM
      νE := fun _ => EuclideanSpace.single 0 1, H_M := fun _ => 1
      hγ := by norm_num
      hg := by norm_num
      hH := by norm_num
      hE_meas := measurableSet_unitCyl3D 0 1
      hE_fin := volume_unitCyl3D_ne_top 0 1
      hV_pos := by rw [volume_unitCyl3D_toReal 0 1 (by norm_num)]; norm_num
      hW0_meas := measurableSet_unitDisk2D
      hW0_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
      hWH_meas := measurableSet_unitDisk2D
      hWH_fin := by rw [volume_unitDisk2D]; exact ENNReal.one_ne_top
      h_bdd := ?_
      hfin := inferInstance
      hmeas := aestronglyMeasurable_const
      hunit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec3]; norm_num)
      hYL := Filter.Eventually.of_forall (fun _ => by norm_num)
      h_div3D_vert := ?_
      h_div3D_horiz := ?_
      h_surf_div_ez := by simp [μM, vZ_single0]
      h_surf_div_zez := by unfold normalPerpSqIntegral; simp [μM, vZ_single0]
      h_surf_div_xperp := by
        unfold surfaceArea normalZSqIntegral
        rw [integral_dirac, integral_dirac, integral_dirac, vZ_single0]
        simp [p_side, vec3Pack]; norm_num }
  · refine ⟨3, ?_, ?_⟩
    · intro x hx
      have hsq : ‖x‖ ^ 2 ≤ 2 := by
        rw [CapillaryWetting.Sessile.norm_sq_vec3]
        have h1 : (1 / Real.sqrt Real.pi) ^ 2 < 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
          exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
        linarith [hx.1, h1, h2]
      nlinarith [norm_nonneg x]
    · rw [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet]
      have hsq : ‖p_side‖ ^ 2 ≤ 9 := by
        rw [CapillaryWetting.Sessile.norm_sq_vec3]
        simp [p_side, vec3Pack]; norm_num
      nlinarith [norm_nonneg p_side]
  · -- h_div3D_vert
    intro g dg_dz hderiv _ hintWH hintW0 hintE
    rw [integral_dirac, vZ_single0, zero_mul, zero_add,
      unitCyl3D_vert_ftc (by norm_num : (0 : ℝ) < 1) g dg_dz hderiv hintE,
      integral_sub hintWH hintW0]
  · -- h_div3D_horiz
    simp only [zero_mul, sub_zero, mul_one]
    rw [integral_dirac, setIntegral_const, smul_eq_mul,
      show volume.real (unitCyl3D 0 1) = (volume (unitCyl3D 0 1)).toReal from rfl,
      volume_unitCyl3D_toReal 0 1 (by norm_num)]
    simp [p_side, vec3Pack]

/-- 13. Non-vacuous witness for `BridgeDirichletStability` (Theorem 5B, Eq. (29)). -/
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
  isAdmissibleH01 := fun φ => ∃ c1 c2 : ℝ, φ = fun x =>
    c1 * (1 / Real.sqrt 2) + c2 * (if x = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2))
  dirichletEnergy := fun φ =>
    let a := (φ 0 + φ (EuclideanSpace.single 2 1)) / Real.sqrt 2
    let b := (φ 0 - φ (EuclideanSpace.single 2 1)) / Real.sqrt 2
    a ^ 2 * (1 / 4) + b ^ 2 * 1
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
    exact ⟨(ae_dirac_iff hmeas).mpr (Set.mem_insert _ _),
      (ae_dirac_iff hmeas).mpr (Set.mem_insert_of_mem _ rfl)⟩
  hYL := fun _ _ => by norm_num
  hlam_le := by norm_num
  hu1_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu2_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu1_sq_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu2_sq_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu12_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  hu1_norm := by
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  hu2_norm := by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := fun h => by
      have := congrArg (fun v : Vec3 => v 2) h; simp at this
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    simp only [↓reduceIte, hne, neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  hu12_orth := by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := fun h => by
      have := congrArg (fun v : Vec3 => v 2) h; simp at this
    rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac, integral_dirac]
    simp only [↓reduceIte, hne]; ring
  hadm_lin := fun c1 c2 => ⟨c1, c2, rfl⟩
  h_curv_int := fun _ _ => (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  h_rayleigh := fun c1 c2 => by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := fun h => by
      have := congrArg (fun v : Vec3 => v 2) h; simp at this
    simp only [↓reduceIte, hne]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]; norm_num
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hrt]; rw [hsq4]; ring
  h_stab := fun φ ⟨c1, c2, hφ⟩ hmean => by
    subst hφ
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Vec3) ≠ 0 := fun h => by
      have := congrArg (fun v : Vec3 => v 2) h; simp at this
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
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)
    rw [hc1]
    field_simp [hrt]; rw [hsq2]; nlinarith [sq_nonneg c2]

/-- 14. Non-vacuous witness for `BridgeNeumannStability` (Theorem 5B, Eq. (30)) using real `surfGradSq`. -/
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
  hunit := Filter.Eventually.of_forall (fun _ => by rw [norm_single_vec3]; norm_num)
  hcos_int := (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  isAdmissibleNeumann := fun φ => ∃ c : ℝ, φ = fun x => Real.cos (Real.pi * vZ x / Real.pi) - c
  hadm_cos := fun c => ⟨c, rfl⟩
  h_neu_stab := fun φ ⟨c, hφ⟩ hmean => by
    subst hφ
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hgrad_eq : ∀ x : Vec3,
        surfGradSq (fun _ => EuclideanSpace.single 0 1) (fun p => Real.cos (Real.pi * vZ p / Real.pi) - c) x =
          (Real.pi / Real.pi) ^ 2 * (Real.sin (Real.pi * vZ x / Real.pi)) ^ 2 *
            (1 - (vZ (EuclideanSpace.single 0 1)) ^ 2) := fun x =>
      CapillaryWetting.Bridge.surfGradSq_cos_z (fun _ => EuclideanSpace.single 0 1) Real.pi c x
        (by rw [norm_single_vec3]; norm_num)
    simp_rw [hgrad_eq]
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
  μY := Measure.dirac 0
  μW := Measure.dirac 0
  μBdryW := Measure.dirac 0
  cosθ_Y := fun _ => 0
  wField := fun _ => 0
  nOut := fun _ => EuclideanSpace.single 0 1
  wInf := 1
  hγ := by norm_num
  hwInf := by norm_num
  hfinY := inferInstance
  hY_pos := by simp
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
