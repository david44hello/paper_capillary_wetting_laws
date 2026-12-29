-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Sessile

open MeasureTheory Filter

/-! ### Elementary `Vec3` / `Vec2` and Fubini Splitting Infrastructure -/

/-- Bound `|vZ v| ≤ ‖v‖` via Cauchy–Schwarz with `‖ez‖ = 1`. -/
lemma abs_vZ_le_norm (v : Vec3) : |vZ v| ≤ ‖v‖ := by
  have hcs := abs_real_inner_le_norm v ez
  have hez : ‖ez‖ = 1 := by simp [ez]
  simpa [vZ, hez] using hcs

/-- Coordinate formula `vZ x = x 2`. -/
lemma vZ_eq_apply (x : Vec3) : vZ x = x 2 := by
  simp [vZ, ez, EuclideanSpace.inner_single_right]

/-- For a unit vector `v`, `(vZ v)² ≤ 1`. -/
lemma vZ_sq_le_one {v : Vec3} (hv : ‖v‖ = 1) : (vZ v) ^ 2 ≤ 1 := by
  have h1 : |vZ v| ≤ 1 := by
    have := abs_vZ_le_norm v
    linarith
  nlinarith [sq_abs (vZ v), abs_nonneg (vZ v)]

/-- Euclidean squared norm expansion on `Vec3`. -/
lemma norm_sq_vec3 (x : Vec3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product expansion on `Vec3`. -/
lemma inner_vec3 (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

/-- Euclidean squared norm expansion on `Vec2`. -/
lemma norm_sq_vec2 (p : Vec2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Measurable equivalence splitting `Vec3` into `Vec2 × ℝ` preserving Lebesgue measure. -/
noncomputable def vec3Split : Vec3 ≃ᵐ Vec2 × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.prodComm).trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)))

lemma vec3Split_apply (x : Vec3) :
    vec3Split x = (WithLp.toLp 2 ![x 0, x 1], x 2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

lemma vec3Split_symm_apply (p : Vec2 × ℝ) :
    vec3Split.symm p = vec3Pack p.1 p.2 := by
  ext i
  fin_cases i
  · show Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 p.2 p.1.ofLp 0 = p.1.ofLp 0; rfl
  · show Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 p.2 p.1.ofLp 1 = p.1.ofLp 1; rfl
  · show Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 p.2 p.1.ofLp 2 = p.2; rfl

/-- `vec3Split` preserves Lebesgue measure `volume` on `Vec3` and `Vec2 × ℝ`. -/
lemma volume_preserving_vec3Split :
    MeasurePreserving vec3Split volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin 2 → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    MeasureTheory.Measure.measurePreserving_swap
  have h4 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_toLp (Fin 2)).prod (MeasurePreserving.id volume)
  exact ((h4.comp h3).comp h2).comp h1

/-- Volume of the 2D open disk `{xy : xy 0 ^ 2 + xy 1 ^ 2 < r ^ 2}` equals `π r²` for `r ≥ 0`. -/
lemma volume_disk2D (r : ℝ) (hr : 0 ≤ r) :
    volume {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hset : {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < r ^ 2} = Metric.ball (0 : Vec2) r := by
    ext xy
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖xy‖ ^ 2 = xy 0 ^ 2 + xy 1 ^ 2 := norm_sq_vec2 xy
    constructor <;> intro h <;> nlinarith [norm_nonneg xy]
  rw [hset, EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_add_one]
  rw [hgam, div_one, ← ENNReal.ofReal_pow hr, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-! ### Exact Tangential Jacobians & 3D Scaling Laws (Proved in Lean) -/

/-- Exact 2D tangential Jacobian of vertical scaling `Φ_λ(x,y,z) = (x,y,λ z)` on any
    orthonormal tangent frame `{u, v}` with unit normal `ν = u × v`:
    `‖(Φ_λ u) × (Φ_λ v)‖ = √(λ² (1 - ν_z²) + ν_z²)`. -/
theorem tangential_jacobian_vertScale (lam : ℝ) (u v : Vec3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : inner ℝ u v = 0) :
    let ν := vecCross u v
    ‖vecCross (vertScale lam u) (vertScale lam v)‖ =
      Real.sqrt (lam ^ 2 * (1 - (vZ ν) ^ 2) + (vZ ν) ^ 2) := by
  intro ν
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_vec3 u; rw [hu, one_pow] at this; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := norm_sq_vec3 v; rw [hv, one_pow] at this; linarith
  have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    rwa [inner_vec3] at horth
  have hlagrange : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h0 : ν 0 = u 1 * v 2 - u 2 * v 1 := rfl
    have h1 : ν 1 = u 2 * v 0 - u 0 * v 2 := rfl
    have h2 : ν 2 = u 0 * v 1 - u 1 * v 0 := rfl
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  have hsq : ‖vecCross (vertScale lam u) (vertScale lam v)‖ ^ 2 =
      lam ^ 2 * (1 - (vZ ν) ^ 2) + (vZ ν) ^ 2 := by
    rw [norm_sq_vec3, vZ_eq_apply]
    have hc0 : (vecCross (vertScale lam u) (vertScale lam v)) 0 = lam * ν 0 := by
      show u 1 * (lam * v 2) - (lam * u 2) * v 1 = lam * (u 1 * v 2 - u 2 * v 1); ring
    have hc1 : (vecCross (vertScale lam u) (vertScale lam v)) 1 = lam * ν 1 := by
      show (lam * u 2) * v 0 - u 0 * (lam * v 2) = lam * (u 2 * v 0 - u 0 * v 2); ring
    have hc2 : (vecCross (vertScale lam u) (vertScale lam v)) 2 = ν 2 := by
      show u 0 * v 1 - u 1 * v 0 = u 0 * v 1 - u 1 * v 0; rfl
    rw [hc0, hc1, hc2]
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Exact 2D tangential Jacobian of horizontal dilation `Ψ_λ(x,y,z) = (λ x, λ y, z)` on any
    orthonormal tangent frame `{u, v}` with unit normal `ν = u × v`:
    `‖(Ψ_λ u) × (Ψ_λ v)‖ = √(λ² (1 - ν_z²) + λ⁴ ν_z²)`. -/
theorem tangential_jacobian_horizScale (lam : ℝ) (u v : Vec3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : inner ℝ u v = 0) :
    let ν := vecCross u v
    ‖vecCross (horizScale lam u) (horizScale lam v)‖ =
      Real.sqrt (lam ^ 2 * (1 - (vZ ν) ^ 2) + lam ^ 4 * (vZ ν) ^ 2) := by
  intro ν
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_vec3 u; rw [hu, one_pow] at this; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := norm_sq_vec3 v; rw [hv, one_pow] at this; linarith
  have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    rwa [inner_vec3] at horth
  have hlagrange : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h0 : ν 0 = u 1 * v 2 - u 2 * v 1 := rfl
    have h1 : ν 1 = u 2 * v 0 - u 0 * v 2 := rfl
    have h2 : ν 2 = u 0 * v 1 - u 1 * v 0 := rfl
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  have hsq : ‖vecCross (horizScale lam u) (horizScale lam v)‖ ^ 2 =
      lam ^ 2 * (1 - (vZ ν) ^ 2) + lam ^ 4 * (vZ ν) ^ 2 := by
    rw [norm_sq_vec3, vZ_eq_apply]
    have hc0 : (vecCross (horizScale lam u) (horizScale lam v)) 0 = lam * ν 0 := by
      show (lam * u 1) * v 2 - u 2 * (lam * v 1) = lam * (u 1 * v 2 - u 2 * v 1); ring
    have hc1 : (vecCross (horizScale lam u) (horizScale lam v)) 1 = lam * ν 1 := by
      show u 2 * (lam * v 0) - (lam * u 0) * v 2 = lam * (u 2 * v 0 - u 0 * v 2); ring
    have hc2 : (vecCross (horizScale lam u) (horizScale lam v)) 2 = lam ^ 2 * ν 2 := by
      show (lam * u 0) * (lam * v 1) - (lam * u 1) * (lam * v 0) = lam ^ 2 * (u 0 * v 1 - u 1 * v 0); ring
    rw [hc0, hc1, hc2]
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Linear map packaging `vertScale lam`. -/
noncomputable def vertScaleLM (lam : ℝ) : Vec3 →ₗ[ℝ] Vec3 where
  toFun := vertScale lam
  map_add' x y := by ext i; fin_cases i <;> simp [vertScale, mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [vertScale, mul_left_comm]

/-- Linear map packaging `horizScale lam`. -/
noncomputable def horizScaleLM (lam : ℝ) : Vec3 →ₗ[ℝ] Vec3 where
  toFun := horizScale lam
  map_add' x y := by ext i; fin_cases i <;> simp [horizScale, mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [horizScale, mul_left_comm]

/-- Linear map packaging `horizScale2D lam`. -/
noncomputable def horizScale2DLM (lam : ℝ) : Vec2 →ₗ[ℝ] Vec2 where
  toFun := horizScale2D lam
  map_add' x y := by ext i; fin_cases i <;> simp [horizScale2D, mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [horizScale2D, mul_left_comm]

lemma det_vertScaleLM (lam : ℝ) : LinearMap.det (vertScaleLM lam) = lam := by
  let hb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix hb]
  have hmat : LinearMap.toMatrix hb hb (vertScaleLM lam) =
      Matrix.diagonal ![1, 1, lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hb, LinearMap.toMatrix_apply, vertScaleLM, vertScale, Matrix.diagonal]
  rw [hmat, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

lemma det_horizScaleLM (lam : ℝ) : LinearMap.det (horizScaleLM lam) = lam ^ 2 := by
  let hb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix hb]
  have hmat : LinearMap.toMatrix hb hb (horizScaleLM lam) =
      Matrix.diagonal ![lam, lam, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hb, LinearMap.toMatrix_apply, horizScaleLM, horizScale, Matrix.diagonal]
  rw [hmat, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, sq]

lemma det_horizScale2DLM (lam : ℝ) : LinearMap.det (horizScale2DLM lam) = lam ^ 2 := by
  let hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix hb]
  have hmat : LinearMap.toMatrix hb hb (horizScale2DLM lam) =
      Matrix.diagonal ![lam, lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hb, LinearMap.toMatrix_apply, horizScale2DLM, horizScale2D, Matrix.diagonal]
  rw [hmat, Matrix.det_diagonal]
  simp [Fin.prod_univ_two, sq]

/-- Exact 3D volume scaling under `Φ_λ`: `|Φ_λ(E)| = λ |E|` for `λ > 0`. -/
theorem volume_image_vertScale (lam : ℝ) (hlam : 0 < lam) (E : Set Vec3) :
    (volume (vertScale lam '' E)).toReal = lam * (volume E).toReal := by
  have himg : vertScale lam '' E = vertScaleLM lam '' E := rfl
  rw [himg, Measure.addHaar_image_linearMap volume (vertScaleLM lam) E, det_vertScaleLM,
    abs_of_pos hlam, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]

/-- Exact 3D volume scaling under `Ψ_λ`: `|Ψ_λ(E)| = λ² |E|` for `λ > 0`. -/
theorem volume_image_horizScale (lam : ℝ) (_hlam : 0 < lam) (E : Set Vec3) :
    (volume (horizScale lam '' E)).toReal = lam ^ 2 * (volume E).toReal := by
  have himg : horizScale lam '' E = horizScaleLM lam '' E := rfl
  rw [himg, Measure.addHaar_image_linearMap volume (horizScaleLM lam) E, det_horizScaleLM,
    abs_of_nonneg (sq_nonneg lam), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg lam)]

/-- Exact 2D footprint area scaling under `Ψ_λ`: `|Ψ_λ(W)| = λ² |W|` for `λ > 0`. -/
theorem area_image_horizScale2D (lam : ℝ) (_hlam : 0 < lam) (W : Set Vec2) :
    (volume (horizScale2D lam '' W)).toReal = lam ^ 2 * (volume W).toReal := by
  have himg : horizScale2D lam '' W = horizScale2DLM lam '' W := rfl
  rw [himg, Measure.addHaar_image_linearMap volume (horizScale2DLM lam) W, det_horizScale2DLM,
    abs_of_nonneg (sq_nonneg lam), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg lam)]

/-- Exact 3D gravity-integral scaling under `Φ_λ`: `∫_{Φ_λ(E)} z dV = λ² ∫_E z dV` for `λ > 0`. -/
theorem gravity_image_vertScale (lam : ℝ) (hlam : 0 < lam) (E : Set Vec3) (hE : MeasurableSet E) :
    (∫ x in vertScale lam '' E, vZ x) = lam ^ 2 * (∫ x in E, vZ x) := by
  let L : Vec3 ≃L[ℝ] Vec3 := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := vertScaleLM lam
      invFun := vertScale lam⁻¹
      left_inv := fun x => by ext i; fin_cases i <;> simp [vertScaleLM, vertScale, hlam.ne']
      right_inv := fun x => by ext i; fin_cases i <;> simp [vertScaleLM, vertScale, hlam.ne'] }
  have hL_eq : (L : Vec3 → Vec3) = vertScale lam := rfl
  have hdet : |(L : Vec3 →ₗ[ℝ] Vec3).det| = lam := by
    have : (L : Vec3 →ₗ[ℝ] Vec3) = vertScaleLM lam := rfl
    rw [this, det_vertScaleLM, abs_of_pos hlam]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hE (f := (L : Vec3 → Vec3)) (f' := fun _ => (L : Vec3 →L[ℝ] Vec3))
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn (g := vZ)
  rw [hL_eq] at hchg
  rw [hchg]
  have hpt : (fun x : Vec3 => |LinearMap.det (L : Vec3 →L[ℝ] Vec3).toLinearMap| • vZ (vertScale lam x)) =
      fun x : Vec3 => lam ^ 2 * vZ x := by
    ext x
    have hdet' : |LinearMap.det (L : Vec3 →L[ℝ] Vec3).toLinearMap| = lam := hdet
    rw [hdet', smul_eq_mul, vZ_eq_apply, vZ_eq_apply]
    show lam * (lam * x 2) = lam ^ 2 * x 2
    ring
  rw [hpt, integral_const_mul]

/-- Exact 3D gravity-integral scaling under `Ψ_λ`: `∫_{Ψ_λ(E)} z dV = λ² ∫_E z dV` for `λ > 0`. -/
theorem gravity_image_horizScale (lam : ℝ) (hlam : 0 < lam) (E : Set Vec3) (hE : MeasurableSet E) :
    (∫ x in horizScale lam '' E, vZ x) = lam ^ 2 * (∫ x in E, vZ x) := by
  let L : Vec3 ≃L[ℝ] Vec3 := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := horizScaleLM lam
      invFun := horizScale lam⁻¹
      left_inv := fun x => by ext i; fin_cases i <;> simp [horizScaleLM, horizScale, hlam.ne']
      right_inv := fun x => by ext i; fin_cases i <;> simp [horizScaleLM, horizScale, hlam.ne'] }
  have hL_eq : (L : Vec3 → Vec3) = horizScale lam := rfl
  have hdet : |(L : Vec3 →ₗ[ℝ] Vec3).det| = lam ^ 2 := by
    have : (L : Vec3 →ₗ[ℝ] Vec3) = horizScaleLM lam := rfl
    rw [this, det_horizScaleLM, abs_of_nonneg (sq_nonneg lam)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hE (f := (L : Vec3 → Vec3)) (f' := fun _ => (L : Vec3 →L[ℝ] Vec3))
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn (g := vZ)
  rw [hL_eq] at hchg
  rw [hchg]
  have hpt : (fun x : Vec3 => |LinearMap.det (L : Vec3 →L[ℝ] Vec3).toLinearMap| • vZ (horizScale lam x)) =
      fun x : Vec3 => lam ^ 2 * vZ x := by
    ext x
    have hdet' : |LinearMap.det (L : Vec3 →L[ℝ] Vec3).toLinearMap| = lam ^ 2 := hdet
    rw [hdet', smul_eq_mul, vZ_eq_apply, vZ_eq_apply]
    rfl
  rw [hpt, integral_const_mul]

/-- Exact equality `sessileGVertReal ... lam = sessileGVert ... lam` for all `λ > 0`. -/
lemma sessileGVertReal_eq_sessileGVert (γ drho_g p0 W_wet : ℝ) (E : Set Vec3) (hE : MeasurableSet E)
    (μM : Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) (hlam : 0 < lam) :
    sessileGVertReal γ drho_g p0 W_wet E μM νE lam =
      sessileGVert γ p0 (volume E).toReal W_wet (drho_g * ∫ x in E, vZ x) μM νE lam := by
  unfold sessileGVertReal sessileGVert
  rw [volume_image_vertScale lam hlam E, gravity_image_vertScale lam hlam E hE]
  ring

/-- Exact equality `sessileGHorizReal ... lam = sessileGHoriz ... lam` for all `λ > 0`. -/
lemma sessileGHorizReal_eq_sessileGHoriz (γ drho_g p0 θY : ℝ) (E : Set Vec3) (hE : MeasurableSet E)
    (W : Set Vec2) (μM : Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) (hlam : 0 < lam) :
    sessileGHorizReal γ drho_g p0 θY E W μM νE lam =
      sessileGHoriz γ p0 (volume E).toReal θY (volume W).toReal (drho_g * ∫ x in E, vZ x) μM νE lam := by
  unfold sessileGHorizReal sessileGHoriz
  rw [volume_image_horizScale lam hlam E, gravity_image_horizScale lam hlam E hE,
    area_image_horizScale2D lam hlam W]
  ring

/-! ### Dominated-Convergence Differentiation of `areaVertScale` & `areaHorizScale` -/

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
    have hrad : (1 / 4 : ℝ) ≤ lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2 := by nlinarith
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by norm_num
        _ ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) := Real.sqrt_le_sqrt hrad
    have hnum_nonneg : 0 ≤ lam * (1 - (vZ (νE x)) ^ 2) := by nlinarith
    have hden_pos : 0 < Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_iff₀ hden_pos]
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
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * lam) lam := by simpa using hasDerivAt_pow 2 lam
      simpa using (h1.mul_const (1 - (vZ (νE x)) ^ 2)).add_const ((vZ (νE x)) ^ 2)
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
    simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]; ring
  have h_bound : ∀ᵐ x ∂μM, ∀ lam ∈ Metric.ball (1 : ℝ) (1 / 2), ‖F' lam x‖ ≤ (40 : ℝ) := by
    filter_upwards [hunit] with x hx lam hlam
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hlam_lo : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam).1]
    have hlam_hi : lam < (3 / 2 : ℝ) := by linarith [(abs_lt.mp hlam).2]
    have hnz : (vZ (νE x)) ^ 2 ≤ 1 := vZ_sq_le_one hx
    have hnz0 : 0 ≤ (vZ (νE x)) ^ 2 := sq_nonneg _
    have hlam2 : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hlam4 : (1 / 16 : ℝ) ≤ lam ^ 4 := by nlinarith
    have hrad : (1 / 16 : ℝ) ≤ lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2 := by nlinarith
    have hsq_ge : (1 / 4 : ℝ) ≤
        Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) := by
      calc (1 / 4 : ℝ) = Real.sqrt (1 / 16 : ℝ) := by norm_num
        _ ≤ Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) := Real.sqrt_le_sqrt hrad
    have hnum_nonneg : 0 ≤ lam * (1 - (vZ (νE x)) ^ 2) + 2 * lam ^ 3 * (vZ (νE x)) ^ 2 := by
      have hlam3 : 0 ≤ lam ^ 3 := by positivity
      nlinarith
    have hden_pos : 0 < Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_iff₀ hden_pos]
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
      simp only [F', one_pow, one_mul, sub_add_cancel, Real.sqrt_one, div_one]; ring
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
  filter_upwards with x; ring

/-! ### Theorem 3A & 3B (Vertical Virial, Horizontal Virial, Strict Equipartition) -/

/-- Theorem 3A (Substrate-Independent Vertical Virial, Eq. (17), `eq:thm3a`):
    Derived directly from vertical scaling stationarity on the actual 3D set `d.E`:
    `p_0 |E| = γ ∫_M (1 - ν_z²) dμ_M + 2 Δρ g ∫_E z dV`. -/
theorem theorem_3A_vertical_virial (d : SessileDrop) :
    d.p0 * (volume d.E).toReal =
      d.γ * normalPerpSqIntegral d.μM d.νE + 2 * (d.drho_g * ∫ x in d.E, vZ x) := by
  have : IsFiniteMeasure d.μM := d.hfin
  set V := (volume d.E).toReal
  set Ug := d.drho_g * ∫ x in d.E, vZ x
  have hev : sessileGVertReal d.γ d.drho_g d.p0 d.W_wet d.E d.μM d.νE =ᶠ[nhds (1 : ℝ)]
      sessileGVert d.γ d.p0 V d.W_wet Ug d.μM d.νE := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
    exact sessileGVertReal_eq_sessileGVert d.γ d.drho_g d.p0 d.W_wet d.E d.hE_meas d.μM d.νE lam hlam
  have hstat : deriv (sessileGVert d.γ d.p0 V d.W_wet Ug d.μM d.νE) 1 = 0 := by
    rw [← hev.deriv_eq]; exact d.h_vert_stat
  have hA := hasDerivAt_areaVertScale d.μM d.νE d.hmeas d.hunit
  have hG : HasDerivAt (sessileGVert d.γ d.p0 V d.W_wet Ug d.μM d.νE)
      (d.γ * normalPerpSqIntegral d.μM d.νE + 2 * Ug - d.p0 * V) 1 := by
    have h1 := (hA.const_mul d.γ).sub_const (d.γ * d.W_wet)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * Ug) (2 * Ug) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const Ug
    have h3 : HasDerivAt (fun lam : ℝ => lam * (d.p0 * V)) (d.p0 * V) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (d.p0 * V)
    exact (h1.add h2).sub h3
  have hzero := hG.deriv.symm.trans hstat
  linarith

/-- Horizontal virial derived directly from horizontal dilation stationarity on the actual
    3D set `d.E` and 2D wetted footprint `d.W` (Step 3.2). -/
theorem sessile_horizontal_virial (d : HomogeneousSessileDrop) :
    d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
      2 * d.γ * Real.cos d.θY * (volume d.W).toReal +
      2 * (d.drho_g * ∫ x in d.E, vZ x) - 2 * d.p0 * (volume d.E).toReal = 0 := by
  have : IsFiniteMeasure d.μM := d.hfin
  set V := (volume d.E).toReal
  set A0 := (volume d.W).toReal
  set Ug := d.drho_g * ∫ x in d.E, vZ x
  have hev : sessileGHorizReal d.γ d.drho_g d.p0 d.θY d.E d.W d.μM d.νE =ᶠ[nhds (1 : ℝ)]
      sessileGHoriz d.γ d.p0 V d.θY A0 Ug d.μM d.νE := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
    exact sessileGHorizReal_eq_sessileGHoriz d.γ d.drho_g d.p0 d.θY d.E d.hE_meas d.W d.μM d.νE lam hlam
  have hstat : deriv (sessileGHoriz d.γ d.p0 V d.θY A0 Ug d.μM d.νE) 1 = 0 := by
    rw [← hev.deriv_eq]; exact d.h_horiz_stat
  have hA := hasDerivAt_areaHorizScale d.μM d.νE d.hmeas d.hunit
  have h1 := hA.const_mul d.γ
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.γ * Real.cos d.θY * A0))
      (2 * (d.γ * Real.cos d.θY * A0)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.γ * Real.cos d.θY * A0)
  have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * Ug) (2 * Ug) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const Ug
  have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.p0 * V)) (2 * (d.p0 * V)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.p0 * V)
  have hG : HasDerivAt (sessileGHoriz d.γ d.p0 V d.θY A0 Ug d.μM d.νE)
      (d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
        2 * d.γ * Real.cos d.θY * A0 + 2 * Ug - 2 * d.p0 * V) 1 := by
    have hcomb := ((h1.sub h2).add h3).sub h4
    have hfun : (fun lam : ℝ =>
        d.γ * areaHorizScale d.μM d.νE lam - lam ^ 2 * (d.γ * Real.cos d.θY * A0) +
          lam ^ 2 * Ug - lam ^ 2 * (d.p0 * V)) =
        sessileGHoriz d.γ d.p0 V d.θY A0 Ug d.μM d.νE := rfl
    have hval : d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
          2 * (d.γ * Real.cos d.θY * A0) + 2 * Ug - 2 * (d.p0 * V) =
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
          2 * d.γ * Real.cos d.θY * A0 + 2 * Ug - 2 * d.p0 * V := by ring
    rw [← hfun, ← hval]
    exact hcomb
  exact hG.deriv.symm.trans hstat

/-- Strict positivity `0 < ∫_M (1 - ν_z²) dμ_M` derived from `V = |E| > 0` and the 3D
    divergence theorem `∫_M x_0 ν_x dμ_M = |E|`: a positive-volume drop cannot have a purely
    horizontal free interface (`ν_z² = 1` a.e. forces `ν_x = 0` a.e., contradicting `|E| > 0`). -/
theorem normalPerpSqIntegral_pos_of_div_x
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3) (V : ℝ)
    (hV : 0 < V)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hdiv_x : ∫ x, x 0 * (νE x 0) ∂μM = V) :
    0 < normalPerpSqIntegral μM νE := by
  have hint_nz : Integrable (fun x => (vZ (νE x)) ^ 2) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.pow 2) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_perp : Integrable (fun x => 1 - (vZ (νE x)) ^ 2) μM :=
    (integrable_const (1 : ℝ)).sub hint_nz
  have hnonneg_ae : ∀ᵐ x ∂μM, 0 ≤ 1 - (vZ (νE x)) ^ 2 := by
    filter_upwards [hunit] with x hx
    linarith [vZ_sq_le_one hx]
  have hge0 : 0 ≤ normalPerpSqIntegral μM νE := integral_nonneg_of_ae hnonneg_ae
  rcases hge0.lt_or_eq with hpos | heq0
  · exact hpos
  · exfalso
    have hzero_ae : ∀ᵐ x ∂μM, 1 - (vZ (νE x)) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_perp).mp heq0.symm
    have hnx0 : ∀ᵐ x ∂μM, x 0 * (νE x 0) = 0 := by
      filter_upwards [hunit, hzero_ae] with x hx h1z
      have hsq : (νE x 0) ^ 2 + (νE x 1) ^ 2 + (νE x 2) ^ 2 = 1 := by
        have := norm_sq_vec3 (νE x); rw [hx, one_pow] at this; linarith
      rw [vZ_eq_apply] at h1z
      have h0 : νE x 0 = 0 := by nlinarith [sq_nonneg (νE x 0), sq_nonneg (νE x 1)]
      simp [h0]
    have hint0 : (∫ x, x 0 * (νE x 0) ∂μM) = 0 := by
      rw [integral_congr_ae hnx0, integral_zero]
    linarith

/-- Theorem 3B (Exact All-Bond-Number Equipartition, Eq. (18), `eq:thm3b`):
    On a homogeneous flat plate with a free contact line:
    (1) `p_0 |E| = 2 γ (I_z - cos θ_Y |W|)`,
    (2) `U_grav = F_cap - (3/2) γ ∫_M (1 - ν_z²) dμ_M`, and
    (3) `0 < ∫_M (1 - ν_z²) dμ_M` and `U_grav < F_cap` unconditionally (derived from `|E| > 0`). -/
theorem theorem_3B_equipartition (d : HomogeneousSessileDrop) :
    d.p0 * (volume d.E).toReal =
        2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * (volume d.W).toReal) ∧
      d.drho_g * (∫ x in d.E, vZ x) =
        Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE ∧
      0 < normalPerpSqIntegral d.μM d.νE ∧
      d.drho_g * (∫ x in d.E, vZ x) < Fcap d.γ d.μM d.W_wet := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hvert := theorem_3A_vertical_virial d.toSessileDrop
  have hhoriz := sessile_horizontal_virial d
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral d.μM d.νE d.hmeas d.hunit
  have hγpart : d.γ * normalPerpSqIntegral d.μM d.νE + d.γ * normalZSqIntegral d.μM d.νE =
      d.γ * surfaceArea d.μM := by linear_combination d.γ * hpart
  have hFcap : Fcap d.γ d.μM d.W_wet = d.γ * (surfaceArea d.μM - Real.cos d.θY * (volume d.W).toReal) := by
    simp [Fcap, d.hW_wet]
  have hp0 : d.p0 * (volume d.E).toReal =
      2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * (volume d.W).toReal) := by linarith
  have hUg : d.drho_g * (∫ x in d.E, vZ x) =
      Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE := by linarith
  have hpos := normalPerpSqIntegral_pos_of_div_x d.μM d.νE (volume d.E).toReal d.hV_pos
    d.hmeas d.hunit d.h_div_x
  have hstrict : d.drho_g * (∫ x in d.E, vZ x) < Fcap d.γ d.μM d.W_wet := by
    have hγ := d.hγ; nlinarith
  exact ⟨hp0, hUg, hpos, hstrict⟩

/-! ### 1D Bathtub Lemma, 3D Fiber Rearrangement, and Vertical Slicing (Proved from Scratch) -/

/-- 1D Bathtub / Layer-Cake Inequality: for any measurable set `S ⊆ (0, ∞)` of finite
    Lebesgue measure with `∫_S z dz < ∞`, `|S|² / 2 ≤ ∫_S z dz`. -/
theorem bathtub_1D (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi (0 : ℝ))
    (hS_fin : volume S ≠ ⊤) (hint : IntegrableOn id S volume) :
    ((volume S).toReal) ^ 2 / 2 ≤ ∫ z in S, z := by
  set h := (volume S).toReal
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hvol_Ioc : volume (Set.Ioc (0 : ℝ) h) = volume S := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hS_fin]
  have hA_meas : MeasurableSet (S ∩ Set.Ioc 0 h) := hS_meas.inter measurableSet_Ioc
  have hB_meas : MeasurableSet (S \ Set.Ioc 0 h) := hS_meas.diff measurableSet_Ioc
  have hC_meas : MeasurableSet (Set.Ioc 0 h \ S) := measurableSet_Ioc.diff hS_meas
  have hA_fin : volume (S ∩ Set.Ioc 0 h) ≠ ⊤ :=
    ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left)
  have hB_fin : volume (S \ Set.Ioc 0 h) ≠ ⊤ :=
    ne_top_of_le_ne_top hS_fin (measure_mono Set.sdiff_subset)
  have hC_fin : volume (Set.Ioc 0 h \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (hvol_Ioc ▸ hS_fin) (measure_mono Set.sdiff_subset)
  have hdisj1 : Disjoint (S ∩ Set.Ioc 0 h) (S \ Set.Ioc 0 h) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hdisj2 : Disjoint (S ∩ Set.Ioc 0 h) (Set.Ioc 0 h \ S) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_left
  have hvol_eq : volume (S \ Set.Ioc 0 h) = volume (Set.Ioc 0 h \ S) := by
    have h1 : volume S = volume (S ∩ Set.Ioc 0 h) + volume (S \ Set.Ioc 0 h) := by
      rw [← measure_union hdisj1 hB_meas, Set.inter_union_sdiff]
    have h2 : volume (Set.Ioc 0 h) = volume (S ∩ Set.Ioc 0 h) + volume (Set.Ioc 0 h \ S) := by
      rw [← measure_union hdisj2 hC_meas, Set.inter_comm S, Set.inter_union_sdiff]
    rw [hvol_Ioc] at h2
    exact (ENNReal.add_right_inj hA_fin).mp (h1.symm.trans h2)
  have hint_A : IntegrableOn id (S ∩ Set.Ioc 0 h) volume := hint.mono_set Set.inter_subset_left
  have hint_B : IntegrableOn id (S \ Set.Ioc 0 h) volume := hint.mono_set Set.sdiff_subset
  have hint_Ioc : IntegrableOn id (Set.Ioc 0 h) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_C : IntegrableOn id (Set.Ioc 0 h \ S) volume := hint_Ioc.mono_set Set.sdiff_subset
  have hS_split : (∫ z in S, z) =
      (∫ z in S ∩ Set.Ioc 0 h, z) + (∫ z in S \ Set.Ioc 0 h, z) := by
    have hunion : S = (S ∩ Set.Ioc 0 h) ∪ (S \ Set.Ioc 0 h) := (Set.inter_union_sdiff S _).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj1 hB_meas hint_A hint_B
  have hIoc_split : (∫ z in Set.Ioc 0 h, z) =
      (∫ z in S ∩ Set.Ioc 0 h, z) + (∫ z in Set.Ioc 0 h \ S, z) := by
    have hunion : Set.Ioc 0 h = (S ∩ Set.Ioc 0 h) ∪ (Set.Ioc 0 h \ S) := by
      rw [Set.inter_comm, Set.inter_union_sdiff]
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj2 hC_meas hint_A hint_C
  have hB_ge : h * (volume (S \ Set.Ioc 0 h)).toReal ≤ ∫ z in S \ Set.Ioc 0 h, z := by
    have hconst : (∫ _ in S \ Set.Ioc 0 h, h) = h * (volume (S \ Set.Ioc 0 h)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const hB_fin) hint_B hB_meas ?_
    intro z hz
    have hz_pos : 0 < z := hS_pos hz.1
    by_contra hlt
    push Not at hlt
    exact hz.2 ⟨hz_pos, hlt.le⟩
  have hC_le : (∫ z in Set.Ioc 0 h \ S, z) ≤ h * (volume (Set.Ioc 0 h \ S)).toReal := by
    have hconst : (∫ _ in Set.Ioc 0 h \ S, h) = h * (volume (Set.Ioc 0 h \ S)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on hint_C (integrableOn_const hC_fin) hC_meas ?_
    intro z hz
    exact hz.1.2
  have hIoc_val : (∫ z in Set.Ioc 0 h, z) = h ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hh0]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
      intro u _
      have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      convert hp using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 h)]
    ring
  rw [hvol_eq] at hB_ge
  linarith

/-- Measurability of `projectedSupport E` for a measurable set `E ⊂ ℝ³`. -/
lemma measurableSet_projectedSupport (E : Set Vec3) (hE : MeasurableSet E) :
    MeasurableSet (projectedSupport E) := by
  have hmeas_h : Measurable (fiberHeight E) := by
    unfold fiberHeight
    refine ENNReal.measurable_toReal.comp ?_
    have hpre : MeasurableSet (vec3Split.symm ⁻¹' E) := vec3Split.symm.measurable hE
    have hprod := measurable_measure_prodMk_left hpre (ν := (volume : Measure ℝ))
    have hfun : (fun xy : Vec2 => volume {z : ℝ | vec3Pack xy z ∈ E}) =
        fun xy : Vec2 => volume (Prod.mk xy ⁻¹' (vec3Split.symm ⁻¹' E)) := by
      ext xy; congr 1; ext z; simp [vec3Split_symm_apply]
    rw [hfun]
    exact hprod
  exact measurableSet_lt measurable_const hmeas_h

/-- Fubini volume formula: `|E| = ∫_{S_proj(E)} h(x, y) dA`, and positivity `0 < A_proj`
    whenever `0 < |E| < ∞` and `|S_proj(E)| < ∞`. -/
theorem volume_eq_integral_fiberHeight (E : Set Vec3) (hE : MeasurableSet E)
    (hE_fin : volume E ≠ ⊤) :
    IntegrableOn (fiberHeight E) (projectedSupport E) volume ∧
      (volume E).toReal = ∫ xy in projectedSupport E, fiberHeight E xy := by
  let E' : Set (Vec2 × ℝ) := vec3Split.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := vec3Split.symm.measurable hE
  have hvol_E : volume E = volume E' := by
    have hmp := volume_preserving_vec3Split.symm
    simpa [E'] using (hmp.measure_preimage hE.nullMeasurableSet).symm
  have hE'_fin : volume E' ≠ ⊤ := hvol_E ▸ hE_fin
  have hf_meas : Measurable (fun xy : Vec2 => volume (Prod.mk xy ⁻¹' E')) :=
    measurable_measure_prodMk_left hE'_meas
  have htonelli : volume E' = ∫⁻ xy, volume (Prod.mk xy ⁻¹' E') := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hE'_meas]
  have hlt_top : (∫⁻ xy, volume (Prod.mk xy ⁻¹' E')) < ⊤ := htonelli ▸ hE'_fin.lt_top
  have hfib_fin : ∀ᵐ xy ∂(volume : Measure Vec2), volume (Prod.mk xy ⁻¹' E') ≠ ⊤ :=
    ae_lt_top hf_meas hlt_top.ne |>.mono fun _ h => h.ne
  have hfib_eq : ∀ xy : Vec2, fiberHeight E xy = (volume (Prod.mk xy ⁻¹' E')).toReal := by
    intro xy
    unfold fiberHeight
    congr 2
    ext z
    simp [E', vec3Split_symm_apply]
  have hint_all : Integrable (fiberHeight E) volume := by
    refine ⟨(ENNReal.measurable_toReal.comp hf_meas).aestronglyMeasurable.congr
      (ae_of_all _ fun xy => (hfib_eq xy).symm), ?_⟩
    have hfi : HasFiniteIntegral (fun xy => fiberHeight E xy) volume :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun xy => ENNReal.toReal_nonneg)).mpr <| by
        change (∫⁻ xy, ENNReal.ofReal (fiberHeight E xy)) < ⊤
        have hcongr : (∫⁻ xy, ENNReal.ofReal (fiberHeight E xy)) =
            ∫⁻ xy, volume (Prod.mk xy ⁻¹' E') := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfib_fin] with xy hfin
          rw [hfib_eq xy, ENNReal.ofReal_toReal hfin]
        rw [hcongr]
        exact hlt_top
    exact hfi
  have hV_all : (volume E).toReal = ∫ xy, fiberHeight E xy := by
    rw [hvol_E, htonelli]
    have h1 : (∫ xy, fiberHeight E xy) = (∫⁻ xy, ENNReal.ofReal (fiberHeight E xy)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun xy => ENNReal.toReal_nonneg) hint_all.aestronglyMeasurable
    rw [h1]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfib_fin] with xy hfin
    rw [hfib_eq xy, ENNReal.ofReal_toReal hfin]
  have hS_eq : (∫ xy in projectedSupport E, fiberHeight E xy) = ∫ xy, fiberHeight E xy := by
    rw [← integral_indicator (measurableSet_projectedSupport E hE)]
    congr 1
    ext xy
    by_cases h : xy ∈ projectedSupport E
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      simp only [projectedSupport, Set.mem_ofPred_eq, not_lt] at h
      exact (le_antisymm h ENNReal.toReal_nonneg).symm
  exact ⟨hint_all.integrableOn, hV_all.trans hS_eq.symm⟩

/-- Positivity `0 < A_proj = |S_proj(E)|` proved directly from `0 < |E| < ∞` via Fubini. -/
theorem projectedSupport_pos (E : Set Vec3) (hE : MeasurableSet E)
    (hE_fin : volume E ≠ ⊤) (hV_pos : 0 < (volume E).toReal)
    (hS_fin : volume (projectedSupport E) ≠ ⊤) :
    0 < (volume (projectedSupport E)).toReal := by
  have hge0 : 0 ≤ (volume (projectedSupport E)).toReal := ENNReal.toReal_nonneg
  rcases hge0.lt_or_eq with hpos | h0
  · exact hpos
  · exfalso
    have hvol0 : volume (projectedSupport E) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hS_fin
    have hV := (volume_eq_integral_fiberHeight E hE hE_fin).2
    rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure] at hV
    linarith

/-- **3D Fiber Rearrangement & Cauchy–Schwarz Lower Bound (Proved from Scratch in Lean,
    Zero External Axioms):** for any measurable 3D set `E ⊂ {z > 0}` with `0 < |E| < ∞`,
    `∫_E z dV < ∞`, and `|S_proj(E)| < ∞`,
    `Δρ g |E|² / (2 |S_proj(E)|) ≤ Δρ g ∫_E z dV`. -/
theorem fiber_rearrangement_lower_bound (drho_g : ℝ) (hg : 0 ≤ drho_g)
    (E : Set Vec3) (hE : MeasurableSet E) (hE_pos : E ⊆ {x : Vec3 | 0 < vZ x})
    (hE_fin : volume E ≠ ⊤) (hV_pos : 0 < (volume E).toReal)
    (hz_int : IntegrableOn vZ E volume)
    (hS_fin : volume (projectedSupport E) ≠ ⊤) :
    drho_g * ((volume E).toReal) ^ 2 / (2 * (volume (projectedSupport E)).toReal) ≤
      drho_g * (∫ x in E, vZ x) := by
  have hA_pos : 0 < (volume (projectedSupport E)).toReal :=
    projectedSupport_pos E hE hE_fin hV_pos hS_fin
  have hmain : ((volume E).toReal) ^ 2 / (2 * (volume (projectedSupport E)).toReal) ≤
      ∫ x in E, vZ x := by
    let E' : Set (Vec2 × ℝ) := vec3Split.symm ⁻¹' E
    have hE'_meas : MeasurableSet E' := vec3Split.symm.measurable hE
    have hmp := volume_preserving_vec3Split.symm
    have hchg_int : (∫ x in E, vZ x) = ∫ p in E', p.2 := by
      have h1 := hmp.setIntegral_preimage_emb vec3Split.symm.measurableEmbedding vZ E
      rw [← h1]
      refine setIntegral_congr_fun hE'_meas ?_
      intro p _
      show vZ (vec3Split.symm p) = p.2
      rw [vec3Split_symm_apply, vZ_eq_apply]; rfl
    have hz_int' : IntegrableOn (fun p : Vec2 × ℝ => p.2) E' volume := by
      have h1 := (hmp.integrableOn_comp_preimage vec3Split.symm.measurableEmbedding (s := E) (f := vZ)).mpr hz_int
      refine h1.congr_fun ?_ hE'_meas
      intro p _
      show vZ (vec3Split.symm p) = p.2
      rw [vec3Split_symm_apply, vZ_eq_apply]; rfl
    have hE'_ind : Integrable (E'.indicator (fun p : Vec2 × ℝ => p.2)) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod, integrable_indicator_iff hE'_meas]
    have hfub := integral_prod (f := E'.indicator (fun p : Vec2 × ℝ => p.2)) hE'_ind
    have hfub_eq : (∫ p in E', p.2) = ∫ xy, ∫ z in Prod.mk xy ⁻¹' E', z := by
      rw [← integral_indicator hE'_meas, Measure.volume_eq_prod, hfub]
      congr 1
      ext xy
      have hfib_meas : MeasurableSet (Prod.mk xy ⁻¹' E') := measurable_prodMk_left hE'_meas
      rw [← integral_indicator hfib_meas]
      congr 1
    have hfib_int : ∀ᵐ xy ∂(volume : Measure Vec2),
        IntegrableOn id (Prod.mk xy ⁻¹' E') volume := by
      filter_upwards [hE'_ind.prod_right_ae] with xy hxy
      have hfib_meas : MeasurableSet (Prod.mk xy ⁻¹' E') := measurable_prodMk_left hE'_meas
      rw [← integrable_indicator_iff hfib_meas]
      refine hxy.congr (ae_of_all _ fun z => ?_)
      by_cases hz : (xy, z) ∈ E' <;> simp [hz]
    have hE'_fin : volume E' ≠ ⊤ := by
      have hvol : volume E = volume E' := by
        simpa [E'] using (hmp.measure_preimage hE.nullMeasurableSet).symm
      exact hvol ▸ hE_fin
    have htonelli : volume E' = ∫⁻ xy, volume (Prod.mk xy ⁻¹' E') := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hE'_meas]
    have hfib_fin : ∀ᵐ xy ∂(volume : Measure Vec2), volume (Prod.mk xy ⁻¹' E') ≠ ⊤ :=
      ae_lt_top (measurable_measure_prodMk_left hE'_meas) (htonelli ▸ hE'_fin.lt_top).ne |>.mono
        fun _ h => h.ne
    have hfib_eq : ∀ xy : Vec2, fiberHeight E xy = (volume (Prod.mk xy ⁻¹' E')).toReal := by
      intro xy; unfold fiberHeight; congr 2; ext z; simp [E', vec3Split_symm_apply]
    have hbt_ae : ∀ᵐ xy ∂(volume : Measure Vec2),
        (fiberHeight E xy) ^ 2 / 2 ≤ ∫ z in Prod.mk xy ⁻¹' E', z := by
      filter_upwards [hfib_fin, hfib_int] with xy hfin hint_xy
      rw [hfib_eq xy]
      refine bathtub_1D (Prod.mk xy ⁻¹' E') (measurable_prodMk_left hE'_meas) ?_ hfin hint_xy
      intro z hz
      have hmem : vec3Pack xy z ∈ E := by simpa [E', vec3Split_symm_apply] using hz
      have hpos := hE_pos hmem
      rw [Set.mem_ofPred_eq, vZ_eq_apply] at hpos
      simpa [vec3Pack] using hpos
    have hint_g : Integrable (fun xy => ∫ z in Prod.mk xy ⁻¹' E', z) volume := by
      have h1 := hE'_ind.integral_prod_left
      refine h1.congr (ae_of_all _ fun xy => ?_)
      show (∫ y, E'.indicator (fun p => p.2) (xy, y)) = ∫ z in Prod.mk xy ⁻¹' E', z
      have hfib_meas : MeasurableSet (Prod.mk xy ⁻¹' E') := measurable_prodMk_left hE'_meas
      rw [← integral_indicator hfib_meas]
      congr 1
    have hmeas_h : Measurable (fiberHeight E) := by
      unfold fiberHeight
      refine ENNReal.measurable_toReal.comp ?_
      have hfun : (fun xy : Vec2 => volume {z : ℝ | vec3Pack xy z ∈ E}) =
          fun xy : Vec2 => volume (Prod.mk xy ⁻¹' E') := by
        ext xy; congr 1; ext z; simp [E', vec3Split_symm_apply]
      rw [hfun]
      exact measurable_measure_prodMk_left hE'_meas
    have hint_h2 : Integrable (fun xy => (fiberHeight E xy) ^ 2 / 2) volume := by
      refine Integrable.mono' hint_g ((hmeas_h.pow_const 2).div_const 2).aestronglyMeasurable ?_
      filter_upwards [hbt_ae] with xy hxy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hxy
    have hstep1 : (∫ xy in projectedSupport E, (fiberHeight E xy) ^ 2 / 2) ≤ ∫ x in E, vZ x := by
      rw [hchg_int, hfub_eq]
      have hle_all : (∫ xy, (fiberHeight E xy) ^ 2 / 2) ≤ ∫ xy, ∫ z in Prod.mk xy ⁻¹' E', z :=
        integral_mono_ae hint_h2 hint_g hbt_ae
      have hrest : (∫ xy in projectedSupport E, (fiberHeight E xy) ^ 2 / 2) ≤
          ∫ xy, (fiberHeight E xy) ^ 2 / 2 :=
        setIntegral_le_integral hint_h2 (ae_of_all _ fun _ => by positivity)
      exact le_trans hrest hle_all
    -- Cauchy--Schwarz on `S_proj(E)`: `0 ≤ ∫_{S_proj} (h - V / A_proj)²`
    set S := projectedSupport E
    set V := (volume E).toReal
    set A := (volume S).toReal
    have hS_meas : MeasurableSet S := measurableSet_projectedSupport E hE
    have hVf := volume_eq_integral_fiberHeight E hE hE_fin
    have hint_hS : IntegrableOn (fiberHeight E) S volume := hVf.1
    have hint_h2S : IntegrableOn (fun xy => (fiberHeight E xy) ^ 2) S volume := by
      have h2 : IntegrableOn (fun xy => 2 * ((fiberHeight E xy) ^ 2 / 2)) S volume :=
        (hint_h2.integrableOn (s := S)).const_mul (2 : ℝ)
      refine h2.congr (ae_of_all _ fun xy => by ring)
    have hcs_nonneg : 0 ≤ ∫ xy in S, (fiberHeight E xy - V / A) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : (∫ xy in S, (fiberHeight E xy - V / A) ^ 2) =
        (∫ xy in S, (fiberHeight E xy) ^ 2) - 2 * (V / A) * (∫ xy in S, fiberHeight E xy) +
          (V / A) ^ 2 * A := by
      have hfun : (fun xy => (fiberHeight E xy - V / A) ^ 2) =
          fun xy => ((fiberHeight E xy) ^ 2 - (2 * (V / A)) * fiberHeight E xy) + (V / A) ^ 2 := by
        ext xy; ring
      have hsub_int : IntegrableOn (fun xy => (fiberHeight E xy) ^ 2 - (2 * (V / A)) * fiberHeight E xy) S volume :=
        hint_h2S.sub (hint_hS.const_mul (2 * (V / A)))
      rw [hfun, integral_add hsub_int (integrableOn_const hS_fin),
        integral_sub hint_h2S (hint_hS.const_mul (2 * (V / A))), integral_const_mul, setIntegral_const,
        smul_eq_mul, Measure.real, mul_comm A]
    rw [hexpand, ← hVf.2] at hcs_nonneg
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hsimp : -2 * (V / A) * V + (V / A) ^ 2 * A = -(V ^ 2 / A) := by
      field_simp [hA_ne]; ring
    have hcs : V ^ 2 / A ≤ ∫ xy in S, (fiberHeight E xy) ^ 2 := by linarith
    have hhalf : (∫ xy in S, (fiberHeight E xy) ^ 2 / 2) =
        (∫ xy in S, (fiberHeight E xy) ^ 2) / 2 := by
      simpa [div_eq_mul_inv] using (integral_mul_const (2 : ℝ)⁻¹ (fun xy => (fiberHeight E xy) ^ 2))
    have hV2 : V ^ 2 / (2 * A) = (V ^ 2 / A) / 2 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain hg
  have hrew : drho_g * (((volume E).toReal) ^ 2 / (2 * (volume (projectedSupport E)).toReal)) =
      drho_g * ((volume E).toReal) ^ 2 / (2 * (volume (projectedSupport E)).toReal) := by ring
  linarith

/-- **1D Fiber Frontier Multiplicity Lemma (Step 3.3, proved from scratch in Lean):**
    If `F ⊆ (0, Zmax]` has strictly positive 1D Lebesgue measure (`0 < (volume F).toReal`), then:
    (1) `sSup F > 0` belongs to `frontier F ∩ (0, ∞)`, giving at least 1 boundary point;
    (2) if additionally `0 ∉ closure F`, then `0 < sInf F < sSup F` are two distinct points in
        `frontier F ∩ (0, ∞)`, giving at least 2 boundary points. -/
lemma fiber_frontier_multiplicity_1D (F : Set ℝ) (Zmax : ℝ)
    (hF_pos : F ⊆ Set.Ioi (0 : ℝ)) (hF_bdd : ∀ z ∈ F, z ≤ Zmax)
    (hF_vol : 0 < (volume F).toReal) :
    (sSup F ∈ frontier F ∩ Set.Ioi (0 : ℝ)) ∧
    ((0 : ℝ) ∉ closure F →
      sInf F ∈ frontier F ∩ Set.Ioi (0 : ℝ) ∧ sInf F < sSup F) := by
  have hF_ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hF_vol
  have hF_bddAbove : BddAbove F := ⟨Zmax, fun z hz => hF_bdd z hz⟩
  have hF_bddBelow : BddBelow F := ⟨0, fun z hz => (hF_pos hz).le⟩
  have hsup_mem_cl : sSup F ∈ closure F := csSup_mem_closure hF_ne hF_bddAbove
  have hinf_mem_cl : sInf F ∈ closure F := csInf_mem_closure hF_ne hF_bddBelow
  have hinf_lt_sup : sInf F < sSup F := by
    by_contra hle
    push Not at hle
    have hsub : F ⊆ {sSup F} := fun z hz => by
      have h1 : sInf F ≤ z := csInf_le hF_bddBelow hz
      have h2 : z ≤ sSup F := le_csSup hF_bddAbove hz
      simp only [Set.mem_singleton_iff]
      linarith
    have hzero : volume F = 0 := measure_mono_null hsub (by simp)
    simp [hzero] at hF_vol
  have hinf_nonneg : 0 ≤ sInf F := le_csInf hF_ne fun z hz => (hF_pos hz).le
  have hsup_pos : 0 < sSup F := lt_of_le_of_lt hinf_nonneg hinf_lt_sup
  have hsup_not_int : sSup F ∉ interior F := by
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have hmem : sSup F + ε / 2 ∈ F := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show sSup F + ε / 2 - sSup F = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith)
    have hle := le_csSup hF_bddAbove hmem
    linarith
  have hinf_not_int : sInf F ∉ interior F := by
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have hmem : sInf F - ε / 2 ∈ F := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show sInf F - ε / 2 - sInf F = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    have hge := csInf_le hF_bddBelow hmem
    linarith
  refine ⟨⟨⟨hsup_mem_cl, hsup_not_int⟩, hsup_pos⟩, ?_⟩
  intro h0_not_cl
  have hinf_pos : 0 < sInf F := lt_of_le_of_ne hinf_nonneg fun heq => h0_not_cl (heq ▸ hinf_mem_cl)
  exact ⟨⟨⟨hinf_mem_cl, hinf_not_int⟩, hinf_pos⟩, hinf_lt_sup⟩

/-- **Vertical Slicing Multiplicity Bound (`|W| + 2 |S_proj \ W| ≤ ∫_M |ν_z| dμ_M`):**
    proved in Lean from Federer's projection coarea formula `h_proj_coarea` and
    `fiber_frontier_multiplicity_1D`. -/
lemma vertical_slicing_abs_normal_bound (m : GlobalSessileMinimizer) :
    (volume m.W).toReal + 2 * ((volume (projectedSupport m.E)).toReal - (volume m.W).toReal) ≤
      ∫ x, |vZ (m.νE x)| ∂m.μM := by
  have : IsFiniteMeasure m.μM := m.hfin
  rcases m.hE_bdd with ⟨Zmax, hZmax⟩
  rcases m.h_proj_coarea with ⟨mult, hmult_int, hmult_card, hcoarea⟩
  set S := projectedSupport m.E
  have hW1 : ∀ xy ∈ m.W, (1 : ℝ) ≤ mult xy := by
    intro xy hxyW
    have hxyS : xy ∈ S := m.hW_sub hxyW
    have hF_pos : {z : ℝ | vec3Pack xy z ∈ m.E} ⊆ Set.Ioi (0 : ℝ) := by
      intro z hz
      have h := m.hE_pos hz
      simpa [vZ_eq_apply, vec3Pack] using h
    have hF_bdd : ∀ z ∈ {z : ℝ | vec3Pack xy z ∈ m.E}, z ≤ Zmax := by
      intro z hz
      have h := hZmax _ hz
      simpa [vZ_eq_apply, vec3Pack] using h
    have h1 := (fiber_frontier_multiplicity_1D _ Zmax hF_pos hF_bdd hxyS).1
    have hcard := hmult_card xy hxyS {sSup {z : ℝ | vec3Pack xy z ∈ m.E}} (by
      intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; rwa [hz])
    simpa using hcard
  have hSW2 : ∀ xy ∈ S \ m.W, (2 : ℝ) ≤ mult xy := by
    intro xy ⟨hxyS, hxy_notW⟩
    have hF_pos : {z : ℝ | vec3Pack xy z ∈ m.E} ⊆ Set.Ioi (0 : ℝ) := by
      intro z hz
      have h := m.hE_pos hz
      simpa [vZ_eq_apply, vec3Pack] using h
    have hF_bdd : ∀ z ∈ {z : ℝ | vec3Pack xy z ∈ m.E}, z ≤ Zmax := by
      intro z hz
      have h := hZmax _ hz
      simpa [vZ_eq_apply, vec3Pack] using h
    have h12 := fiber_frontier_multiplicity_1D _ Zmax hF_pos hF_bdd hxyS
    have h2 := h12.2 (m.hW_trace xy hxy_notW)
    set zmin := sInf {z : ℝ | vec3Pack xy z ∈ m.E}
    set zmax := sSup {z : ℝ | vec3Pack xy z ∈ m.E}
    have hcard := hmult_card xy hxyS ({zmin, zmax} : Finset ℝ) (by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact h2.1
      · exact h12.1)
    have hne : zmin ≠ zmax := h2.2.ne
    rw [Finset.card_pair hne] at hcard
    simpa using hcard
  have hS_meas : MeasurableSet S := measurableSet_projectedSupport m.E m.hE_meas
  have hW_fin : volume m.W ≠ ⊤ := ne_top_of_le_ne_top m.hS_fin (measure_mono m.hW_sub)
  have hSW_meas : MeasurableSet (S \ m.W) := hS_meas.diff m.hW_meas
  have hSW_fin : volume (S \ m.W) ≠ ⊤ := ne_top_of_le_ne_top m.hS_fin (measure_mono Set.sdiff_subset)
  have hS_split : (∫ xy in S, mult xy) =
      (∫ xy in m.W, mult xy) + (∫ xy in S \ m.W, mult xy) := by
    have hunion : S = m.W ∪ (S \ m.W) := (Set.union_sdiff_cancel m.hW_sub).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_right hSW_meas
      (hmult_int.mono_set m.hW_sub) (hmult_int.mono_set Set.sdiff_subset)
  have hW_ge : (volume m.W).toReal ≤ ∫ xy in m.W, mult xy := by
    have hc : (∫ _ in m.W, (1 : ℝ)) = (volume m.W).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const hW_fin) (hmult_int.mono_set m.hW_sub) m.hW_meas hW1
  have hSW_ge : 2 * (volume (S \ m.W)).toReal ≤ ∫ xy in S \ m.W, mult xy := by
    have hc : (∫ _ in S \ m.W, (2 : ℝ)) = 2 * (volume (S \ m.W)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const hSW_fin) (hmult_int.mono_set Set.sdiff_subset) hSW_meas hSW2
  have hvol_split : (volume S).toReal = (volume m.W).toReal + (volume (S \ m.W)).toReal := by
    have hunion : S = m.W ∪ (S \ m.W) := (Set.union_sdiff_cancel m.hW_sub).symm
    have h1 : volume S = volume m.W + volume (S \ m.W) := by
      conv_lhs => rw [hunion]
      exact measure_union disjoint_sdiff_self_right hSW_meas
    rw [h1, ENNReal.toReal_add hW_fin hSW_fin]
  linarith

/-- **Vertical Slicing Lower Bound (`F_cap ≥ γ (1 - cos θ_Y) A_proj`):** proved in Lean from
    Federer's orthogonal-projection coarea formula `h_proj_coarea` together with the proved
    1D fiber-frontier multiplicity bounds (`1` on `W`, `2` on `S_proj \ W`). -/
theorem vertical_slicing_lower_bound (m : GlobalSessileMinimizer) :
    m.γ * (1 - Real.cos m.θY) * (volume (projectedSupport m.E)).toReal ≤
      Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal) := by
  have : IsFiniteMeasure m.μM := m.hfin
  set S := projectedSupport m.E
  have hM_ge_abs : (∫ x, |vZ (m.νE x)| ∂m.μM) ≤ surfaceArea m.μM := by
    unfold surfaceArea
    have hint_abs : Integrable (fun x => |vZ (m.νE x)|) m.μM := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) m.hmeas.norm ?_
      filter_upwards [m.hunit] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      have := abs_vZ_le_norm (m.νE x); linarith
    refine integral_mono_ae hint_abs (integrable_const (1 : ℝ)) ?_
    filter_upwards [m.hunit] with x hx
    have := abs_vZ_le_norm (m.νE x); linarith
  have hW_le_S : (volume m.W).toReal ≤ (volume S).toReal :=
    ENNReal.toReal_mono m.hS_fin (measure_mono m.hW_sub)
  have hM_ge : (volume m.W).toReal + 2 * ((volume S).toReal - (volume m.W).toReal) ≤ surfaceArea m.μM :=
    le_trans (vertical_slicing_abs_normal_bound m) hM_ge_abs
  have h1pcos : 0 ≤ 1 + Real.cos m.θY := by linarith [Real.neg_one_le_cos m.θY]
  have hcap : (1 - Real.cos m.θY) * (volume S).toReal ≤
      surfaceArea m.μM - Real.cos m.θY * (volume m.W).toReal := by
    nlinarith
  unfold Fcap
  have hγ := m.hγ
  nlinarith

/-! ### Constructed 3D Spherical Cap & Circular Cylinder Trial Shapes (Exact Volume & Energy) -/

/-- Helper identity: `1 - cos θ = 2 sin²(θ / 2)`. -/
lemma one_sub_cos_eq_two_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [hcos, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Positivity of the Winterbottom cubic factor `2 - 3 cos θ + cos³ θ = (1 - cos θ)² (2 + cos θ) > 0`
    for `θ ∈ (0, π)`. -/
lemma cubic_cap_factor_pos (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < 2 - 3 * Real.cos θ + (Real.cos θ) ^ 3 := by
  have hfact : 2 - 3 * Real.cos θ + (Real.cos θ) ^ 3 = (1 - Real.cos θ) ^ 2 * (2 + Real.cos θ) := by
    ring
  rw [hfact]
  have h1m : 0 < 1 - Real.cos θ := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    have : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have h2p : 0 < 2 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  positivity

/-- Exact 3D volume of the constructed spherical cap `sphericalCapSet R θ_Y`:
    `|E_cap(R, θ_Y)| = (π R³ / 3)(2 - 3 cos θ_Y + cos³ θ_Y)`. -/
theorem volume_sphericalCapSet (R θY : ℝ) (hR : 0 < R) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) :
    (volume (sphericalCapSet R θY)).toReal =
      (Real.pi * R ^ 3 / 3) * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) := by
  let S' : Set (Vec2 × ℝ) := vec3Split.symm ⁻¹' sphericalCapSet R θY
  have hcap_meas : MeasurableSet (sphericalCapSet R θY) := by
    unfold sphericalCapSet
    have hm0 : Measurable (fun x : Vec3 => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
    have hm1 : Measurable (fun x : Vec3 => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
    have hm2 : Measurable (fun x : Vec3 => x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
    exact (measurableSet_lt measurable_const hm2).inter
      (measurableSet_lt (((hm0.pow_const 2).add (hm1.pow_const 2)).add
        ((hm2.add measurable_const).pow_const 2)) measurable_const)
  have hS'_meas : MeasurableSet S' := vec3Split.symm.measurable hcap_meas
  have hvol_eq : volume (sphericalCapSet R θY) = volume S' := by
    simpa [S'] using (volume_preserving_vec3Split.symm.measure_preimage hcap_meas.nullMeasurableSet).symm
  have htonelli : volume S' = ∫⁻ z, volume {xy : Vec2 | (xy, z) ∈ S'} := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS'_meas]
    rfl
  set H := R * (1 - Real.cos θY)
  have h1m : 0 < 1 - Real.cos θY := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    have : 0 < Real.sin (θY / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hH_pos : 0 < H := mul_pos hR h1m
  have hslice : ∀ z : ℝ,
      volume {xy : Vec2 | (xy, z) ∈ S'} =
        if 0 < z ∧ z < H then ENNReal.ofReal (Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2)) else 0 := by
    intro z
    by_cases hz : 0 < z ∧ z < H
    · simp only [hz, and_self, ↓reduceIte]
      have hrad : 0 ≤ R ^ 2 - (z + R * Real.cos θY) ^ 2 := by
        have hlo : -R ≤ z + R * Real.cos θY := by nlinarith [Real.neg_one_le_cos θY]
        have hhi : z + R * Real.cos θY ≤ R := by nlinarith
        nlinarith
      have hset : {xy : Vec2 | (xy, z) ∈ S'} =
          {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < (Real.sqrt (R ^ 2 - (z + R * Real.cos θY) ^ 2)) ^ 2} := by
        ext xy
        rw [Real.sq_sqrt hrad]
        have hmem : (xy, z) ∈ S' ↔ 0 < z ∧ xy 0 ^ 2 + xy 1 ^ 2 + (z + R * Real.cos θY) ^ 2 < R ^ 2 := by
          change vec3Split.symm (xy, z) ∈ sphericalCapSet R θY ↔ _
          rw [vec3Split_symm_apply]
          rfl
        simp only [Set.mem_ofPred_eq, hmem, hz.1, true_and]
        constructor <;> intro h <;> linarith
      rw [hset, volume_disk2D _ (Real.sqrt_nonneg _), Real.sq_sqrt hrad]
    · simp only [hz, ↓reduceIte]
      have hempty : {xy : Vec2 | (xy, z) ∈ S'} = ∅ := by
        ext xy
        have hmem : (xy, z) ∈ S' ↔ 0 < z ∧ xy 0 ^ 2 + xy 1 ^ 2 + (z + R * Real.cos θY) ^ 2 < R ^ 2 := by
          change vec3Split.symm (xy, z) ∈ sphericalCapSet R θY ↔ _
          rw [vec3Split_symm_apply]
          rfl
        simp only [Set.mem_ofPred_eq, hmem, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz0 hball
        have hlt : (z + R * Real.cos θY) ^ 2 < R ^ 2 := by
          nlinarith [sq_nonneg (xy 0), sq_nonneg (xy 1)]
        have hupper : z + R * Real.cos θY < R := by nlinarith
        exact hz ⟨hz0, by linarith⟩
      rw [hempty, measure_empty]
  have hlint : (∫⁻ z, volume {xy : Vec2 | (xy, z) ∈ S'}) =
      ENNReal.ofReal (∫ z in (0 : ℝ)..H, Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2)) := by
    have hcont : Continuous (fun z : ℝ => Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2)) := by
      continuity
    have hnn : ∀ z ∈ Set.Ioo (0 : ℝ) H, 0 ≤ Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2) := by
      intro z hz
      have hlo : -R ≤ z + R * Real.cos θY := by nlinarith [hz.1, Real.neg_one_le_cos θY]
      have hhi : z + R * Real.cos θY ≤ R := by nlinarith [hz.2]
      have : 0 ≤ R ^ 2 - (z + R * Real.cos θY) ^ 2 := by nlinarith
      exact mul_nonneg Real.pi_pos.le this
    have hrew : (∫⁻ z, volume {xy : Vec2 | (xy, z) ∈ S'}) =
        ∫⁻ z in Set.Ioo (0 : ℝ) H, ENNReal.ofReal (Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2)) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext z
      rw [hslice z]
      by_cases hz : 0 < z ∧ z < H
      · rw [Set.indicator_of_mem hz]; simp only [hz, and_self, ↓reduceIte]
      · rw [Set.indicator_of_notMem hz]; simp only [hz, ↓reduceIte]
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnn)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH_pos.le]
  have hval : (∫ z in (0 : ℝ)..H, Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2)) =
      (Real.pi * R ^ 3 / 3) * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) H,
        HasDerivAt (fun t : ℝ => Real.pi * (R ^ 2 * t - (t + R * Real.cos θY) ^ 3 / 3))
          (Real.pi * (R ^ 2 - (u + R * Real.cos θY) ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => R ^ 2 * t) (R ^ 2) u := by
        simpa using (hasDerivAt_id u).const_mul (R ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => (t + R * Real.cos θY) ^ 3 / 3)
          ((u + R * Real.cos θY) ^ 2) u := by
        have ht : HasDerivAt (fun t : ℝ => t + R * Real.cos θY) 1 u :=
          (hasDerivAt_id u).add_const (R * Real.cos θY)
        have hp := (ht.pow 3).div_const (3 : ℝ)
        have hval' : ((3 : ℕ) : ℝ) * (u + R * Real.cos θY) ^ (3 - 1) * 1 / 3 =
            (u + R * Real.cos θY) ^ 2 := by norm_num
        rwa [hval'] at hp
      exact (h1.sub h2).const_mul Real.pi
    have hint : IntervalIntegrable (fun z : ℝ => Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2))
        volume 0 H := by
      exact (by continuity : Continuous (fun z : ℝ => Real.pi * (R ^ 2 - (z + R * Real.cos θY) ^ 2))).intervalIntegrable 0 H
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [H]; ring
  rw [hvol_eq, htonelli, hlint, hval, ENNReal.toReal_ofReal]
  have hcub := cubic_cap_factor_pos θY hθ0 hθpi
  positivity

/-- For `R = sphericalCapRadius θ_Y V`, the constructed spherical cap has exact volume `V`
    and exact capillary energy `γ c_cap(θ_Y) V^(2/3)`. -/
theorem sphericalCap_exact_volume_and_capillary_energy (γ θY V : ℝ)
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V) :
    let R := sphericalCapRadius θY V
    (volume (sphericalCapSet R θY)).toReal = V ∧
      γ * (2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
        Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2)) =
      γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
  intro R
  have hcub : 0 < 2 - 3 * Real.cos θY + (Real.cos θY) ^ 3 := cubic_cap_factor_pos θY hθ0 hθpi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_pos : 0 < R := by
    unfold R sphericalCapRadius
    exact Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos hpi hcub)) _
  have hR3 : R ^ 3 = 3 * V / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3)) := by
    unfold R sphericalCapRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hvol : (volume (sphericalCapSet R θY)).toReal = V := by
    rw [volume_sphericalCapSet R θY hR_pos hθ0 hθpi, hR3]
    have hne : Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨hvol, ?_⟩
  have hsin : Real.sin θY ^ 2 = 1 - Real.cos θY ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θY]
  have hcap_alg : 2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
      Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2) =
      Real.pi * R ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) := by
    rw [hsin]; ring
  rw [hcap_alg]
  have h_eq : Real.pi * R ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) =
      winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
    have hL_pos : 0 < Real.pi * R ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) := by positivity
    have hR_pos' : 0 < winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
      unfold winterbottomConst; positivity
    have h3 : (Real.pi * R ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3)) ^ 3 =
        (winterbottomConst θY * V ^ ((2 : ℝ) / 3)) ^ 3 := by
      have hwb3 : (winterbottomConst θY) ^ 3 =
          9 * Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) := by
        unfold winterbottomConst
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hV2 : (V ^ ((2 : ℝ) / 3)) ^ 3 = V ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]; norm_num
      calc (Real.pi * R ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3)) ^ 3
          = Real.pi ^ 3 * (R ^ 3) ^ 2 * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) ^ 3 := by ring
        _ = Real.pi ^ 3 * (3 * V / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3))) ^ 2 *
              (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) ^ 3 := by rw [hR3]
        _ = 9 * Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3) * V ^ 2 := by
              have hne1 : Real.pi ≠ 0 := hpi.ne'
              have hne2 : 2 - 3 * Real.cos θY + (Real.cos θY) ^ 3 ≠ 0 := hcub.ne'
              field_simp [hne1, hne2]; ring
        _ = (winterbottomConst θY) ^ 3 * (V ^ ((2 : ℝ) / 3)) ^ 3 := by rw [hwb3, hV2]
        _ = (winterbottomConst θY * V ^ ((2 : ℝ) / 3)) ^ 3 := by ring
    exact (pow_left_inj₀ hL_pos.le hR_pos'.le (by norm_num : 3 ≠ 0)).mp h3
  rw [h_eq]; ring

/-- Upper bound on the gravity integral of the constructed spherical cap:
    `0 ≤ ∫_{E_cap(R, θ_Y)} z dV ≤ R (1 - cos θ_Y) |E_cap(R, θ_Y)|`. -/
theorem sphericalCap_gravity_bound (R θY : ℝ) (hR : 0 < R) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) :
    0 ≤ (∫ x in sphericalCapSet R θY, vZ x) ∧
      (∫ x in sphericalCapSet R θY, vZ x) ≤
        R * (1 - Real.cos θY) * (volume (sphericalCapSet R θY)).toReal := by
  have hcap_meas : MeasurableSet (sphericalCapSet R θY) := by
    unfold sphericalCapSet
    have hm0 : Measurable (fun x : Vec3 => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
    have hm1 : Measurable (fun x : Vec3 => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
    have hm2 : Measurable (fun x : Vec3 => x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
    exact (measurableSet_lt measurable_const hm2).inter
      (measurableSet_lt (((hm0.pow_const 2).add (hm1.pow_const 2)).add
        ((hm2.add measurable_const).pow_const 2)) measurable_const)
  have hsub_ball : sphericalCapSet R θY ⊆ Metric.ball (WithLp.toLp 2 ![0, 0, -R * Real.cos θY]) R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖x - WithLp.toLp 2 ![0, 0, -R * Real.cos θY]‖ ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + (x 2 + R * Real.cos θY) ^ 2 := by
      rw [norm_sq_vec3]; simp [sub_neg_eq_add]
    have hlt : ‖x - WithLp.toLp 2 ![0, 0, -R * Real.cos θY]‖ ^ 2 < R ^ 2 := by
      rw [hsq]; exact hx.2
    nlinarith [norm_nonneg (x - WithLp.toLp 2 ![0, 0, -R * Real.cos θY])]
  have hcap_fin : volume (sphericalCapSet R θY) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hsub_ball)
  have h1m : 0 < 1 - Real.cos θY := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    have : 0 < Real.sin (θY / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hbound : ∀ x ∈ sphericalCapSet R θY, 0 < vZ x ∧ vZ x ≤ R * (1 - Real.cos θY) := by
    intro x hx
    rw [vZ_eq_apply]
    have hlt : (x 2 + R * Real.cos θY) ^ 2 < R ^ 2 := by
      nlinarith [hx.2, sq_nonneg (x 0), sq_nonneg (x 1)]
    exact ⟨hx.1, by nlinarith⟩
  have hint : IntegrableOn vZ (sphericalCapSet R θY) volume := by
    refine Integrable.mono' (integrableOn_const hcap_fin (C := R * (1 - Real.cos θY)))
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.aestronglyMeasurable.congr
        (ae_of_all _ fun x => (vZ_eq_apply x).symm)) ?_
    rw [ae_restrict_iff' hcap_meas]
    filter_upwards with x hx
    have hb := hbound x hx
    rw [Real.norm_eq_abs, abs_of_pos hb.1]
    exact hb.2
  constructor
  · refine setIntegral_nonneg hcap_meas fun x hx => (hbound x hx).1.le
  · have hc : (∫ _ in sphericalCapSet R θY, R * (1 - Real.cos θY)) =
        R * (1 - Real.cos θY) * (volume (sphericalCapSet R θY)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hc]
    exact setIntegral_mono_on hint (integrableOn_const hcap_fin) hcap_meas fun x hx => (hbound x hx).2

/-- Exact 3D volume and gravity integral of the constructed circular cylinder `cylinderSet R h`:
    `|E_cyl(R, h)| = π R² h` and `∫_{E_cyl(R, h)} z dV = π R² h² / 2`. -/
theorem cylinderSet_volume_and_gravity (R h : ℝ) (hR : 0 < R) (hh : 0 < h) :
    (volume (cylinderSet R h)).toReal = Real.pi * R ^ 2 * h ∧
      (∫ x in cylinderSet R h, vZ x) = Real.pi * R ^ 2 * h ^ 2 / 2 := by
  let D : Set Vec2 := {xy : Vec2 | xy 0 ^ 2 + xy 1 ^ 2 < R ^ 2}
  let I : Set ℝ := Set.Ioo 0 h
  have hD_meas : MeasurableSet D := by
    have hm0 : Measurable (fun xy : Vec2 => xy 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    have hm1 : Measurable (fun xy : Vec2 => xy 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    exact measurableSet_lt ((hm0.pow_const 2).add (hm1.pow_const 2)) measurable_const
  have hpre : vec3Split.symm ⁻¹' cylinderSet R h = D ×ˢ I := by
    ext ⟨xy, z⟩
    simp [D, I, cylinderSet, vec3Split_symm_apply, vec3Pack]
  have hcyl_meas : MeasurableSet (cylinderSet R h) := by
    have h1 : cylinderSet R h = vec3Split ⁻¹' (D ×ˢ I) := by
      ext x
      simp [D, I, cylinderSet, vec3Split_apply]
    rw [h1]
    exact vec3Split.measurable (hD_meas.prod measurableSet_Ioo)
  have hmp := volume_preserving_vec3Split.symm
  have hvol_D : volume D = ENNReal.ofReal (Real.pi * R ^ 2) := volume_disk2D R hR.le
  have hvol_I : volume I = ENNReal.ofReal h := by rw [Real.volume_Ioo, sub_zero]
  have hvol : (volume (cylinderSet R h)).toReal = Real.pi * R ^ 2 * h := by
    have h1 : volume (cylinderSet R h) = volume (D ×ˢ I) := by
      rw [← hpre]; exact (hmp.measure_preimage hcyl_meas.nullMeasurableSet).symm
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, hvol_D, hvol_I,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hh.le]
  refine ⟨hvol, ?_⟩
  have hchg : (∫ x in cylinderSet R h, vZ x) = ∫ p in D ×ˢ I, (1 : ℝ) * p.2 := by
    have h1 := hmp.setIntegral_preimage_emb vec3Split.symm.measurableEmbedding vZ (cylinderSet R h)
    rw [← h1, hpre]
    refine setIntegral_congr_fun (hD_meas.prod measurableSet_Ioo) ?_
    intro p _; show vZ (vec3Split.symm p) = 1 * p.2
    rw [vec3Split_symm_apply, vZ_eq_apply, one_mul]; rfl
  rw [hchg, Measure.volume_eq_prod, setIntegral_prod_mul (f := fun _ : Vec2 => (1 : ℝ)) (g := fun z : ℝ => z)]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol_D,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * R ^ 2)]
  have hI_int : (∫ z in I, z) = h ^ 2 / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
      intro u _
      have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      convert hp using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 h)]
    ring
  rw [hI_int]; ring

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
  have hsq_div : Real.sqrt (γ / drho_g) = Real.sqrt γ / Real.sqrt drho_g := Real.sqrt_div hγ.le drho_g
  have hsq_mul : Real.sqrt (γ * drho_g) = Real.sqrt γ * Real.sqrt drho_g := Real.sqrt_mul hγ.le drho_g
  rw [hsq_div, hsq_mul]
  have hsγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsg : Real.sqrt drho_g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have hγsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  field_simp [hsγ, hsg]
  rw [hγsq]; ring

/-- Exact total energy identity for the constructed circular cylinder `E_cyl`:
    `cylinderEnergy γ drho_g θ_Y V = F_pud + 2 π γ R h_∞`. -/
theorem cylinderEnergy_eq_puddle_plus_sidewall (γ drho_g θY V : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V) :
    let h_inf := puddleThickness γ drho_g θY
    let R := Real.sqrt (V / (Real.pi * h_inf))
    (volume (cylinderSet R h_inf)).toReal = V ∧
      cylinderEnergy γ drho_g θY V =
        puddleEnergy γ drho_g θY V + 2 * Real.pi * γ * R * h_inf := by
  intro h_inf R
  have hsin : 0 < Real.sin (θY / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh_pos : 0 < h_inf := by
    unfold h_inf puddleThickness
    have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
    positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hV (mul_pos hpi hh_pos))
  have hR2 : R ^ 2 = V / (Real.pi * h_inf) := Real.sq_sqrt (by positivity)
  have hcyl := cylinderSet_volume_and_gravity R h_inf hR_pos hh_pos
  have hvol : (volume (cylinderSet R h_inf)).toReal = V := by
    rw [hcyl.1, hR2]
    have hne : Real.pi * h_inf ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨hvol, ?_⟩
  unfold cylinderEnergy
  dsimp only
  rw [hcyl.2, hR2, puddleEnergy_eq_capillary_length γ drho_g θY V hγ hg hθ0 hθpi]
  have hsq_gd : Real.sqrt (γ / drho_g) ^ 2 = γ / drho_g := Real.sq_sqrt (div_nonneg hγ.le hg.le)
  have hsq_ne : Real.sqrt (γ / drho_g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hg)).ne'
  have hsin_ne : Real.sin (θY / 2) ≠ 0 := hsin.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hg_ne : drho_g ≠ 0 := hg.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have h1 : Real.pi * (V / (Real.pi * h_inf)) = V / h_inf := by
    have hh_ne : h_inf ≠ 0 := hh_pos.ne'
    field_simp [hpi_ne, hh_ne]
  rw [h1]
  have h2 : γ * (V / h_inf * (1 - Real.cos θY)) + drho_g * (V / h_inf * h_inf ^ 2 / 2) =
      2 * γ * Real.sin (θY / 2) * V / Real.sqrt (γ / drho_g) := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    simp only [h_inf, puddleThickness]
    field_simp [hsq_ne, hsin_ne, hg_ne, hγ_ne]
    rw [hsq_gd]
    field_simp [hg_ne]
    ring
  have h3 : γ * (V / h_inf + 2 * Real.pi * R * h_inf - Real.cos θY * (V / h_inf)) +
      drho_g * (V / h_inf * h_inf ^ 2 / 2) =
      (γ * (V / h_inf * (1 - Real.cos θY)) + drho_g * (V / h_inf * h_inf ^ 2 / 2)) +
        2 * Real.pi * γ * R * h_inf := by ring
  rw [h3, h2]

/-! ### Theorem 3B: Spherical-Cap Identity, Zero-Gravity Equality, Sandwich & Limit Laws -/

/-- Theorem 3B (Zero-Gravity Spherical-Cap Exact Integral Identity):
    For every radius `R` and Young angle `θ_Y`,
    `(3/2) γ · (2 π R² ∫_{cos θ_Y}^1 (1 - u²) du) = γ (2 π R² (1 - cos θ_Y) - cos θ_Y · π R² sin² θ_Y)`. -/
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
  rw [hsin]; ring

/-- Theorem 3B (Zero-Gravity Winterbottom Exact Equality on the Constructed Spherical Cap):
    At `g = 0`, any global minimizer satisfying Winterbottom's lower bound
    `γ c_cap(θ_Y) V^(2/3) ≤ F_min` and minimality against the constructed equal-volume
    spherical cap `F_min ≤ sphericalCapEnergy γ 0 θ_Y V` attains exact equality
    `F_min = sphericalCapEnergy γ 0 θ_Y V = γ c_cap(θ_Y) V^(2/3)`. -/
theorem theorem_3B_zero_gravity_winterbottom_equality
    (γ θY V F_min : ℝ) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V)
    (h_wb : γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) ≤ F_min)
    (h_le_cap : F_min ≤ sphericalCapEnergy γ 0 θY V) :
    F_min = sphericalCapEnergy γ 0 θY V ∧
      F_min = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
  have hcap := (sphericalCap_exact_volume_and_capillary_energy γ θY V hθ0 hθpi hV).2
  have hcap0 : sphericalCapEnergy γ 0 θY V = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
    unfold sphericalCapEnergy
    simp only [zero_mul, add_zero]
    exact hcap
  constructor <;> linarith

/-- Theorem 3B (All-Bond-Number Global Energy Sandwich, Eq. (19), `eq:thm3b_sandwich`):
    For every global minimizer `m : GlobalSessileMinimizer` at `g > 0`:
    `max(γ c_cap(θ_Y) V^(2/3), F_pud) ≤ F(E_min) ≤ min(F(E_cap), F(E_cyl))`,
    with `F_pud = 2 γ sin(θ_Y / 2) V / √(γ / drho_g)` and `F(E_cyl) = F_pud + 2 π γ R h_∞`. -/
theorem theorem_3B_all_bond_sandwich (m : GlobalSessileMinimizer) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    max (m.γ * winterbottomConst m.θY * V ^ ((2 : ℝ) / 3))
        (puddleEnergy m.γ m.drho_g m.θY V) ≤ Fcap_val + Ugrav_val ∧
      Fcap_val + Ugrav_val ≤
        min (sphericalCapEnergy m.γ m.drho_g m.θY V)
            (cylinderEnergy m.γ m.drho_g m.θY V) := by
  intro V Fcap_val Ugrav_val
  have hUgrav_nn : 0 ≤ Ugrav_val :=
    mul_nonneg m.hg.le (setIntegral_nonneg m.hE_meas fun x hx => (m.hE_pos hx).le)
  have hslice := vertical_slicing_lower_bound m
  have hfiber := fiber_rearrangement_lower_bound m.drho_g m.hg.le m.E m.hE_meas m.hE_pos
    m.hE_fin m.hV_pos m.hz_int m.hS_fin
  have hA_pos := projectedSupport_pos m.E m.hE_meas m.hE_fin m.hV_pos m.hS_fin
  set A := (volume (projectedSupport m.E)).toReal
  constructor
  · apply max_le
    · linarith [m.h_winterbottom, hUgrav_nn]
    · have hγ := m.hγ; have hg := m.hg; have hV := m.hV_pos
      have h1mcos : 0 < 1 - Real.cos m.θY := by
        have hsin : 0 < Real.sin (m.θY / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [m.hθ0]) (by linarith [m.hθpi, Real.pi_pos])
        rw [one_sub_cos_eq_two_sin_sq_half]; positivity
      have hprod : puddleEnergy m.γ m.drho_g m.θY V ^ 2 ≤ 4 * (Fcap_val * Ugrav_val) := by
        unfold puddleEnergy
        have hsq : Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 =
            2 * m.γ * m.drho_g * (1 - Real.cos m.θY) := Real.sq_sqrt (by positivity)
        have hmul : (m.γ * (1 - Real.cos m.θY) * A) * (m.drho_g * V ^ 2 / (2 * A)) ≤
            Fcap_val * Ugrav_val :=
          mul_le_mul hslice hfiber (by positivity) (le_trans (by positivity) hslice)
        have hsimp : 4 * ((m.γ * (1 - Real.cos m.θY) * A) * (m.drho_g * V ^ 2 / (2 * A))) =
            2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by
          have hA : A ≠ 0 := hA_pos.ne'; field_simp [hA]; ring
        calc (Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) * V) ^ 2
            = Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 * V ^ 2 := by ring
          _ = 2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by rw [hsq]
          _ = 4 * ((m.γ * (1 - Real.cos m.θY) * A) * (m.drho_g * V ^ 2 / (2 * A))) := hsimp.symm
          _ ≤ 4 * (Fcap_val * Ugrav_val) := by linarith
      have hFcap0 : 0 ≤ Fcap_val := le_trans (by positivity) hslice
      have hsum_sq : 4 * (Fcap_val * Ugrav_val) ≤ (Fcap_val + Ugrav_val) ^ 2 := by
        nlinarith [sq_nonneg (Fcap_val - Ugrav_val)]
      nlinarith [sq_nonneg (Fcap_val + Ugrav_val - puddleEnergy m.γ m.drho_g m.θY V),
        show 0 ≤ puddleEnergy m.γ m.drho_g m.θY V by unfold puddleEnergy; positivity]
  · exact le_min m.h_le_cap m.h_le_cyl

/-- Exact cylindrical sidewall excess ratio `2 π γ R h_∞ / F_pud = √(2π / sin(θ_Y / 2)) * Bo^{-3/4}`. -/
theorem theorem_3B_cylinder_excess_rate (γ drho_g θY V : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V) :
    let h_inf := puddleThickness γ drho_g θY
    let R := Real.sqrt (V / (Real.pi * h_inf))
    (2 * Real.pi * γ * R * h_inf) / puddleEnergy γ drho_g θY V =
      Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4) := by
  intro h_inf R
  have hsin : 0 < Real.sin (θY / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBo_pos : 0 < bondNumber γ drho_g V := by unfold bondNumber; positivity
  have h_inf_pos : 0 < h_inf := by
    unfold h_inf puddleThickness
    have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
    positivity
  have hFpud_pos : 0 < puddleEnergy γ drho_g θY V := by
    rw [puddleEnergy_eq_capillary_length γ drho_g θY V hγ hg hθ0 hθpi]
    have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
    positivity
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
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBo_pos.le]; norm_num
    have hBo3 : (bondNumber γ drho_g V) ^ (-3 : ℝ) = (γ / (drho_g * V ^ ((2 : ℝ) / 3))) ^ 3 := by
      rw [Real.rpow_neg hBo_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← inv_pow]
      unfold bondNumber; rw [inv_div]
      norm_num
    have hV2 : (V ^ ((2 : ℝ) / 3)) ^ 3 = V ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]; norm_num
    have hRHS : (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
        (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 =
        (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * V ^ 2)) := by
      calc (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) *
              (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4
          = (Real.sqrt (2 * Real.pi / Real.sin (θY / 2)) ^ 2) ^ 2 *
              ((bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) ^ 4 := by ring
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ / (drho_g * V ^ ((2 : ℝ) / 3))) ^ 3 := by
              rw [hsq_c, hBo4, hBo3]
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * (V ^ ((2 : ℝ) / 3)) ^ 3)) := by ring
        _ = (2 * Real.pi / Real.sin (θY / 2)) ^ 2 * (γ ^ 3 / (drho_g ^ 3 * V ^ 2)) := by rw [hV2]
    rw [hRHS]
    have hsq_ne : Real.sqrt (γ / drho_g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hg)).ne'
    have hden_ne : 2 * γ * Real.sin (θY / 2) * V ≠ 0 := by positivity
    have hLHS : ((2 * Real.pi * γ * R * h_inf) /
        (2 * γ * Real.sin (θY / 2) * V / Real.sqrt (γ / drho_g))) ^ 4 =
        (2 * Real.pi * γ) ^ 4 * (R ^ 2) ^ 2 * h_inf ^ 4 * (Real.sqrt (γ / drho_g) ^ 2) ^ 2 /
          (2 * γ * Real.sin (θY / 2) * V) ^ 4 := by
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
    have hstep : (2 * Real.pi * γ) ^ 4 * (V / (Real.pi * h_inf)) ^ 2 * h_inf ^ 4 * (γ / drho_g) ^ 2 /
        (2 * γ * Real.sin (θY / 2) * V) ^ 4 =
        (Real.pi ^ 2 * γ ^ 2 * h_inf ^ 2) / (Real.sin (θY / 2) ^ 4 * V ^ 2 * drho_g ^ 2) := by
      field_simp [h_inf_ne, hpi_ne, hγ_ne, hg_ne, hV_ne, hsin_ne]
    rw [hstep, hh2]
    field_simp [hpi_ne, hγ_ne, hg_ne, hV_ne, hsin_ne]; norm_num
  exact (pow_left_inj₀ hL_pos.le hR_pos.le (by norm_num : 4 ≠ 0)).mp h4

/-- Quantitative high-Bond-number bounds for a single `GlobalSessileMinimizer` (proved directly
    without assuming `hup`, using `h_le_cyl` + `cylinderEnergy_eq_puddle_plus_sidewall`). -/
theorem theorem_3B_high_bond_quantitative (m : GlobalSessileMinimizer) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    let A := (volume (projectedSupport m.E)).toReal
    let h_inf := puddleThickness m.γ m.drho_g m.θY
    let eps := Real.sqrt (2 * Real.pi / Real.sin (m.θY / 2)) * (bondNumber m.γ m.drho_g V) ^ (-(3 : ℝ) / 4)
    let x := V / (h_inf * A)
    Fcap_val + Ugrav_val ≤ (1 + eps) * puddleEnergy m.γ m.drho_g m.θY V ∧
      (Real.sqrt Fcap_val - Real.sqrt Ugrav_val) ^ 2 ≤ eps * puddleEnergy m.γ m.drho_g m.θY V ∧
      (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + eps ∧
      (x - 1) ^ 2 ≤ 2 * eps * x := by
  intro V Fcap_val Ugrav_val A h_inf eps x
  have hsin : 0 < Real.sin (m.θY / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [m.hθ0]) (by linarith [m.hθpi, Real.pi_pos])
  have h1mcos : 0 < 1 - Real.cos m.θY := by rw [one_sub_cos_eq_two_sin_sq_half]; positivity
  have hγ := m.hγ; have hg := m.hg; have hV := m.hV_pos
  have hA_pos := projectedSupport_pos m.E m.hE_meas m.hE_fin m.hV_pos m.hS_fin
  have hslice := vertical_slicing_lower_bound m
  have hfiber := fiber_rearrangement_lower_bound m.drho_g m.hg.le m.E m.hE_meas m.hE_pos
    m.hE_fin m.hV_pos m.hz_int m.hS_fin
  have hFcap_pos : 0 < Fcap_val := lt_of_lt_of_le (by positivity) hslice
  have hUgrav_pos : 0 < Ugrav_val := lt_of_lt_of_le (by positivity) hfiber
  have hFpud_pos : 0 < puddleEnergy m.γ m.drho_g m.θY V := by unfold puddleEnergy; positivity
  have hcyl := (cylinderEnergy_eq_puddle_plus_sidewall m.γ m.drho_g m.θY V m.hγ m.hg m.hθ0 m.hθpi hV).2
  have hrate := theorem_3B_cylinder_excess_rate m.γ m.drho_g m.θY V m.hγ m.hg m.hθ0 m.hθpi hV
  have hup : Fcap_val + Ugrav_val ≤ (1 + eps) * puddleEnergy m.γ m.drho_g m.θY V := by
    have hside : 2 * Real.pi * m.γ * Real.sqrt (V / (Real.pi * h_inf)) * h_inf =
        eps * puddleEnergy m.γ m.drho_g m.θY V := by
      have := (div_eq_iff hFpud_pos.ne').mp hrate
      exact this
    have hle := m.h_le_cyl
    rw [hcyl, hside] at hle
    linarith
  have hprod : puddleEnergy m.γ m.drho_g m.θY V ≤ 2 * Real.sqrt Fcap_val * Real.sqrt Ugrav_val := by
    have hsq_le : puddleEnergy m.γ m.drho_g m.θY V ^ 2 ≤
        (2 * Real.sqrt Fcap_val * Real.sqrt Ugrav_val) ^ 2 := by
      have hsq1 : Real.sqrt Fcap_val ^ 2 = Fcap_val := Real.sq_sqrt hFcap_pos.le
      have hsq2 : Real.sqrt Ugrav_val ^ 2 = Ugrav_val := Real.sq_sqrt hUgrav_pos.le
      have hsqP : Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) := Real.sq_sqrt (by positivity)
      have hmul : (m.γ * (1 - Real.cos m.θY) * A) * (m.drho_g * V ^ 2 / (2 * A)) ≤
          Fcap_val * Ugrav_val := mul_le_mul hslice hfiber (by positivity) hFcap_pos.le
      have hA : A ≠ 0 := hA_pos.ne'
      have hsimp : 4 * ((m.γ * (1 - Real.cos m.θY) * A) * (m.drho_g * V ^ 2 / (2 * A))) =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by field_simp [hA]; ring
      unfold puddleEnergy
      calc (Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) * V) ^ 2
          = Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 * V ^ 2 := by ring
        _ = 2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by rw [hsqP]
        _ ≤ 4 * (Fcap_val * Ugrav_val) := by linarith
        _ = (2 * Real.sqrt Fcap_val * Real.sqrt Ugrav_val) ^ 2 := by nlinarith [hsq1, hsq2]
    nlinarith [sq_nonneg (2 * Real.sqrt Fcap_val * Real.sqrt Ugrav_val -
      puddleEnergy m.γ m.drho_g m.θY V), show 0 ≤ 2 * Real.sqrt Fcap_val * Real.sqrt Ugrav_val by positivity]
  have hpart1 : (Real.sqrt Fcap_val - Real.sqrt Ugrav_val) ^ 2 ≤
      eps * puddleEnergy m.γ m.drho_g m.θY V := by
    have hsq1 : Real.sqrt Fcap_val ^ 2 = Fcap_val := Real.sq_sqrt hFcap_pos.le
    have hsq2 : Real.sqrt Ugrav_val ^ 2 = Ugrav_val := Real.sq_sqrt hUgrav_pos.le
    nlinarith [hsq1, hsq2]
  have hh_inf_pos : 0 < h_inf := by
    unfold h_inf puddleThickness
    have : 0 < Real.sqrt (m.γ / m.drho_g) := Real.sqrt_pos.mpr (div_pos m.hγ m.hg)
    positivity
  have hx_pos : 0 < x := div_pos hV (mul_pos hh_inf_pos hA_pos)
  have hsum_x : (1 / 2 : ℝ) * (x + x⁻¹) * puddleEnergy m.γ m.drho_g m.θY V =
      m.γ * (1 - Real.cos m.θY) * A + m.drho_g * V ^ 2 / (2 * A) := by
    rw [puddleEnergy_eq_capillary_length m.γ m.drho_g m.θY V m.hγ m.hg m.hθ0 m.hθpi,
      one_sub_cos_eq_two_sin_sq_half]
    have hsq_gd : Real.sqrt (m.γ / m.drho_g) ^ 2 = m.γ / m.drho_g :=
      Real.sq_sqrt (div_nonneg m.hγ.le m.hg.le)
    have hsq_ne : Real.sqrt (m.γ / m.drho_g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos m.hγ m.hg)).ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hV_ne : V ≠ 0 := hV.ne'
    have hsin_ne : Real.sin (m.θY / 2) ≠ 0 := hsin.ne'
    have hg_ne : m.drho_g ≠ 0 := m.hg.ne'
    have hγ_ne : m.γ ≠ 0 := m.hγ.ne'
    simp only [x, h_inf, puddleThickness]
    field_simp [hsq_ne, hA_ne, hV_ne, hsin_ne, hg_ne, hγ_ne]
    rw [hsq_gd]; field_simp [hg_ne]; ring
  have hhalf_le : (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + eps := by
    have h1 : (1 / 2 : ℝ) * (x + x⁻¹) * puddleEnergy m.γ m.drho_g m.θY V ≤
        (1 + eps) * puddleEnergy m.γ m.drho_g m.θY V := by
      rw [hsum_x]; linarith
    exact le_of_mul_le_mul_right h1 hFpud_pos
  have hx_quad : (x - 1) ^ 2 ≤ 2 * eps * x := by
    have hmul : (1 / 2 : ℝ) * (x + x⁻¹) * (2 * x) ≤ (1 + eps) * (2 * x) :=
      mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hrew : (1 / 2 : ℝ) * (x + x⁻¹) * (2 * x) = x ^ 2 + 1 := by field_simp [hx_ne]
    rw [hrew] at hmul; nlinarith
  exact ⟨hup, hpart1, hhalf_le, hx_quad⟩

/-- Elementary real-algebra helper for `O(√ε)` equipartition and puddle-thickness error
    bounds when `0 ≤ ε ≤ 1/4`. -/
lemma high_bond_ratio_bounds (Fc Ug Fp x eps : ℝ)
    (hFc : 0 < Fc) (hUg : 0 < Ug) (hFp : 0 < Fp) (hx : 0 < x)
    (heps0 : 0 ≤ eps) (heps_le : eps ≤ 1 / 4)
    (hsum_ge : Fp ≤ Fc + Ug) (hsum_le : Fc + Ug ≤ (1 + eps) * Fp)
    (hdiff_sq : (Real.sqrt Fc - Real.sqrt Ug) ^ 2 ≤ eps * Fp)
    (hxq : (x - 1) ^ 2 ≤ 2 * eps * x) :
    |Ug / Fc - 1| ≤ 18 * Real.sqrt eps ∧ |x - 1| ≤ 4 * Real.sqrt eps := by
  have hsqFc : Real.sqrt Fc ^ 2 = Fc := Real.sq_sqrt hFc.le
  have hsqUg : Real.sqrt Ug ^ 2 = Ug := Real.sq_sqrt hUg.le
  have hsqFp : Real.sqrt Fp ^ 2 = Fp := Real.sq_sqrt hFp.le
  have h2prod : (3 / 4 : ℝ) * Fp ≤ 2 * Real.sqrt Fc * Real.sqrt Ug := by
    nlinarith [hsqFc, hsqUg, hdiff_sq, hsum_ge, heps_le, hFp]
  have hUg_le : Ug ≤ (5 / 4 : ℝ) * Fp := by
    nlinarith [hsum_le, heps_le, hFc, hFp]
  have hFc_ge : Fp / 9 ≤ Fc := by
    have hsq : ((3 / 4 : ℝ) * Fp) ^ 2 ≤ (2 * Real.sqrt Fc * Real.sqrt Ug) ^ 2 := by
      nlinarith [h2prod, show 0 ≤ 2 * Real.sqrt Fc * Real.sqrt Ug by positivity]
    have h4 : (2 * Real.sqrt Fc * Real.sqrt Ug) ^ 2 = 4 * Fc * Ug := by nlinarith [hsqFc, hsqUg]
    have h5 : 4 * Fc * Ug ≤ 5 * Fc * Fp := by nlinarith [hUg_le, hFc]
    nlinarith [hsq, h4, h5, hFp]
  have hsum_rt : Real.sqrt Fc + Real.sqrt Ug ≤ 2 * Real.sqrt Fp := by
    have hsq : (Real.sqrt Fc + Real.sqrt Ug) ^ 2 ≤ (2 * Real.sqrt Fp) ^ 2 := by
      have h2 : (Real.sqrt Fc + Real.sqrt Ug) ^ 2 ≤ 2 * (Fc + Ug) := by
        nlinarith [sq_nonneg (Real.sqrt Fc - Real.sqrt Ug), hsqFc, hsqUg]
      nlinarith [hsum_le, heps_le, hsqFp, hFp]
    nlinarith [sq_nonneg (2 * Real.sqrt Fp - (Real.sqrt Fc + Real.sqrt Ug)),
      Real.sqrt_nonneg Fc, Real.sqrt_nonneg Ug, Real.sqrt_nonneg Fp]
  have hdiff_abs : |Real.sqrt Fc - Real.sqrt Ug| ≤ Real.sqrt eps * Real.sqrt Fp := by
    have hsq : |Real.sqrt Fc - Real.sqrt Ug| ^ 2 ≤ (Real.sqrt eps * Real.sqrt Fp) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt heps0, hsqFp]; exact hdiff_sq
    nlinarith [sq_nonneg (Real.sqrt eps * Real.sqrt Fp - |Real.sqrt Fc - Real.sqrt Ug|),
      abs_nonneg (Real.sqrt Fc - Real.sqrt Ug), show 0 ≤ Real.sqrt eps * Real.sqrt Fp by positivity]
  have hUgFc : |Ug - Fc| ≤ 2 * Real.sqrt eps * Fp := by
    have hfac : |Ug - Fc| = |Real.sqrt Fc - Real.sqrt Ug| * (Real.sqrt Fc + Real.sqrt Ug) := by
      have h1 : Ug - Fc = -(Real.sqrt Fc - Real.sqrt Ug) * (Real.sqrt Fc + Real.sqrt Ug) := by
        nlinarith [hsqFc, hsqUg]
      rw [h1, abs_mul, abs_neg, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    rw [hfac]
    calc |Real.sqrt Fc - Real.sqrt Ug| * (Real.sqrt Fc + Real.sqrt Ug)
        ≤ (Real.sqrt eps * Real.sqrt Fp) * (2 * Real.sqrt Fp) :=
          mul_le_mul hdiff_abs hsum_rt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = 2 * Real.sqrt eps * (Real.sqrt Fp ^ 2) := by ring
      _ = 2 * Real.sqrt eps * Fp := by rw [hsqFp]
  have hb1 : |Ug / Fc - 1| ≤ 18 * Real.sqrt eps := by
    have hrew : Ug / Fc - 1 = (Ug - Fc) / Fc := by field_simp [hFc.ne']
    rw [hrew, abs_div, abs_of_pos hFc, div_le_iff₀ hFc]
    calc |Ug - Fc| ≤ 2 * Real.sqrt eps * Fp := hUgFc
      _ = 18 * Real.sqrt eps * (Fp / 9) := by ring
      _ ≤ 18 * Real.sqrt eps * Fc := mul_le_mul_of_nonneg_left hFc_ge (by positivity)
  have hx_le : x ≤ 4 := by nlinarith [hxq, heps_le, hx]
  have hx_sq : |x - 1| ^ 2 ≤ (4 * Real.sqrt eps) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt heps0]; nlinarith [hxq, hx_le, heps0]
  have hb2 : |x - 1| ≤ 4 * Real.sqrt eps := by
    nlinarith [sq_nonneg (4 * Real.sqrt eps - |x - 1|), abs_nonneg (x - 1),
      show 0 ≤ 4 * Real.sqrt eps by positivity]
  exact ⟨hb1, hb2⟩

/-- **Theorem 3B (`Bo → 0⁺` & `Bo → ∞` Exact Limit Laws with `O(Bo^{-3/8})` Rates):**
    For fixed `γ, Δρ g > 0`, `θ_Y ∈ (0, π)`, and any family of global minimizers `M(V)` of
    volume `V > 0`:
    1. **Small-Bond limit (`V → 0⁺`, `Bo → 0⁺`):**
       `F(E_min(V)) / (γ c_cap(θ_Y) V^(2/3)) → 1`.
    2. **Large-Bond limit (`V → ∞`, `Bo → ∞`):**
       (a) `F(E_min(V)) / F_pud(V) → 1` with explicit `O(Bo^{-3/4})` excess,
       (b) `U_grav(E_min(V)) / F_cap(E_min(V)) → 1` with explicit `O(Bo^{-3/8})` error,
       (c) `h_eff(E_min(V)) / h_∞ → 1` with explicit `O(Bo^{-3/8})` error. -/
theorem theorem_3B_bond_limit_laws (γ drho_g θY : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi)
    (M : (V : ℝ) → 0 < V → GlobalSessileMinimizer)
    (hγM : ∀ V hV, (M V hV).γ = γ)
    (hgM : ∀ V hV, (M V hV).drho_g = drho_g)
    (hθM : ∀ V hV, (M V hV).θY = θY)
    (hVM : ∀ V hV, (volume (M V hV).E).toReal = V) :
    let Ftot := fun V =>
      if hV : 0 < V then
        Fcap γ (M V hV).μM (Real.cos θY * (volume (M V hV).W).toReal) +
          drho_g * (∫ x in (M V hV).E, vZ x)
      else 0
    let Fcap_fn := fun V =>
      if hV : 0 < V then
        Fcap γ (M V hV).μM (Real.cos θY * (volume (M V hV).W).toReal)
      else 0
    let Ugrav_fn := fun V =>
      if hV : 0 < V then drho_g * (∫ x in (M V hV).E, vZ x) else 0
    let heff_fn := fun V =>
      if hV : 0 < V then V / (volume (projectedSupport (M V hV).E)).toReal else 0
    Tendsto (fun V => Ftot V / (γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto (fun V => Ftot V / puddleEnergy γ drho_g θY V) atTop (nhds 1) ∧
      Tendsto (fun V => Ugrav_fn V / Fcap_fn V) atTop (nhds 1) ∧
      Tendsto (fun V => heff_fn V / puddleThickness γ drho_g θY) atTop (nhds 1) ∧
      (∃ C₁ C₂ : ℝ, ∀ᶠ V in atTop,
        |Ugrav_fn V / Fcap_fn V - 1| ≤ C₁ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) ∧
        |heff_fn V / puddleThickness γ drho_g θY - 1| ≤ C₂ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8)) := by
  intro Ftot Fcap_fn Ugrav_fn heff_fn
  have hsin : 0 < Real.sin (θY / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1m : 0 < 1 - Real.cos θY := by rw [one_sub_cos_eq_two_sin_sq_half]; positivity
  have hcub : 0 < 2 - 3 * Real.cos θY + (Real.cos θY) ^ 3 := cubic_cap_factor_pos θY hθ0 hθpi
  have hwb_pos : 0 < winterbottomConst θY := by
    unfold winterbottomConst; exact Real.rpow_pos_of_pos (by positivity) _
  -- Part 1: Bo → 0⁺ (`V → 0⁺`)
  have hlim0 : Tendsto (fun V => Ftot V / (γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    set C0 := (drho_g / γ) * (1 - Real.cos θY) *
      (3 / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3))) ^ ((1 : ℝ) / 3) /
        winterbottomConst θY
    have hupper_lim : Tendsto (fun V : ℝ => 1 + C0 * V ^ ((2 : ℝ) / 3))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hp : Tendsto (fun V : ℝ => V ^ ((2 : ℝ) / 3)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : Tendsto (fun x : ℝ => x ^ ((2 : ℝ) / 3)) (nhds 0) (nhds ((0 : ℝ) ^ ((2 : ℝ) / 3))) :=
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt
        rw [Real.zero_rpow (by norm_num)] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.add (hp.const_mul C0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with V (hV : 0 < V)
      have hsand := (theorem_3B_all_bond_sandwich (M V hV)).1
      rw [hγM V hV, hgM V hV, hθM V hV, hVM V hV] at hsand
      have hden : 0 < γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by positivity
      simp only [Ftot, hV, ↓reduceDIte]
      rw [le_div_iff₀ hden, one_mul]
      exact le_trans (le_max_left _ _) hsand
    · filter_upwards [self_mem_nhdsWithin] with V (hV : 0 < V)
      have hsand := (theorem_3B_all_bond_sandwich (M V hV)).2
      rw [hγM V hV, hgM V hV, hθM V hV, hVM V hV] at hsand
      have hle_cap : Ftot V ≤ sphericalCapEnergy γ drho_g θY V := by
        simp only [Ftot, hV, ↓reduceDIte]
        exact le_trans hsand (min_le_left _ _)
      set R := sphericalCapRadius θY V
      have hR_pos : 0 < R := by
        unfold R sphericalCapRadius
        exact Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos Real.pi_pos hcub)) _
      have hcap_ev := sphericalCap_exact_volume_and_capillary_energy γ θY V hθ0 hθpi hV
      have hcap_g := (sphericalCap_gravity_bound R θY hR_pos hθ0 hθpi).2
      rw [hcap_ev.1] at hcap_g
      have hcap_bound : sphericalCapEnergy γ drho_g θY V ≤
          γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) + drho_g * (R * (1 - Real.cos θY) * V) := by
        unfold sphericalCapEnergy
        dsimp only
        rw [hcap_ev.2]
        nlinarith [hcap_g]
      have hR_factor : R = (3 / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3))) ^ ((1 : ℝ) / 3) *
          V ^ ((1 : ℝ) / 3) := by
        unfold R sphericalCapRadius
        have hmul : 3 * V / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3)) =
            (3 / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3))) * V := by ring
        rw [hmul, Real.mul_rpow (by positivity) hV.le]
      have hden : 0 < γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by positivity
      rw [div_le_iff₀ hden]
      have hVpow : V ^ ((1 : ℝ) / 3) * V = V ^ ((2 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) := by
        calc V ^ ((1 : ℝ) / 3) * V = V ^ ((1 : ℝ) / 3) * V ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = V ^ ((1 : ℝ) / 3 + 1) := (Real.rpow_add hV _ _).symm
          _ = V ^ ((2 : ℝ) / 3 + (2 : ℝ) / 3) := by norm_num
          _ = V ^ ((2 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) := Real.rpow_add hV _ _
      have hrhs : (1 + C0 * V ^ ((2 : ℝ) / 3)) * (γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)) =
          γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) + drho_g * (R * (1 - Real.cos θY) * V) := by
        rw [hR_factor]
        have hγ_ne : γ ≠ 0 := hγ.ne'
        have hwb_ne : winterbottomConst θY ≠ 0 := hwb_pos.ne'
        simp only [C0]
        calc (1 + drho_g / γ * (1 - Real.cos θY) *
                (3 / (Real.pi * (2 - 3 * Real.cos θY + Real.cos θY ^ 3))) ^ ((1 : ℝ) / 3) /
                  winterbottomConst θY * V ^ ((2 : ℝ) / 3)) *
                (γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3))
            = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) +
              drho_g * (1 - Real.cos θY) *
                (3 / (Real.pi * (2 - 3 * Real.cos θY + Real.cos θY ^ 3))) ^ ((1 : ℝ) / 3) *
                (V ^ ((2 : ℝ) / 3) * V ^ ((2 : ℝ) / 3)) := by
              field_simp [hγ_ne, hwb_ne]
          _ = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) +
              drho_g * ((3 / (Real.pi * (2 - 3 * Real.cos θY + Real.cos θY ^ 3))) ^ ((1 : ℝ) / 3) *
                V ^ ((1 : ℝ) / 3) * (1 - Real.cos θY) * V) := by
              rw [← hVpow]; ring_nf
      linarith
  -- Part 2: Bo → ∞ (`V → ∞`)
  set K := Real.sqrt (2 * Real.pi / Real.sin (θY / 2))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos (by positivity) hsin)
  have hBo_atTop : Tendsto (fun V => bondNumber γ drho_g V) atTop atTop := by
    unfold bondNumber
    have hpow : Tendsto (fun V : ℝ => V ^ ((2 : ℝ) / 3)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    have h1 := hpow.const_mul_atTop hg
    have h2 : (fun V : ℝ => drho_g * V ^ ((2 : ℝ) / 3) / γ) =
        fun V : ℝ => γ⁻¹ * (drho_g * V ^ ((2 : ℝ) / 3)) := by ext V; ring
    rw [h2]
    exact h1.const_mul_atTop (inv_pos.mpr hγ)
  have heps_to_0 : Tendsto (fun V => K * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) atTop (nhds 0) := by
    have h1 : Tendsto (fun b : ℝ => b ^ (-(3 : ℝ) / 4)) atTop (nhds 0) := by
      have hneg : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      simpa only [hneg] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
    simpa using (h1.comp hBo_atTop).const_mul K
  have hsqrt_eps_to_0 : Tendsto (fun V => (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8)) atTop (nhds 0) := by
    have h1 : Tendsto (fun b : ℝ => b ^ (-(3 : ℝ) / 8)) atTop (nhds 0) := by
      have hneg : -(3 : ℝ) / 8 = -((3 : ℝ) / 8) := by ring
      simpa only [hneg] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)
    exact h1.comp hBo_atTop
  -- 2(a): F_tot / F_pud → 1
  have hlim_F : Tendsto (fun V => Ftot V / puddleEnergy γ drho_g θY V) atTop (nhds 1) := by
    have hup_lim : Tendsto (fun V => 1 + K * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add heps_to_0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
      have hsand := (theorem_3B_all_bond_sandwich (M V hV)).1
      rw [hγM V hV, hgM V hV, hθM V hV, hVM V hV] at hsand
      have hFpud_pos : 0 < puddleEnergy γ drho_g θY V := by
        unfold puddleEnergy; positivity
      simp only [Ftot, hV, ↓reduceDIte]
      rw [le_div_iff₀ hFpud_pos, one_mul]
      exact le_trans (le_max_right _ _) hsand
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
      have hq := (theorem_3B_high_bond_quantitative (M V hV)).1
      rw [hγM V hV, hgM V hV, hθM V hV, hVM V hV] at hq
      have hFpud_pos : 0 < puddleEnergy γ drho_g θY V := by
        unfold puddleEnergy; positivity
      simp only [Ftot, hV, ↓reduceDIte]
      exact (div_le_iff₀ hFpud_pos).mpr hq
  -- Explicit O(Bo^{-3/8}) bounds for U_grav / F_cap and h_eff / h_∞ for all large V (where eps ≤ 1/4)
  have hrates : ∃ C₁ C₂ : ℝ, ∀ᶠ V in atTop,
      |Ugrav_fn V / Fcap_fn V - 1| ≤ C₁ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) ∧
      |heff_fn V / puddleThickness γ drho_g θY - 1| ≤ C₂ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) := by
    refine ⟨18 * Real.sqrt K, 4 * Real.sqrt K, ?_⟩
    have hev_small : ∀ᶠ V in atTop, K * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4) ≤ (1 / 4 : ℝ) :=
      heps_to_0.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_small] with V hV heps_le
    have hq := theorem_3B_high_bond_quantitative (M V hV)
    have hsand := theorem_3B_all_bond_sandwich (M V hV)
    have hslice := vertical_slicing_lower_bound (M V hV)
    have hfiber := fiber_rearrangement_lower_bound (M V hV).drho_g (M V hV).hg.le (M V hV).E
      (M V hV).hE_meas (M V hV).hE_pos (M V hV).hE_fin (M V hV).hV_pos (M V hV).hz_int (M V hV).hS_fin
    have hA_pos := projectedSupport_pos (M V hV).E (M V hV).hE_meas (M V hV).hE_fin (M V hV).hV_pos (M V hV).hS_fin
    rw [hγM V hV, hgM V hV, hθM V hV, hVM V hV] at hq hsand
    rw [hγM V hV, hθM V hV] at hslice
    rw [hgM V hV, hVM V hV] at hfiber
    set Fc := Fcap γ (M V hV).μM (Real.cos θY * (volume (M V hV).W).toReal)
    set Ug := drho_g * (∫ x in (M V hV).E, vZ x)
    set Fp := puddleEnergy γ drho_g θY V
    set eps := K * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 4)
    set Bo := bondNumber γ drho_g V
    have hBo_pos : 0 < Bo := by unfold Bo bondNumber; positivity
    have hFp_pos : 0 < Fp := by unfold Fp puddleEnergy; positivity
    have hFc_pos : 0 < Fc := lt_of_lt_of_le (by positivity) hslice
    have hUg_pos : 0 < Ug := lt_of_lt_of_le (by positivity) hfiber
    have heps_nn : 0 ≤ eps := by positivity
    have hsq_eps : Real.sqrt eps = Real.sqrt K * Bo ^ (-(3 : ℝ) / 8) := by
      have h1 : Real.sqrt eps = Real.sqrt K * Real.sqrt (Bo ^ (-(3 : ℝ) / 4)) := by
        simp only [eps, Bo]; exact Real.sqrt_mul hK_pos.le _
      have h2 : Real.sqrt (Bo ^ (-(3 : ℝ) / 4)) = Bo ^ (-(3 : ℝ) / 8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hBo_pos.le]; norm_num
      rw [h1, h2]
    set h_inf := puddleThickness γ drho_g θY
    have hh_pos : 0 < h_inf := by
      unfold h_inf puddleThickness
      have : 0 < Real.sqrt (γ / drho_g) := Real.sqrt_pos.mpr (div_pos hγ hg)
      positivity
    set x := V / (h_inf * (volume (projectedSupport (M V hV).E)).toReal)
    have hx_pos : 0 < x := div_pos hV (mul_pos hh_pos hA_pos)
    have hbr := high_bond_ratio_bounds Fc Ug Fp x eps hFc_pos hUg_pos hFp_pos hx_pos
      heps_nn heps_le (le_trans (le_max_right _ _) hsand.1) hq.1 hq.2.1 hq.2.2.2
    have hb1 : |Ugrav_fn V / Fcap_fn V - 1| ≤ (18 * Real.sqrt K) * Bo ^ (-(3 : ℝ) / 8) := by
      simp only [Ugrav_fn, Fcap_fn, hV, ↓reduceDIte]
      have := hbr.1; rw [hsq_eps] at this; linarith
    have hb2 : |heff_fn V / h_inf - 1| ≤ (4 * Real.sqrt K) * Bo ^ (-(3 : ℝ) / 8) := by
      simp only [heff_fn, hV, ↓reduceDIte]
      have hx_eq : V / (volume (projectedSupport (M V hV).E)).toReal / h_inf = x := by
        simp only [x]; ring
      rw [hx_eq]
      have := hbr.2; rw [hsq_eps] at this; linarith
    exact ⟨hb1, hb2⟩
  rcases hrates with ⟨C₁, C₂, hEv⟩
  have hlim_U : Tendsto (fun V => Ugrav_fn V / Fcap_fn V) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlim0' : Tendsto (fun V => C₁ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8)) atTop (nhds 0) := by
      simpa using hsqrt_eps_to_0.const_mul C₁
    have hev1 : ∀ᶠ V in atTop, C₁ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) < δ :=
      hlim0'.eventually (gt_mem_nhds hδ)
    rcases (hEv.and hev1).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨N, fun V hV => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN V hV).1.1 (hN V hV).2⟩
  have hlim_h : Tendsto (fun V => heff_fn V / puddleThickness γ drho_g θY) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlim0' : Tendsto (fun V => C₂ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8)) atTop (nhds 0) := by
      simpa using hsqrt_eps_to_0.const_mul C₂
    have hev1 : ∀ᶠ V in atTop, C₂ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) < δ :=
      hlim0'.eventually (gt_mem_nhds hδ)
    rcases (hEv.and hev1).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨N, fun V hV => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN V hV).1.2 (hN V hV).2⟩
  exact ⟨hlim0, hlim_F, hlim_U, hlim_h, C₁, C₂, hEv⟩

/-- Sharpened `O(Bo^{-3/4})` equipartition rate for regular `C²` equilibrium global minimizers
    (Remark at the end of Step 3.3): combining Eq. (18) `F_cap - U_grav = (3/2) γ I_⊥` with
    vertical slicing gives `0 ≤ F_cap - U_grav ≤ 3 (F(E_min) - F_pud) ≤ 3 ε F_pud`. -/
theorem theorem_3B_equilibrium_minimizer_sharpened_rate
    (m : GlobalSessileMinimizer) (d : HomogeneousSessileDrop)
    (hγ : d.γ = m.γ) (hg : d.drho_g = m.drho_g) (hθ : d.θY = m.θY)
    (hE : d.E = m.E) (hW : d.W = m.W) (hμ : d.μM = m.μM) (hν : d.νE = m.νE) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    let eps := Real.sqrt (2 * Real.pi / Real.sin (m.θY / 2)) * (bondNumber m.γ m.drho_g V) ^ (-(3 : ℝ) / 4)
    0 ≤ Fcap_val - Ugrav_val ∧
      Fcap_val - Ugrav_val ≤ 3 * (Fcap_val + Ugrav_val - puddleEnergy m.γ m.drho_g m.θY V) ∧
      Fcap_val - Ugrav_val ≤ 3 * eps * puddleEnergy m.γ m.drho_g m.θY V := by
  intro V Fcap_val Ugrav_val eps
  have : IsFiniteMeasure m.μM := m.hfin
  have heq := theorem_3B_equipartition d
  have hdiff : Fcap_val - Ugrav_val = (3 / 2 : ℝ) * m.γ * normalPerpSqIntegral m.μM m.νE := by
    have h1 := heq.2.1
    rw [d.hW_wet, hγ, hg, hθ, hE, hW, hμ, hν] at h1
    linarith
  have hpos : 0 ≤ Fcap_val - Ugrav_val := by
    have h2 := heq.2.2.2
    rw [d.hW_wet, hγ, hg, hθ, hE, hW, hμ] at h2
    linarith
  -- `1 - ν_z² = (1 + |ν_z|)(1 - |ν_z|) ≤ 2 (1 - |ν_z|)` so `I_⊥ ≤ 2 (|M| - ∫ |ν_z|)`
  have hI_le : normalPerpSqIntegral m.μM m.νE ≤
      2 * (surfaceArea m.μM - ∫ x, |vZ (m.νE x)| ∂m.μM) := by
    have hint_nz : Integrable (fun x => (vZ (m.νE x)) ^ 2) m.μM := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (m.hmeas.pow 2) ?_
      filter_upwards [m.hunit] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact vZ_sq_le_one hx
    have hint_abs : Integrable (fun x => |vZ (m.νE x)|) m.μM := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) m.hmeas.norm ?_
      filter_upwards [m.hunit] with x hx
      rw [Real.norm_eq_abs, abs_abs]; linarith [abs_vZ_le_norm (m.νE x)]
    have hpt : (∫ x, (1 - (vZ (m.νE x)) ^ 2) ∂m.μM) ≤
        ∫ x, 2 * (1 - |vZ (m.νE x)|) ∂m.μM := by
      refine integral_mono_ae ((integrable_const 1).sub hint_nz)
        (((integrable_const 1).sub hint_abs).const_mul 2) ?_
      filter_upwards [m.hunit] with x hx
      have ha : |vZ (m.νE x)| ≤ 1 := by linarith [abs_vZ_le_norm (m.νE x)]
      have ha0 : 0 ≤ |vZ (m.νE x)| := abs_nonneg _
      have hsq : (vZ (m.νE x)) ^ 2 = |vZ (m.νE x)| ^ 2 := (sq_abs _).symm
      rw [hsq]; nlinarith
    rw [integral_const_mul, integral_sub (integrable_const 1) hint_abs] at hpt
    exact hpt
  -- From `vertical_slicing_abs_normal_bound`: `γ (|M| - ∫ |ν_z|) ≤ F_cap - γ (1 - cos θ_Y) A_proj`
  set S := projectedSupport m.E
  have h_abs_lb := vertical_slicing_abs_normal_bound m
  have h1pcos : 0 ≤ 1 + Real.cos m.θY := by linarith [Real.neg_one_le_cos m.θY]
  have hW_le_S : (volume m.W).toReal ≤ (volume S).toReal :=
    ENNReal.toReal_mono m.hS_fin (measure_mono m.hW_sub)
  set B := m.γ * (1 - Real.cos m.θY) * (volume S).toReal
  have hB_gap : m.γ * (surfaceArea m.μM - ∫ x, |vZ (m.νE x)| ∂m.μM) ≤ Fcap_val - B := by
    have h1 : (1 - Real.cos m.θY) * (volume S).toReal ≤
        (∫ x, |vZ (m.νE x)| ∂m.μM) - Real.cos m.θY * (volume m.W).toReal := by nlinarith
    have hγ := m.hγ
    unfold Fcap_val Fcap B
    nlinarith
  have hfiber := fiber_rearrangement_lower_bound m.drho_g m.hg.le m.E m.hE_meas m.hE_pos
    m.hE_fin m.hV_pos m.hz_int m.hS_fin
  have hA_pos := projectedSupport_pos m.E m.hE_meas m.hE_fin m.hV_pos m.hS_fin
  have h1m : 0 < 1 - Real.cos m.θY := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    have : 0 < Real.sin (m.θY / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [m.hθ0]) (by linarith [m.hθpi, Real.pi_pos])
    positivity
  have hFp_le : puddleEnergy m.γ m.drho_g m.θY V ≤ B + Ugrav_val := by
    have hγ := m.hγ; have hg := m.hg; have hV := m.hV_pos
    have hsq : puddleEnergy m.γ m.drho_g m.θY V ^ 2 ≤ (B + Ugrav_val) ^ 2 := by
      unfold puddleEnergy
      have hsqP : Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) := Real.sq_sqrt (by positivity)
      have hA_ne : (volume S).toReal ≠ 0 := hA_pos.ne'
      have hprod : 4 * (B * (m.drho_g * V ^ 2 / (2 * (volume S).toReal))) =
          2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by
        simp only [B]; field_simp [hA_ne]; ring
      have hBU : B * (m.drho_g * V ^ 2 / (2 * (volume S).toReal)) ≤ B * Ugrav_val :=
        mul_le_mul_of_nonneg_left hfiber (by positivity)
      have h4 : 4 * (B * Ugrav_val) ≤ (B + Ugrav_val) ^ 2 := by nlinarith [sq_nonneg (B - Ugrav_val)]
      calc (Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) * V) ^ 2
          = Real.sqrt (2 * m.γ * m.drho_g * (1 - Real.cos m.θY)) ^ 2 * V ^ 2 := by ring
        _ = 2 * m.γ * m.drho_g * (1 - Real.cos m.θY) * V ^ 2 := by rw [hsqP]
        _ ≤ 4 * (B * Ugrav_val) := by linarith
        _ ≤ (B + Ugrav_val) ^ 2 := h4
    have hB0 : 0 ≤ B := by positivity
    have hU0 : 0 ≤ Ugrav_val := le_trans (by positivity) hfiber
    nlinarith [sq_nonneg (B + Ugrav_val - puddleEnergy m.γ m.drho_g m.θY V),
      show 0 ≤ puddleEnergy m.γ m.drho_g m.θY V by unfold puddleEnergy; positivity]
  have h3_1 : Fcap_val - Ugrav_val ≤ 3 * (Fcap_val + Ugrav_val - puddleEnergy m.γ m.drho_g m.θY V) := by
    have hγ := m.hγ
    nlinarith
  have hup : Fcap_val + Ugrav_val ≤ (1 + eps) * puddleEnergy m.γ m.drho_g m.θY V :=
    (theorem_3B_high_bond_quantitative m).1
  exact ⟨hpos, h3_1, by linarith⟩

end CapillaryWetting.Sessile

end
