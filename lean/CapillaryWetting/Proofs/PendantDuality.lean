-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Pendant

open MeasureTheory CapillaryWetting.Sessile

/-! ### Real Riemannian Surface Gradient Identities (`surfGradSq` from `fderiv`) -/

/-- For any differentiable function `f : Vec3 → ℝ` with ambient gradient `g` at `x` and unit
    normal `‖ν‖ = 1`, `surfGradSq ν f x = ‖g‖² - (g · ν)²`. -/
lemma surfGradSq_eq_of_hasFDerivAt (νE : Vec3 → Vec3) (f : Vec3 → ℝ) (x g : Vec3)
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ Vec3 g) x)
    (hν : ‖νE x‖ = 1) :
    surfGradSq νE f x = ‖g‖ ^ 2 - (inner ℝ g (νE x)) ^ 2 := by
  unfold surfGradSq
  rw [hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
  rw [norm_sub_sq_real, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
  ring

/-- Ambient Fréchet derivative of `vZ`: `Df(x) = ⟨e_z, ·⟩`. -/
lemma hasFDerivAt_vZ (x : Vec3) :
    HasFDerivAt vZ (InnerProductSpace.toDual ℝ Vec3 ez) x := by
  have hfun : vZ = (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ) := by
    ext p
    simp [vZ, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hfun]
  exact ContinuousLinearMap.hasFDerivAt _

/-- Exact surface gradient identity `|∇_M z|² = 1 - ν_z²` proved from `surfGradSq`. -/
theorem surfGradSq_vZ (νE : Vec3 → Vec3) (x : Vec3) (hν : ‖νE x‖ = 1) :
    surfGradSq νE vZ x = 1 - (vZ (νE x)) ^ 2 := by
  rw [surfGradSq_eq_of_hasFDerivAt νE vZ x ez (hasFDerivAt_vZ x) hν]
  have hez_norm : ‖ez‖ = 1 := by
    simp [ez]
  have hinner : inner ℝ ez (νE x) = vZ (νE x) := by
    rw [real_inner_comm]; rfl
  rw [hez_norm, one_pow, hinner]

/-- Exact surface gradient identity `|∇_M(z(z - c))|² = (2 z - c)² (1 - ν_z²)` proved from
    `surfGradSq` (eliminating the supplied `h_pinch_grad` hypothesis of Theorem 4C). -/
theorem surfGradSq_pinch (νE : Vec3 → Vec3) (c : ℝ) (x : Vec3) (hν : ‖νE x‖ = 1) :
    surfGradSq νE (fun p => vZ p * (vZ p - c)) x =
      (2 * vZ x - c) ^ 2 * (1 - (vZ (νE x)) ^ 2) := by
  have h1 : HasFDerivAt vZ (InnerProductSpace.toDual ℝ Vec3 ez) x := hasFDerivAt_vZ x
  have h2 : HasFDerivAt (fun p => vZ p - c) (InnerProductSpace.toDual ℝ Vec3 ez) x :=
    h1.sub_const c
  have hmul : HasFDerivAt (fun p => vZ p * (vZ p - c))
      (vZ x • (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ) +
        (vZ x - c) • (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ)) x :=
    h1.mul h2
  have hcomb :
      vZ x • (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ) +
        (vZ x - c) • (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ) =
      InnerProductSpace.toDual ℝ Vec3 ((2 * vZ x - c) • ez) := by
    rw [map_smul, ← add_smul]
    congr 1
    ring
  rw [hcomb] at hmul
  rw [surfGradSq_eq_of_hasFDerivAt νE _ x ((2 * vZ x - c) • ez) hmul hν]
  have hez_norm : ‖ez‖ = 1 := by simp [ez]
  rw [norm_smul, hez_norm, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_left]
  have hinner : inner ℝ ez (νE x) = vZ (νE x) := by rw [real_inner_comm]; rfl
  simp only [conj_trivial, hinner]
  ring

/-! ### Boundedness, Positivity, and General 3D Divergence Derivations (`PendantDiv3D`) -/

/-- Helper: `|vZ x| ≤ ‖x‖` and `|x i| ≤ ‖x‖`. -/
lemma abs_coord_le_norm (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i)

/-- On a bounded finite-measure set `E`, any continuous function bounded in norm by `C` is
    `IntegrableOn`. -/
lemma integrableOn_of_continuous_bdd (E : Set Vec3) (hE_meas : MeasurableSet E)
    (hE_fin : volume E ≠ ⊤) (f : Vec3 → ℝ) (hf : Continuous f) (C : ℝ)
    (hC : ∀ x ∈ E, ‖f x‖ ≤ C) :
    IntegrableOn f E volume := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simp [lt_top_iff_ne_top, hE_fin]⟩
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    ((ae_restrict_iff' hE_meas).mpr (ae_of_all _ hC))

/-- On a finite surface measure `μM` with `‖x‖ ≤ R` a.e., `vZ (νE x) * g x` is integrable
    for any continuous `g` bounded on the `R`-ball. -/
lemma integrable_vZ_mul_of_bdd (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (R C : ℝ) (hR : ∀ᵐ x ∂μM, ‖x‖ ≤ R)
    (g : Vec3 → ℝ) (hg : Continuous g) (hC : ∀ x, ‖x‖ ≤ R → ‖g x‖ ≤ C) :
    Integrable (fun x => vZ (νE x) * g x) μM := by
  refine Integrable.mono' (integrable_const C) (hmeas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hunit, hR] with x hx hxR
  rw [norm_mul, Real.norm_eq_abs]
  have h1 : |vZ (νE x)| ≤ 1 := by linarith [abs_vZ_le_norm (νE x)]
  have h2 : ‖g x‖ ≤ C := hC x hxR
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h2
  nlinarith [abs_nonneg (vZ (νE x)), norm_nonneg (g x)]

/-- Strictly positive gravitational depth integral `0 < ∫_E |z| dV = -∫_E z dV` for any
    bounded `E ⊂ {z < 0}` of positive volume. -/
lemma pendant_depth_pos (E : Set Vec3) (hE_meas : MeasurableSet E)
    (hE_neg : E ⊆ {x : Vec3 | vZ x < 0}) (hE_fin : volume E ≠ ⊤)
    (hV_pos : 0 < (volume E).toReal) (R : ℝ) (hR : ∀ x ∈ E, ‖x‖ ≤ R) :
    (∫ x in E, |vZ x|) = -(∫ x in E, vZ x) ∧ 0 < ∫ x in E, |vZ x| := by
  have heq : ∫ x in E, |vZ x| = ∫ x in E, (-vZ x) := by
    refine setIntegral_congr_fun hE_meas fun x hx => ?_
    exact abs_of_neg (hE_neg hx)
  have hneg : (∫ x in E, (-vZ x)) = -(∫ x in E, vZ x) := integral_neg _
  have hcont : Continuous (fun x : Vec3 => -vZ x) :=
    (continuous_id.inner continuous_const).neg
  have hint : IntegrableOn (fun x => -vZ x) E volume :=
    integrableOn_of_continuous_bdd E hE_meas hE_fin _ hcont R fun x hx => by
      rw [norm_neg, Real.norm_eq_abs]
      exact le_trans (abs_vZ_le_norm x) (hR x hx)
  have hpos : 0 < ∫ x in E, (-vZ x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x : Vec3 => -vZ x) ∩ E = E := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero, and_iff_right_iff_imp]
        intro hx; exact (hE_neg hx).ne
      rw [hsupp]
      by_contra hle
      push Not at hle
      have hz : volume E = 0 := le_antisymm hle zero_le
      simp [hz] at hV_pos
    · rw [Filter.EventuallyLE, ae_restrict_iff' hE_meas]
      exact ae_of_all _ fun x hx => le_of_lt (neg_pos.mpr (hE_neg hx))
    · exact hint
  exact ⟨heq.trans hneg, heq ▸ hpos⟩

/-- **Derived footprint projection (`EXT-1` on `g = 1`):** `∫_M (-ν_z) dμ_M = |W|`. -/
theorem pendant_proj_A0_of_div3D (E : Set Vec3) (W : Set Vec2)
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hW_fin : volume W ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (h_div3D : PendantDiv3D E W μM νE) :
    ∫ x, (-vZ (νE x)) ∂μM = (volume W).toReal := by
  have hintM : Integrable (fun x => vZ (νE x) * (1 : ℝ)) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.mul aestronglyMeasurable_const) ?_
    filter_upwards [hunit] with x hx
    rw [mul_one, Real.norm_eq_abs]
    linarith [abs_vZ_le_norm (νE x)]
  have hdiv := h_div3D (fun _ => 1) (fun _ => 0)
    (fun x => hasDerivAt_const (vZ x) (1 : ℝ))
    hintM (integrableOn_const hW_fin) integrableOn_zero
  simp only [mul_one, integral_zero, setIntegral_const, smul_eq_mul, Measure.real] at hdiv
  have hneg : (∫ x, (-vZ (νE x)) ∂μM) = -(∫ x, vZ (νE x) ∂μM) := integral_neg _
  linarith

/-- **Derived vertical moment identity (`EXT-1` on `g = z²`):** `∫_M (-ν_z) z² dμ_M = 2 ∫_E |z| dV`. -/
theorem pendant_div_z2_of_div3D (E : Set Vec3) (W : Set Vec2)
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hE_meas : MeasurableSet E) (hE_neg : E ⊆ {x : Vec3 | vZ x < 0})
    (hE_fin : volume E ≠ ⊤)
    (h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R))
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (h_div3D : PendantDiv3D E W μM νE) :
    ∫ x, (-vZ (νE x)) * (vZ x) ^ 2 ∂μM = 2 * ∫ x in E, |vZ x| := by
  rcases h_bdd with ⟨R, hRE, hRM⟩
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hintM : Integrable (fun x => vZ (νE x) * (vZ x) ^ 2) μM :=
    integrable_vZ_mul_of_bdd μM νE hmeas hunit R ((max R 0) ^ 2) hRM (fun x => (vZ x) ^ 2)
      (hcont_vZ.pow 2) fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |vZ x| ≤ max R 0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hintW : IntegrableOn (fun xy : Vec2 => (vZ (vec3Pack xy 0)) ^ 2) W volume := by
    have hzero : (fun xy : Vec2 => (vZ (vec3Pack xy 0)) ^ 2) = fun _ => 0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hzero]; exact integrableOn_zero
  have hintE : IntegrableOn (fun x => 2 * vZ x) E volume :=
    integrableOn_of_continuous_bdd E hE_meas hE_fin _ (continuous_const.mul hcont_vZ) (2 * max R 0) fun x hx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : |vZ x| ≤ R := le_trans (abs_vZ_le_norm x) (hRE x hx)
      linarith [le_max_left R 0]
  have hderiv : ∀ x : Vec3, HasDerivAt
      (fun z => (vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) ^ 2) (2 * vZ x) (vZ x) := by
    intro x
    have hfun : (fun z => (vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) ^ 2) = fun z => z ^ 2 := by
      ext z; simp [vZ_eq_apply, vec3Pack]
    rw [hfun]
    simpa using hasDerivAt_pow 2 (vZ x)
  have hdiv := h_div3D (fun x => (vZ x) ^ 2) (fun x => 2 * vZ x) hderiv hintM hintW hintE
  have hW0 : (∫ xy in W, (vZ (vec3Pack xy 0)) ^ 2) = 0 := by
    have hzero : (fun xy : Vec2 => (vZ (vec3Pack xy 0)) ^ 2) = fun _ => 0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hzero, integral_zero]
  rw [hW0, add_zero] at hdiv
  have hE_abs : (∫ x in E, 2 * vZ x) = -(2 * ∫ x in E, |vZ x|) := by
    rw [integral_const_mul]
    have heq : ∫ x in E, |vZ x| = -(∫ x in E, vZ x) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hE_meas fun x hx => abs_of_neg (hE_neg hx)
    linarith
  have hneg : (∫ x, (-vZ (νE x)) * (vZ x) ^ 2 ∂μM) = -(∫ x, vZ (νE x) * (vZ x) ^ 2 ∂μM) := by
    have hfn : (fun x => (-vZ (νE x)) * (vZ x) ^ 2) = fun x => -(vZ (νE x) * (vZ x) ^ 2) := by
      ext x; ring
    rw [hfn, integral_neg]
  linarith

/-- **Derived 3D Tate--suction balance (Eq. (34), `EXT-1` on `g = p_0 - Δρ g z` + Young--Laplace +
    surface divergence of `e_z`):** `Δρ g V = γ S_Γ - p_0 A_0`. -/
theorem pendant_tate_bal_of_div3D (γ drho_g p0 S_Gamma : ℝ)
    (E : Set Vec3) (W : Set Vec2)
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3) (H_M : Vec3 → ℝ)
    (hE_fin : volume E ≠ ⊤) (hW_fin : volume W ≠ ⊤)
    (h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R))
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hYL : ∀ᵐ x ∂μM, γ * H_M x = p0 - drho_g * vZ x)
    (h_div3D : PendantDiv3D E W μM νE)
    (h_surf_div_ez : ∫ x, H_M x * vZ (νE x) ∂μM = -S_Gamma) :
    drho_g * (volume E).toReal = γ * S_Gamma - p0 * (volume W).toReal := by
  rcases h_bdd with ⟨R, _, hRM⟩
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hintM : Integrable (fun x => vZ (νE x) * (p0 - drho_g * vZ x)) μM :=
    integrable_vZ_mul_of_bdd μM νE hmeas hunit R (|p0| + |drho_g| * max R 0) hRM
      (fun x => p0 - drho_g * vZ x) (continuous_const.sub (continuous_const.mul hcont_vZ))
      fun x hx => by
        rw [Real.norm_eq_abs]
        have h1 : |vZ x| ≤ R := le_trans (abs_vZ_le_norm x) hx
        calc |p0 - drho_g * vZ x|
            ≤ |p0| + |drho_g * vZ x| := abs_sub _ _
          _ = |p0| + |drho_g| * |vZ x| := by rw [abs_mul]
          _ ≤ |p0| + |drho_g| * max R 0 := by
              gcongr; exact le_trans h1 (le_max_left R 0)
  have hintW : IntegrableOn (fun xy : Vec2 => p0 - drho_g * vZ (vec3Pack xy 0)) W volume := by
    have hconst : (fun xy : Vec2 => p0 - drho_g * vZ (vec3Pack xy 0)) = fun _ => p0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst]; exact integrableOn_const hW_fin
  have hderiv : ∀ x : Vec3, HasDerivAt
      (fun z => p0 - drho_g * vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (-drho_g) (vZ x) := by
    intro x
    have hfun : (fun z => p0 - drho_g * vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) =
        fun z => p0 - drho_g * z := by
      ext z; simp [vZ_eq_apply, vec3Pack]
    rw [hfun]
    have h1 := (hasDerivAt_const (vZ x) p0).sub ((hasDerivAt_id (vZ x)).const_mul drho_g)
    convert h1 using 1
    · ext z; rfl
    · ring
  have hdiv := h_div3D (fun x => p0 - drho_g * vZ x) (fun _ => -drho_g) hderiv
    hintM hintW (integrableOn_const hE_fin)
  have hW_eval : (∫ xy in W, (p0 - drho_g * vZ (vec3Pack xy 0))) = p0 * (volume W).toReal := by
    have hconst : (fun xy : Vec2 => p0 - drho_g * vZ (vec3Pack xy 0)) = fun _ => p0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hE_eval : (∫ _ in E, (-drho_g)) = -(drho_g * (volume E).toReal) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  have hM_eval : (∫ x, vZ (νE x) * (p0 - drho_g * vZ x) ∂μM) = -(γ * S_Gamma) := by
    have hcongr : (∫ x, vZ (νE x) * (p0 - drho_g * vZ x) ∂μM) =
        ∫ x, γ * (H_M x * vZ (νE x)) ∂μM := by
      refine integral_congr_ae ?_
      filter_upwards [hYL] with x hx
      rw [← hx]; ring
    rw [hcongr, integral_const_mul, h_surf_div_ez]
    ring
  rw [hM_eval, hW_eval, hE_eval] at hdiv
  linarith

/-! ### Exact Bulk Scaling & Real 3D Pendant Virials -/

/-- Exact equality `pendantGVertReal ... lam = pendantGVert ... lam` for all `λ > 0`. -/
lemma pendantGVertReal_eq_pendantGVert (γ drho_g p0 W_wet : ℝ)
    (E : Set Vec3) (hE : MeasurableSet E)
    (μM : Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) (hlam : 0 < lam) :
    pendantGVertReal γ drho_g p0 W_wet E μM νE lam =
      pendantGVert γ p0 (volume E).toReal W_wet (-(drho_g * ∫ x in E, vZ x)) μM νE lam := by
  unfold pendantGVertReal pendantGVert
  rw [volume_image_vertScale lam hlam E, gravity_image_vertScale lam hlam E hE]
  ring

/-- Exact equality `pendantGHorizReal ... lam = pendantGHoriz ... lam` for all `λ > 0`. -/
lemma pendantGHorizReal_eq_pendantGHoriz (γ drho_g p0 θY : ℝ)
    (E : Set Vec3) (hE : MeasurableSet E) (W : Set Vec2)
    (μM : Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) (hlam : 0 < lam) :
    pendantGHorizReal γ drho_g p0 θY E W μM νE lam =
      pendantGHoriz γ p0 (volume E).toReal θY (volume W).toReal
        (-(drho_g * ∫ x in E, vZ x)) μM νE lam := by
  unfold pendantGHorizReal pendantGHoriz
  rw [volume_image_horizScale lam hlam E, gravity_image_horizScale lam hlam E hE,
    area_image_horizScale2D lam hlam W]
  ring

/-- Integral Cauchy--Schwarz lower bound on `I_z = ∫_M ν_z² dμ_M`:
    whenever `∫_M (-ν_z) dμ_M = A_0` and `|M| > 0`, `A_0² / |M| ≤ I_z` and hence
    `I_⊥ ≤ |M| - A_0² / |M|`. Proved directly from `0 ≤ ∫_M (ν_z + A_0 / |M|)² dμ_M`. -/
theorem area_cauchy_schwarz_integral
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3) (A0 : ℝ)
    (hM_pos : 0 < surfaceArea μM)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hproj : ∫ x, (-vZ (νE x)) ∂μM = A0) :
    A0 ^ 2 / surfaceArea μM ≤ normalZSqIntegral μM νE ∧
      normalPerpSqIntegral μM νE ≤ surfaceArea μM - A0 ^ 2 / surfaceArea μM := by
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral μM νE hmeas hunit
  have hint_nz : Integrable (fun x => vZ (νE x)) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs]
    have := abs_vZ_le_norm (νE x)
    linarith
  have hint_nz2 : Integrable (fun x => (vZ (νE x)) ^ 2) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.pow 2) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  set c := A0 / surfaceArea μM
  have hsq_nonneg : 0 ≤ ∫ x, (vZ (νE x) + c) ^ 2 ∂μM :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexpand : (∫ x, (vZ (νE x) + c) ^ 2 ∂μM) =
      normalZSqIntegral μM νE + 2 * c * (∫ x, vZ (νE x) ∂μM) + c ^ 2 * surfaceArea μM := by
    have h1 : (fun x => (vZ (νE x) + c) ^ 2) =
        fun x => (vZ (νE x) ^ 2 + (2 * c) * vZ (νE x)) + c ^ 2 * (1 : ℝ) := by
      ext x; ring
    have hint12 : Integrable (fun x => vZ (νE x) ^ 2 + (2 * c) * vZ (νE x)) μM :=
      hint_nz2.add (hint_nz.const_mul (2 * c))
    rw [h1, integral_add hint12 (integrable_const (c ^ 2 * 1)),
      integral_add hint_nz2 (hint_nz.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    rfl
  have hint_eq : (∫ x, vZ (νE x) ∂μM) = -A0 := by
    have : ∫ x, (-vZ (νE x)) ∂μM = -∫ x, vZ (νE x) ∂μM := integral_neg _
    linarith
  rw [hexpand, hint_eq] at hsq_nonneg
  have hM_ne : surfaceArea μM ≠ 0 := hM_pos.ne'
  have hsimp : 2 * c * (-A0) + c ^ 2 * surfaceArea μM = -(A0 ^ 2 / surfaceArea μM) := by
    simp only [c]
    field_simp [hM_ne]
    ring
  have hIz : A0 ^ 2 / surfaceArea μM ≤ normalZSqIntegral μM νE := by linarith
  exact ⟨hIz, by linarith⟩

/-- Vertical virial for a pendant drop derived directly from `deriv pendantGVert 1 = 0`:
    `p_0 V = γ I_⊥ - 2 U_p`. -/
theorem pendant_vertical_virial (γ p0 V W_wet Up : ℝ)
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hstat : deriv (pendantGVert γ p0 V W_wet Up μM νE) 1 = 0) :
    p0 * V = γ * normalPerpSqIntegral μM νE - 2 * Up := by
  have hA := hasDerivAt_areaVertScale μM νE hmeas hunit
  have h1 := (hA.const_mul γ).sub_const (γ * W_wet)
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * Up) (2 * Up) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const Up
  have h3 : HasDerivAt (fun lam : ℝ => lam * (p0 * V)) (p0 * V) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (p0 * V)
  have hcomb := (h1.sub h2).sub h3
  have hG : HasDerivAt (pendantGVert γ p0 V W_wet Up μM νE)
      (γ * normalPerpSqIntegral μM νE - 2 * Up - p0 * V) 1 := by
    have hfun : (fun lam : ℝ =>
        γ * areaVertScale μM νE lam - γ * W_wet - lam ^ 2 * Up - lam * (p0 * V)) =
        pendantGVert γ p0 V W_wet Up μM νE := rfl
    rw [← hfun]
    exact hcomb
  have hzero := hG.deriv.symm.trans hstat
  linarith

/-- Vertical virial for a real 3D pendant drop `E ⊂ {z < 0}` derived from `pendantGVertReal`:
    `p_0 |E| = γ I_⊥ - 2 Δρ g ∫_E |z| dV`. -/
theorem pendant_vertical_virial_real (γ drho_g p0 W_wet : ℝ)
    (E : Set Vec3) (hE : MeasurableSet E) (hE_neg : E ⊆ {x : Vec3 | vZ x < 0})
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hstat : deriv (pendantGVertReal γ drho_g p0 W_wet E μM νE) 1 = 0) :
    p0 * (volume E).toReal =
      γ * normalPerpSqIntegral μM νE - 2 * (drho_g * ∫ x in E, |vZ x|) := by
  have hev : pendantGVertReal γ drho_g p0 W_wet E μM νE =ᶠ[nhds (1 : ℝ)]
      pendantGVert γ p0 (volume E).toReal W_wet (-(drho_g * ∫ x in E, vZ x)) μM νE := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
    exact pendantGVertReal_eq_pendantGVert γ drho_g p0 W_wet E hE μM νE lam hlam
  have hstat' : deriv (pendantGVert γ p0 (volume E).toReal W_wet (-(drho_g * ∫ x in E, vZ x)) μM νE) 1 = 0 := by
    rw [← hev.deriv_eq]; exact hstat
  have hv := pendant_vertical_virial γ p0 (volume E).toReal W_wet (-(drho_g * ∫ x in E, vZ x))
    μM νE hmeas hunit hstat'
  have habs : (∫ x in E, |vZ x|) = -(∫ x in E, vZ x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hE fun x hx => abs_of_neg (hE_neg hx)
  rw [habs]
  linarith

/-- Horizontal virial for a homogeneous free-CL 3D pendant drop derived directly from
    `deriv pendantGHorizReal 1 = 0`. -/
theorem pendant_horizontal_virial (d : HomogeneousPendantDrop) :
    d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
      2 * d.γ * Real.cos d.θY * (volume d.W).toReal -
      2 * (d.drho_g * ∫ x in d.E, |vZ x|) - 2 * d.p0 * (volume d.E).toReal = 0 := by
  have : IsFiniteMeasure d.μM := d.hfin
  set V := (volume d.E).toReal
  set A0 := (volume d.W).toReal
  set Up := -(d.drho_g * ∫ x in d.E, vZ x)
  have hev : pendantGHorizReal d.γ d.drho_g d.p0 d.θY d.E d.W d.μM d.νE =ᶠ[nhds (1 : ℝ)]
      pendantGHoriz d.γ d.p0 V d.θY A0 Up d.μM d.νE := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
    exact pendantGHorizReal_eq_pendantGHoriz d.γ d.drho_g d.p0 d.θY d.E d.hE_meas d.W d.μM d.νE lam hlam
  have hstat' : deriv (pendantGHoriz d.γ d.p0 V d.θY A0 Up d.μM d.νE) 1 = 0 := by
    rw [← hev.deriv_eq]; exact d.h_horiz_stat
  have hA := hasDerivAt_areaHorizScale d.μM d.νE d.hmeas d.hunit
  have h1 := hA.const_mul d.γ
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.γ * Real.cos d.θY * A0))
      (2 * (d.γ * Real.cos d.θY * A0)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.γ * Real.cos d.θY * A0)
  have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * Up) (2 * Up) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const Up
  have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.p0 * V)) (2 * (d.p0 * V)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.p0 * V)
  have hcomb := ((h1.sub h2).sub h3).sub h4
  have hG : HasDerivAt (pendantGHoriz d.γ d.p0 V d.θY A0 Up d.μM d.νE)
      (d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
        2 * d.γ * Real.cos d.θY * A0 - 2 * Up - 2 * d.p0 * V) 1 := by
    have hfun : (fun lam : ℝ =>
        d.γ * areaHorizScale d.μM d.νE lam - lam ^ 2 * (d.γ * Real.cos d.θY * A0) -
          lam ^ 2 * Up - lam ^ 2 * (d.p0 * V)) =
        pendantGHoriz d.γ d.p0 V d.θY A0 Up d.μM d.νE := rfl
    have hderiv_eq :
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * (d.γ * Real.cos d.θY * A0) - 2 * Up - 2 * (d.p0 * V) =
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * d.γ * Real.cos d.θY * A0 - 2 * Up - 2 * d.p0 * V := by ring
    rw [← hfun, ← hderiv_eq]
    exact hcomb
  have hzero := hG.deriv.symm.trans hstat'
  have habs : (∫ x in d.E, |vZ x|) = -(∫ x in d.E, vZ x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun d.hE_meas fun x hx => abs_of_neg (d.hE_neg hx)
  rw [habs]
  linarith

/-! ### Theorem 4A: Universal Dirichlet Pressure-Stability Law, Zero Suction & Strict Tate Improvement -/

/-- Theorem 4A (Universal Dirichlet Pressure-Stability Law, Zero Suction, and Strict 3D
    Tate Improvement, Eqs. (20)--(22), `eq:thm4a_stab`--`eq:thm4a_tate`, plus Eq. (34)):
    For every Dirichlet pressure-stable 3D pendant drop `E ⊂ {z < 0}` (pinned or free,
    arbitrary nozzle shape and `θ_Y`), deriving all divergence identities from `PendantDiv3D`,
    `|∇_M z|² = 1 - ν_z²` from `surfGradSq`, and `0 < ∫ |A_M|² z²` unconditionally from
    `|A_M|² ≥ (1/2) H_M²`, Young--Laplace, and `V > 0`:
    (1) `Δρ g V = γ S_Γ - p_0 A_0` (Eq. (34)),
    (2) `(2 Δρ g V h̄) / γ + ∫ |A_M|² z² ≤ I_⊥ ≤ |M| - A_0² / |M|` (Eq. (20)),
    (3) `0 < ∫ |A_M|² z²`, `p_0 V ≥ γ ∫ |A_M|² z² > 0`, and `p_0 > 0` (Eq. (21), zero suction),
    (4) `Δρ g V ≤ γ S_Γ - (γ A_0 / V) ∫ |A_M|² z² < γ P_0` (Eq. (22), strict 3D Tate bound). -/
theorem theorem_4A_dirichlet_pressure_stability (d : PendantDrop) :
    let V := (volume d.E).toReal
    let A0 := (volume d.W).toReal
    let hBar := (∫ x in d.E, |vZ x|) / V
    let QA := ∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM
    0 < hBar ∧
      d.drho_g * V = d.γ * d.S_Gamma - d.p0 * A0 ∧
      (2 * d.drho_g * V * hBar) / d.γ + QA ≤ normalPerpSqIntegral d.μM d.νE ∧
      normalPerpSqIntegral d.μM d.νE ≤ surfaceArea d.μM - A0 ^ 2 / surfaceArea d.μM ∧
      0 < QA ∧
      d.γ * QA ≤ d.p0 * V ∧
      0 < d.p0 ∧
      d.drho_g * V ≤ d.γ * d.S_Gamma - (d.γ * A0 / V) * QA ∧
      d.drho_g * V < d.γ * d.P0 := by
  intro V A0 hBar QA
  have : IsFiniteMeasure d.μM := d.hfin
  rcases d.h_bdd with ⟨R, hRE, hRM⟩
  have hdepth := pendant_depth_pos d.E d.hE_meas d.hE_neg d.hE_fin d.hV_pos R hRE
  have hhBar_pos : 0 < hBar := div_pos hdepth.2 d.hV_pos
  have hVhBar : V * hBar = ∫ x in d.E, |vZ x| := by
    simp only [hBar]; exact mul_div_cancel₀ _ d.hV_pos.ne'
  have h_proj_A0 := pendant_proj_A0_of_div3D d.E d.W d.μM d.νE d.hW_fin d.hmeas d.hunit d.h_div3D
  have h_div_z2 := pendant_div_z2_of_div3D d.E d.W d.μM d.νE d.hE_meas d.hE_neg d.hE_fin
    ⟨R, hRE, hRM⟩ d.hmeas d.hunit d.h_div3D
  have h_tate_bal := pendant_tate_bal_of_div3D d.γ d.drho_g d.p0 d.S_Gamma d.E d.W d.μM d.νE d.H_M
    d.hE_fin d.hW_fin ⟨R, hRE, hRM⟩ d.hmeas d.hunit d.hYL d.h_div3D d.h_surf_div_ez
  have hvert := pendant_vertical_virial_real d.γ d.drho_g d.p0 d.W_wet d.E d.hE_meas d.hE_neg
    d.μM d.νE d.hmeas d.hunit d.h_vert_stat
  have hcs := area_cauchy_schwarz_integral d.μM d.νE A0 d.hM_pos d.hmeas d.hunit h_proj_A0
  -- Substitute `surfGradSq νE vZ = 1 - ν_z²` into `h_dirichlet_stab vZ`
  have hjac_raw := d.h_dirichlet_stab vZ d.hadm_z
  have hgrad_z : (∫ x, surfGradSq d.νE vZ x ∂d.μM) = normalPerpSqIntegral d.μM d.νE := by
    unfold normalPerpSqIntegral
    refine integral_congr_ae ?_
    filter_upwards [d.hunit] with x hx
    exact surfGradSq_vZ d.νE x hx
  have hdiv_neg : (∫ x, vZ (d.νE x) * (vZ x) ^ 2 ∂d.μM) = -(2 * ∫ x in d.E, |vZ x|) := by
    have hneg : (∫ x, (-vZ (d.νE x)) * (vZ x) ^ 2 ∂d.μM) =
        -(∫ x, vZ (d.νE x) * (vZ x) ^ 2 ∂d.μM) := by
      have hfn : (fun x => (-vZ (d.νE x)) * (vZ x) ^ 2) =
          fun x => -(vZ (d.νE x) * (vZ x) ^ 2) := by ext x; ring
      rw [hfn, integral_neg]
    linarith
  rw [hgrad_z, hdiv_neg] at hjac_raw
  have h_stab_γ : 2 * d.drho_g * (V * hBar) + d.γ * QA ≤ d.γ * normalPerpSqIntegral d.μM d.νE := by
    rw [hVhBar]; linarith
  have h1 : (2 * d.drho_g * V * hBar) / d.γ + QA ≤ normalPerpSqIntegral d.μM d.νE := by
    have hγ := d.hγ
    have : ((2 * d.drho_g * V * hBar) / d.γ + QA) * d.γ ≤
        normalPerpSqIntegral d.μM d.νE * d.γ := by
      have hrew : ((2 * d.drho_g * V * hBar) / d.γ + QA) * d.γ =
          2 * d.drho_g * (V * hBar) + d.γ * QA := by
        field_simp [hγ.ne']
      rw [hrew]; linarith
    exact le_of_mul_le_mul_right this hγ
  have hp0V : d.γ * QA ≤ d.p0 * V := by
    rw [← hVhBar] at hvert
    linarith
  -- Derive `0 < QA` unconditionally from `|A_M|² ≥ (1/2) H_M²`, Young--Laplace, and `V > 0`:
  have hQA_nonneg : 0 ≤ QA := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [d.hA_sq_ge] with x hx
    have hA0 : 0 ≤ d.A_M_sq x := le_trans (by positivity) hx
    exact mul_nonneg hA0 (sq_nonneg _)
  have hp0_nonneg : 0 ≤ d.p0 := by
    have h1' : 0 ≤ d.p0 * V := le_trans (mul_nonneg d.hγ.le hQA_nonneg) hp0V
    exact nonneg_of_mul_nonneg_left h1' d.hV_pos
  have hQA_pos : 0 < QA := by
    refine lt_of_le_of_ne hQA_nonneg (Ne.symm ?_)
    intro hQA_zero
    have hae_zero : (fun x => d.A_M_sq x * (vZ x) ^ 2) =ᵐ[d.μM] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ d.hA_sq_int).mp hQA_zero
      filter_upwards [d.hA_sq_ge] with x hx
      exact mul_nonneg (le_trans (by positivity) hx) (sq_nonneg _)
    have hvZ_zero : ∀ᵐ x ∂d.μM, vZ x = 0 := by
      rcases lt_or_eq_of_le d.hg with hg_pos | hg_zero
      · filter_upwards [hae_zero, d.hA_sq_ge, d.hYL, d.hM_neg] with x hx0 hxA hxYL hxneg
        simp only [Pi.zero_apply] at hx0
        have hHsq : (1 / 2 : ℝ) * (d.H_M x) ^ 2 * (vZ x) ^ 2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hxA (sq_nonneg (vZ x))
          linarith
        have hHz : d.H_M x * vZ x = 0 := by
          have : (d.H_M x * vZ x) ^ 2 ≤ 0 := by nlinarith
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        have hpz : (d.p0 - d.drho_g * vZ x) * vZ x = 0 := by
          rw [← hxYL]; linear_combination d.γ * hHz
        by_contra hne
        have hz_neg : vZ x < 0 := lt_of_le_of_ne hxneg hne
        have hpos_factor : 0 < d.p0 - d.drho_g * vZ x := by nlinarith
        exact (mul_ne_zero hpos_factor.ne' hne) hpz
      · -- `drho_g = 0`: vertical virial gives `p0 * V = γ * I_⊥ > 0` via `h_div_x`!
        have hIperp_pos : 0 < normalPerpSqIntegral d.μM d.νE :=
          normalPerpSqIntegral_pos_of_div_x d.μM d.νE V d.hV_pos d.hmeas d.hunit d.h_div_x
        have hp0_pos0 : 0 < d.p0 := by
          have hmul : 0 < d.p0 * V := by
            rw [← hg_zero, zero_mul, mul_zero, sub_zero] at hvert
            rw [hvert]; exact mul_pos d.hγ hIperp_pos
          exact pos_of_mul_pos_left hmul d.hV_pos.le
        filter_upwards [hae_zero, d.hA_sq_ge, d.hYL] with x hx0 hxA hxYL
        simp only [Pi.zero_apply] at hx0
        have hHsq : (1 / 2 : ℝ) * (d.H_M x) ^ 2 * (vZ x) ^ 2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hxA (sq_nonneg (vZ x))
          linarith
        have hHz : d.H_M x * vZ x = 0 := by
          have : (d.H_M x * vZ x) ^ 2 ≤ 0 := by nlinarith
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        have hpz : d.p0 * vZ x = 0 := by
          have hYL0 : d.γ * d.H_M x = d.p0 := by rw [← hg_zero, zero_mul, sub_zero] at hxYL; exact hxYL
          rw [← hYL0]; linear_combination d.γ * hHz
        exact (mul_eq_zero.mp hpz).resolve_left hp0_pos0.ne'
    have hint_zero : (∫ x, (-vZ (d.νE x)) * (vZ x) ^ 2 ∂d.μM) = 0 := by
      have hcongr : (fun x => (-vZ (d.νE x)) * (vZ x) ^ 2) =ᵐ[d.μM] (fun _ => (0 : ℝ)) := by
        filter_upwards [hvZ_zero] with x hx
        simp [hx]
      rw [integral_congr_ae hcongr, integral_zero]
    linarith [hdepth.2]
  have hp0_pos : 0 < d.p0 := by
    have hpos : 0 < d.γ * QA := mul_pos d.hγ hQA_pos
    have hV := d.hV_pos
    nlinarith
  have hp0_ge : d.γ * QA / V ≤ d.p0 := (div_le_iff₀ d.hV_pos).mpr (by linarith)
  have htate1 : d.drho_g * V ≤ d.γ * d.S_Gamma - (d.γ * A0 / V) * QA := by
    have hmul : (d.γ * A0 / V) * QA ≤ d.p0 * A0 := by
      have hrew : (d.γ * A0 / V) * QA = (d.γ * QA / V) * A0 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hp0_ge d.hA0_pos.le
    linarith
  have htate_strict : d.drho_g * V < d.γ * d.P0 := by
    have hS : d.γ * d.S_Gamma ≤ d.γ * d.P0 := mul_le_mul_of_nonneg_left d.hS_le d.hγ.le
    have hcorr : 0 < (d.γ * A0 / V) * QA := by
      have := d.hγ; have := d.hA0_pos; have := d.hV_pos; positivity
    linarith
  exact ⟨hhBar_pos, h_tate_bal, h1, hcs.2, hQA_pos, hp0V, hp0_pos, htate1, htate_strict⟩

/-! ### Constructed 3D Lower Hemisphere: Exact Volume, Surface Integrals, Eq. (21) Equality & Picone Stability -/

/-- Exact 3D volume of the constructed lower hemisphere `hemisphereSet R`: `|E_hemi(R)| = (2/3) π R³`. -/
theorem volume_hemisphereSet (R : ℝ) (hR : 0 < R) :
    (volume (hemisphereSet R)).toReal = (2 / 3 : ℝ) * Real.pi * R ^ 3 := by
  let refZ : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] }
  have hdet : LinearMap.det refZ = -1 := by
    let hb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix hb]
    have hmat : LinearMap.toMatrix hb hb refZ = Matrix.diagonal ![1, 1, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hb, LinearMap.toMatrix_apply, refZ, Matrix.diagonal]
    rw [hmat, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have himg : refZ '' sphericalCapSet R (Real.pi / 2) = hemisphereSet R := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyz, hysq⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show -y 2 < 0; linarith
      · show y 0 ^ 2 + y 1 ^ 2 + (-y 2) ^ 2 < R ^ 2
        rw [Real.cos_pi_div_two, mul_zero, add_zero] at hysq
        linarith
    · intro ⟨hxz, hxsq⟩
      refine ⟨refZ x, ⟨?_, ?_⟩, ?_⟩
      · show 0 < -x 2; linarith
      · show x 0 ^ 2 + x 1 ^ 2 + (-x 2 + R * Real.cos (Real.pi / 2)) ^ 2 < R ^ 2
        rw [Real.cos_pi_div_two, mul_zero, add_zero]; linarith
      · ext i; fin_cases i <;> simp [refZ]
  rw [← himg, Measure.addHaar_image_linearMap volume refZ, hdet, abs_neg, abs_one,
    ENNReal.ofReal_one, one_mul]
  have hcap := volume_sphericalCapSet R (Real.pi / 2) hR (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two] at hcap
  linarith

/-- Helper: integrating a `θ`-independent continuous function `g(α)` against `hemisphereMeasure R`. -/
lemma integral_hemisphereMeasure_of_rad (R : ℝ) (hR : 0 < R) (f : Vec3 → ℝ) (g : ℝ → ℝ)
    (hf : Continuous f) (_hg : Continuous g)
    (hfg : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      f (hemisphereParam R (α, θ)) = g α) :
    ∫ x, f x ∂(hemisphereMeasure R) =
      2 * Real.pi * R ^ 2 * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * g α := by
  have hparam_cont : Continuous (hemisphereParam R) := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)) ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · dsimp; fun_prop
    · dsimp; fun_prop
    · dsimp; fun_prop
  unfold hemisphereMeasure
  rw [integral_map hparam_cont.aemeasurable hf.aestronglyMeasurable]
  set I := Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  have hI_meas : MeasurableSet I := measurableSet_Ioo.prod measurableSet_Ioo
  have hdens_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (R ^ 2 * Real.sin p.1)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).measurable
  have hdens_lt : ∀ᵐ p ∂(volume.restrict I),
      ENNReal.ofReal (R ^ 2 * Real.sin p.1) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hcongr : ∫ p in I, (ENNReal.ofReal (R ^ 2 * Real.sin p.1)).toReal • f (hemisphereParam R p) =
      ∫ p in Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        (fun α => R ^ 2 * Real.sin α * g α) p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 ∂(volume.prod volume) := by
    refine setIntegral_congr_fun hI_meas fun p hp => ?_
    have hsin_nonneg : 0 ≤ Real.sin p.1 :=
      Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2, Real.pi_pos])
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hfg p.1 hp.1 p.2 hp.2, mul_one]
  rw [hcongr, setIntegral_prod_mul (f := fun α => R ^ 2 * Real.sin α * g α) (g := fun _ : ℝ => (1 : ℝ))]
  have hθ : ∫ _ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hα : (∫ α in Set.Ioo (0 : ℝ) (Real.pi / 2), R ^ 2 * Real.sin α * g α) =
      R ^ 2 * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * g α := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    have hfn : (fun α => R ^ 2 * Real.sin α * g α) = fun α => R ^ 2 * (Real.sin α * g α) := by
      ext α; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [hθ, hα]
  ring

/-- **Theorem 4A (Constructed 3D Lower Hemisphere Exact Equality in Eq. (21) & Exact Surface Integrals):**
    On the actual 3D lower hemisphere `hemisphereSet R` equipped with exact 2D surface measure
    `hemisphereMeasure R`, outward unit normal `ν(x) = R⁻¹ • x`, `|A_M|² = 2 / R²`, and
    `p_0 = 2 γ / R` at `g = 0`:
    (1) `|E_hemi(R)| = (2/3) π R³`,
    (2) `|M_hemi(R)| = 2 π R²`,
    (3) `∫ (-ν_z) dμ_hemi = π R²` (exact circular ceiling footprint area),
    (4) `I_⊥ = ∫ (1 - ν_z²) dμ_hemi = (4/3) π R²`,
    (5) `∫ |A_M|² z² dμ_hemi = (4/3) π R²`, and
    (6) `p_0 |E_hemi(R)| = γ ∫ |A_M|² z² dμ_hemi` (exact equality in Eq. (21)). -/
theorem theorem_4A_hemisphere_3D_sharpness (γ R : ℝ) (hR : 0 < R) :
    let μ := hemisphereMeasure R
    let ν : Vec3 → Vec3 := fun x => R⁻¹ • x
    (volume (hemisphereSet R)).toReal = (2 / 3 : ℝ) * Real.pi * R ^ 3 ∧
      surfaceArea μ = 2 * Real.pi * R ^ 2 ∧
      (∫ x, (-vZ (ν x)) ∂μ) = Real.pi * R ^ 2 ∧
      normalPerpSqIntegral μ ν = (4 / 3 : ℝ) * Real.pi * R ^ 2 ∧
      (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) = (4 / 3 : ℝ) * Real.pi * R ^ 2 ∧
      (2 * γ / R) * (volume (hemisphereSet R)).toReal =
        γ * (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) := by
  intro μ ν
  have hV := volume_hemisphereSet R hR
  have hRne : R ≠ 0 := hR.ne'
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hsin_int : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α = 1 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => (-1 : ℝ) * Real.cos t) (Real.sin α) α := fun α _ => by
      have h := (Real.hasDerivAt_cos α).const_mul (-1 : ℝ)
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Real.continuous_sin.intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two]
  have harea : surfaceArea μ = 2 * Real.pi * R ^ 2 := by
    unfold surfaceArea
    rw [integral_hemisphereMeasure_of_rad R hR (fun _ => 1) (fun _ => 1) continuous_const continuous_const
      (fun _ _ _ _ => rfl)]
    simp only [mul_one, hsin_int]
  have hproj : (∫ x, (-vZ (ν x)) ∂μ) = Real.pi * R ^ 2 := by
    have hcont : Continuous (fun x : Vec3 => -vZ (ν x)) :=
      (hcont_vZ.comp (continuous_id.const_smul R⁻¹)).neg
    rw [integral_hemisphereMeasure_of_rad R hR _ Real.cos hcont Real.continuous_cos ?_]
    · have hsc : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * Real.cos α = 1 / 2 := by
        have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt (fun t => (Real.sin t) ^ 2 / 2) (Real.sin α * Real.cos α) α := fun α _ => by
          have h := ((Real.hasDerivAt_sin α).pow 2).div_const 2
          convert h using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
        simp [Real.sin_pi_div_two]
      rw [hsc]; ring
    · intro α _ θ _
      have hz : vZ (ν (hemisphereParam R (α, θ))) = R⁻¹ * (-R * Real.cos α) := by
        simp [ν, vZ_eq_apply, hemisphereParam]
      rw [hz]; field_simp [hRne]
  have hsin3 : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * (Real.cos α) ^ 2 = 1 / 3 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => -(Real.cos t) ^ 3 / 3) (Real.sin α * (Real.cos α) ^ 2) α := fun α _ => by
      have h := (((Real.hasDerivAt_cos α).pow 3).neg).div_const 3
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two]; norm_num
  have hQA : (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) = (4 / 3 : ℝ) * Real.pi * R ^ 2 := by
    have hcont : Continuous (fun x : Vec3 => (2 / R ^ 2) * (vZ x) ^ 2) :=
      continuous_const.mul (hcont_vZ.pow 2)
    rw [integral_hemisphereMeasure_of_rad R hR _ (fun α => 2 * (Real.cos α) ^ 2) hcont
      (continuous_const.mul (Real.continuous_cos.pow 2)) ?_]
    · have hfn : (fun α => Real.sin α * (2 * (Real.cos α) ^ 2)) =
          fun α => 2 * (Real.sin α * (Real.cos α) ^ 2) := by ext α; ring
      rw [hfn, intervalIntegral.integral_const_mul, hsin3]; ring
    · intro α _ θ _
      have hz : vZ (hemisphereParam R (α, θ)) = -R * Real.cos α := by
        simp [vZ_eq_apply, hemisphereParam]
      rw [hz]; field_simp [hRne]
  have hIperp : normalPerpSqIntegral μ ν = (4 / 3 : ℝ) * Real.pi * R ^ 2 := by
    unfold normalPerpSqIntegral
    have hcont : Continuous (fun x : Vec3 => 1 - (vZ (ν x)) ^ 2) :=
      continuous_const.sub ((hcont_vZ.comp (continuous_id.const_smul R⁻¹)).pow 2)
    rw [integral_hemisphereMeasure_of_rad R hR _ (fun α => 1 - (Real.cos α) ^ 2) hcont
      (continuous_const.sub (Real.continuous_cos.pow 2)) ?_]
    · have hfn : (fun α => Real.sin α * (1 - (Real.cos α) ^ 2)) =
          fun α => Real.sin α - Real.sin α * (Real.cos α) ^ 2 := by ext α; ring
      have hint1 : IntervalIntegrable (fun α => Real.sin α) volume (0 : ℝ) (Real.pi / 2) :=
        Real.continuous_sin.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun α => Real.sin α * (Real.cos α) ^ 2) volume (0 : ℝ) (Real.pi / 2) :=
        (by fun_prop : Continuous fun α => Real.sin α * (Real.cos α) ^ 2).intervalIntegrable _ _
      rw [hfn, intervalIntegral.integral_sub hint1 hint2, hsin_int, hsin3]
      ring
    · intro α _ θ _
      have hz : vZ (ν (hemisphereParam R (α, θ))) = R⁻¹ * (-R * Real.cos α) := by
        simp [ν, vZ_eq_apply, hemisphereParam]
      rw [hz]; field_simp [hRne]
  have heq21 : (2 * γ / R) * (volume (hemisphereSet R)).toReal =
      γ * (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) := by
    rw [hV, hQA]; field_simp [hRne]; ring
  exact ⟨hV, harea, hproj, hIperp, hQA, heq21⟩

/-- **Dirichlet Pressure-Stability of the 3D Lower Hemisphere at `g = 0` (Picone's Identity,
    proved from scratch in Lean):**
    On `S²_-(R)` (where `|A_M|² = 2 / R²` and the first Dirichlet eigenfunction is `cos α = -z / R`),
    for every `C¹` boundary-vanishing perturbation `φ(α) = cos α · w(α)` (vanishing at the contact
    line `α = π/2`), the exact Picone identity yields
    `∫_0^{π/2} sin α [(φ'(α))² - 2 φ(α)²] dα = ∫_0^{π/2} sin α cos² α (w'(α))² dα ≥ 0`,
    with exact equality `= 0` at the bifurcation mode `φ(α) = -R cos α = z` (`w ≡ -R`). -/
theorem hemisphere_dirichlet_picone_stability (w w' : ℝ → ℝ)
    (hw_deriv : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt w (w' α) α)
    (hw_cont : ContinuousOn w (Set.uIcc 0 (Real.pi / 2)))
    (hw'_cont : ContinuousOn w' (Set.uIcc 0 (Real.pi / 2))) :
    (∫ α in (0 : ℝ)..(Real.pi / 2),
        Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 -
          2 * (Real.cos α * w α) ^ 2)) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2 ∧
    0 ≤ ∫ α in (0 : ℝ)..(Real.pi / 2),
        Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 -
          2 * (Real.cos α * w α) ^ 2) := by
  let F : ℝ → ℝ := fun α => (Real.sin α) ^ 2 * Real.cos α * (w α) ^ 2
  let F' : ℝ → ℝ := fun α =>
    (2 * Real.sin α * (Real.cos α) ^ 2 - (Real.sin α) ^ 3) * (w α) ^ 2 +
      2 * (Real.sin α) ^ 2 * Real.cos α * w α * w' α
  have hF_deriv : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (F' α) α := by
    intro α hα
    have h1 : HasDerivAt (fun t => (Real.sin t) ^ 2) (2 * Real.sin α * Real.cos α) α := by
      have := (Real.hasDerivAt_sin α).pow 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun t => (Real.sin t) ^ 2 * Real.cos t)
        (2 * Real.sin α * (Real.cos α) ^ 2 - (Real.sin α) ^ 3) α := by
      have := h1.mul (Real.hasDerivAt_cos α)
      convert this using 1; ring
    have h3 : HasDerivAt (fun t => (w t) ^ 2) (2 * w α * w' α) α := by
      have := (hw_deriv α hα).pow 2
      convert this using 1; ring
    have h4 := h2.mul h3
    convert h4 using 1
    simp only [F']; ring
  have hF'_int : IntervalIntegrable F' volume (0 : ℝ) (Real.pi / 2) := by
    have hcont : ContinuousOn F' (Set.uIcc 0 (Real.pi / 2)) := by
      unfold F'
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable
  have hF_zero : ∫ α in (0 : ℝ)..(Real.pi / 2), F' α = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int]
    simp [F, Real.cos_pi_div_two]
  have hpicone_pt : ∀ α,
      Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 - 2 * (Real.cos α * w α) ^ 2) =
      Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2 - F' α := by
    intro α; simp only [F']; ring
  have hrhs_int : IntervalIntegrable (fun α => Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2)
      volume (0 : ℝ) (Real.pi / 2) := by
    have hcont : ContinuousOn (fun α => Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2)
        (Set.uIcc 0 (Real.pi / 2)) := by
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable
  have heq : (∫ α in (0 : ℝ)..(Real.pi / 2),
        Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 - 2 * (Real.cos α * w α) ^ 2)) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2 := by
    have hfun : (fun α => Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 -
          2 * (Real.cos α * w α) ^ 2)) =
        fun α => Real.sin α * (Real.cos α) ^ 2 * (w' α) ^ 2 - F' α := funext hpicone_pt
    rw [hfun, intervalIntegral.integral_sub hrhs_int hF'_int, hF_zero, sub_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact intervalIntegral.integral_nonneg (by positivity) fun α hα => by
    have hsin : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    positivity

/-- Scalar hemisphere sharpness identity (kept alongside the full 3D hemisphere theorem for
    direct algebraic comparison): at `g = 0` on a lower hemisphere of radius `R > 0`,
    `(2 γ / R) ((2/3) π R³) = γ · 2 π R² ∫_0^1 (2 / R²) (R u)² du`. -/
theorem theorem_4A_hemisphere_sharpness (γ R : ℝ) (hR : R ≠ 0) :
    (2 * γ / R) * ((2 / 3 : ℝ) * Real.pi * R ^ 3) =
      γ * (2 * Real.pi * R ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), (2 / R ^ 2) * (R * u) ^ 2) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
      HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * u ^ 2) u := by
    intro u _
    have hp := (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
    convert hp using 1; ring
  have hsimp : (fun u : ℝ => (2 / R ^ 2) * (R * u) ^ 2) = fun u : ℝ => 2 * u ^ 2 := by
    ext u; field_simp [hR]
  rw [hsimp]
  have hint : IntervalIntegrable (fun u : ℝ => 2 * u ^ 2) volume (0 : ℝ) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hR]
  ring

/-! ### Theorem 4B: Exact 2-to-1 Sessile-vs-Pendant Duality & Hydrophobic Quadratic Ceilings -/

/-- Theorem 4B (Exact 2-to-1 Sessile-vs-Pendant Duality and Hydrophobic Quadratic Ceilings,
    Eqs. (23)--(25), `eq:thm4b_dual`--`eq:thm4b_hyd`):
    On a homogeneous ceiling with a free contact line, deriving footprint projection and
    Tate--suction balance from `PendantDiv3D` and bulk scaling from `pendantGVertReal`/`pendantGHorizReal`:
    (1) `p_0 V = 2 γ (I_z - cos θ_Y A_0)`,
    (2) `|U_grav| = (1/2) F_cap - (3/4) p_0 V`, so `|U_grav| < (1/2) F_cap ↔ p_0 > 0`,
    (3) for hydrophobic ceilings (`θ_Y ≥ π/2`), `p_0 V ≥ 2 γ A_0 (-cos θ_Y + A_0 / |M|) > 0`
        and `|U_grav| < (1/2) F_cap`, and
    (4) when additionally `g > 0`, the hydrophobic quadratic volume inequality, hydraulic-radius
        bound `A_0 / P_0 ≤ l_c sin θ_Y / √(8(-cos θ_Y + A_0/|M|))`, and strict Tate root bound
        `V ≤ (l_c² sin θ_Y P_0 / 2)(1 + √(1 - 8 A_0²(-cos θ_Y + A_0/|M|)/(l_c² sin² θ_Y P_0²))) < l_c² sin θ_Y P_0` hold. -/
theorem theorem_4B_duality_and_hydrophobic_ceilings (d : HomogeneousPendantDrop) :
    let V := (volume d.E).toReal
    let A0 := (volume d.W).toReal
    let Up := d.drho_g * ∫ x in d.E, |vZ x|
    d.p0 * V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * A0) ∧
      Up = (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) - (3 / 4 : ℝ) * (d.p0 * V) ∧
      (Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) ↔ 0 < d.p0) ∧
      (Real.pi / 2 ≤ d.θY →
        2 * d.γ * A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) ≤ d.p0 * V ∧
          0 < d.p0 ∧
          Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0)) ∧
      (Real.pi / 2 ≤ d.θY → 0 < d.drho_g →
        let K0 := -Real.cos d.θY + A0 / surfaceArea d.μM
        let lc2 := d.γ / d.drho_g
        d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V + 2 * d.γ * A0 ^ 2 * K0 ≤ 0 ∧
          A0 / d.P0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) ∧
          V ≤ (lc2 * Real.sin d.θY * d.P0 / 2) *
              (1 + Real.sqrt (1 - 8 * A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2))) ∧
          V < lc2 * Real.sin d.θY * d.P0) := by
  intro V A0 Up
  have : IsFiniteMeasure d.μM := d.hfin
  have h_proj_A0 := pendant_proj_A0_of_div3D d.E d.W d.μM d.νE d.hW_fin d.hmeas d.hunit d.h_div3D
  have h_tate_bal := pendant_tate_bal_of_div3D d.γ d.drho_g d.p0 (Real.sin d.θY * d.P0)
    d.E d.W d.μM d.νE d.H_M d.hE_fin d.hW_fin d.h_bdd d.hmeas d.hunit d.hYL d.h_div3D d.h_surf_div_ez
  have hvert := pendant_vertical_virial_real d.γ d.drho_g d.p0 (Real.cos d.θY * A0)
    d.E d.hE_meas d.hE_neg d.μM d.νE d.hmeas d.hunit d.h_vert_stat
  have hhoriz := pendant_horizontal_virial d
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral d.μM d.νE d.hmeas d.hunit
  have hγpart : d.γ * normalPerpSqIntegral d.μM d.νE + d.γ * normalZSqIntegral d.μM d.νE =
      d.γ * surfaceArea d.μM := by linear_combination d.γ * hpart
  have hFcap : Fcap d.γ d.μM (Real.cos d.θY * A0) =
      d.γ * (surfaceArea d.μM - Real.cos d.θY * A0) := rfl
  have hp0 : d.p0 * V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * A0) := by
    linarith
  have hUp_eq : Up = (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) -
      (3 / 4 : ℝ) * (d.p0 * V) := by linarith
  have hiff : Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) ↔ 0 < d.p0 := by
    constructor
    · intro hlt
      have hpos : 0 < d.p0 * V := by linarith
      have hV := d.hV_pos
      nlinarith
    · intro hp
      have hpos : 0 < d.p0 * V := mul_pos hp d.hV_pos
      linarith
  have hhydro : Real.pi / 2 ≤ d.θY →
      2 * d.γ * A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) ≤ d.p0 * V ∧
        0 < d.p0 ∧
        Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) := by
    intro hθ
    have hγ := d.hγ; have hA0 := d.hA0_pos
    have hcs := (area_cauchy_schwarz_integral d.μM d.νE A0 d.hM_pos d.hmeas d.hunit h_proj_A0).1
    have hcos_nonpos : Real.cos d.θY ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [d.hθpi, Real.pi_pos])
    have hp0_ge : 2 * d.γ * A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) ≤ d.p0 * V := by
      have h1 : A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) ≤
          normalZSqIntegral d.μM d.νE - Real.cos d.θY * A0 := by
        have hrew : A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) =
            A0 ^ 2 / surfaceArea d.μM - Real.cos d.θY * A0 := by ring
        rw [hrew]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * d.γ)
      linarith
    have hK0_pos : 0 < -Real.cos d.θY + A0 / surfaceArea d.μM := by
      have : 0 < A0 / surfaceArea d.μM := div_pos d.hA0_pos d.hM_pos
      linarith
    have hp0V_pos : 0 < d.p0 * V := lt_of_lt_of_le (by positivity) hp0_ge
    have hp0_pos : 0 < d.p0 := by have := d.hV_pos; nlinarith
    exact ⟨hp0_ge, hp0_pos, hiff.mpr hp0_pos⟩
  refine ⟨hp0, hUp_eq, hiff, hhydro, ?_⟩
  intro hθ hg_pos
  dsimp only
  have hγ := d.hγ; have hA0 := d.hA0_pos; have hP0 := d.hP0; have hV := d.hV_pos
  set K0 := -Real.cos d.θY + A0 / surfaceArea d.μM
  set lc2 := d.γ / d.drho_g
  have hcos_nonpos : Real.cos d.θY ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [d.hθpi, Real.pi_pos])
  have hK0_pos : 0 < K0 := by
    have : 0 < A0 / surfaceArea d.μM := div_pos d.hA0_pos d.hM_pos
    linarith
  have hsin_pos : 0 < Real.sin d.θY := Real.sin_pos_of_pos_of_lt_pi d.hθ0 d.hθpi
  have hlc2_pos : 0 < lc2 := div_pos d.hγ hg_pos
  have hp0_ge := (hhydro hθ).1
  have hquad : d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V + 2 * d.γ * A0 ^ 2 * K0 ≤ 0 := by
    have hmul : d.drho_g * V ^ 2 = (d.γ * Real.sin d.θY * d.P0) * V - (d.p0 * V) * A0 := by
      linear_combination V * h_tate_bal
    have h2 : 2 * d.γ * A0 ^ 2 * K0 ≤ (d.p0 * V) * A0 := by
      have := mul_le_mul_of_nonneg_right hp0_ge d.hA0_pos.le
      linarith
    linarith
  have hdisc : 8 * d.drho_g * d.γ * A0 ^ 2 * K0 ≤ (d.γ * Real.sin d.θY * d.P0) ^ 2 := by
    have h4 : 4 * d.drho_g * (d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V +
        2 * d.γ * A0 ^ 2 * K0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
    nlinarith [sq_nonneg (2 * d.drho_g * V - d.γ * Real.sin d.θY * d.P0)]
  have hhyd : A0 / d.P0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) := by
    have hsq_le : (A0 / d.P0) ^ 2 ≤ (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0)) ^ 2 := by
      have hsq_lc : Real.sqrt lc2 ^ 2 = lc2 := Real.sq_sqrt hlc2_pos.le
      have hsq_8K : Real.sqrt (8 * K0) ^ 2 = 8 * K0 := Real.sq_sqrt (by positivity)
      have hP0_ne : d.P0 ≠ 0 := d.hP0.ne'
      have h8K_ne : (8 * K0) ≠ 0 := by positivity
      have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
      have hγ_ne : d.γ ≠ 0 := d.hγ.ne'
      have hR : (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0)) ^ 2 =
          (lc2 * Real.sin d.θY ^ 2) / (8 * K0) := by
        rw [div_pow, mul_pow, hsq_lc, hsq_8K]
      rw [hR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsimp : A0 ^ 2 * (8 * K0) ≤ lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
        have hmul := div_le_div_of_nonneg_right hdisc (by positivity : 0 ≤ d.drho_g * d.γ)
        have hL : 8 * d.drho_g * d.γ * A0 ^ 2 * K0 / (d.drho_g * d.γ) = A0 ^ 2 * (8 * K0) := by
          field_simp [hg_ne, hγ_ne]
        have hR' : (d.γ * Real.sin d.θY * d.P0) ^ 2 / (d.drho_g * d.γ) =
            lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
          simp only [lc2]; field_simp [hg_ne, hγ_ne]
        linarith
      exact hsimp
    have hR0 : 0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) := by positivity
    have hL0 : 0 ≤ A0 / d.P0 := by positivity
    nlinarith [sq_nonneg (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) - A0 / d.P0)]
  set B := lc2 * Real.sin d.θY * d.P0
  have hB_pos : 0 < B := by positivity
  set D := 1 - 8 * A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2)
  have hD_nonneg : 0 ≤ D := by
    have hden_pos : 0 < lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by positivity
    rw [sub_nonneg, div_le_one hden_pos]
    have hmul := div_le_div_of_nonneg_right hdisc (by positivity : 0 ≤ d.drho_g * d.γ)
    have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
    have hγ_ne : d.γ ≠ 0 := d.hγ.ne'
    have hL : 8 * d.drho_g * d.γ * A0 ^ 2 * K0 / (d.drho_g * d.γ) = 8 * A0 ^ 2 * K0 := by
      field_simp [hg_ne, hγ_ne]
    have hR : (d.γ * Real.sin d.θY * d.P0) ^ 2 / (d.drho_g * d.γ) =
        lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
      simp only [lc2]; field_simp [hg_ne, hγ_ne]
    linarith
  have hD_lt1 : D < 1 := by
    have : 0 < 8 * A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2) := by positivity
    linarith
  have hV_root : V ≤ (B / 2) * (1 + Real.sqrt D) := by
    have hsq_le : (2 * V - B) ^ 2 ≤ (B * Real.sqrt D) ^ 2 := by
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
      have h4 : 4 * (d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V +
          2 * d.γ * A0 ^ 2 * K0) / d.drho_g ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hquad) hg_pos.le
      have hB_sq : (B * Real.sqrt D) ^ 2 = B ^ 2 - 8 * lc2 * A0 ^ 2 * K0 := by
        rw [mul_pow, hsqD]
        simp only [B, D]
        have hlc_ne : lc2 ≠ 0 := hlc2_pos.ne'
        have hsin_ne : Real.sin d.θY ≠ 0 := hsin_pos.ne'
        have hP0_ne : d.P0 ≠ 0 := d.hP0.ne'
        field_simp [hlc_ne, hsin_ne, hP0_ne]
      have hrew : 4 * (d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V +
          2 * d.γ * A0 ^ 2 * K0) / d.drho_g =
          (2 * V - B) ^ 2 - (B ^ 2 - 8 * lc2 * A0 ^ 2 * K0) := by
        simp only [B, lc2]
        have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
        field_simp [hg_ne]; ring
      linarith
    have hBsq_nonneg : 0 ≤ B * Real.sqrt D := by positivity
    have hlin : 2 * V - B ≤ B * Real.sqrt D := by
      nlinarith [sq_nonneg (B * Real.sqrt D - (2 * V - B))]
    linarith
  have hV_lt : V < B := by
    have hsq_lt : Real.sqrt D < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hD_nonneg hD_lt1
    nlinarith
  exact ⟨hquad, hhyd, hV_root, hV_lt⟩

/-- **Combined Theorem 4A + 4B Duality Corollary:**
    On a homogeneous ceiling with a free contact line at ANY `θ_Y ∈ (0, π)`, every Dirichlet
    pressure-stable 3D pendant drop obeys `|U_grav(E)| < (1/2) F_cap(E)`. -/
theorem theorem_4AB_pressure_stable_half_cap (d : HomogeneousPendantDrop)
    (A_M_sq : Vec3 → ℝ)
    (hM_neg : ∀ᵐ x ∂d.μM, vZ x ≤ 0)
    (hA_sq_int : Integrable (fun x => A_M_sq x * (vZ x) ^ 2) d.μM)
    (hA_sq_ge : ∀ᵐ x ∂d.μM, (1 / 2 : ℝ) * (d.H_M x) ^ 2 ≤ A_M_sq x)
    (h_div_x : ∫ x, x 0 * (d.νE x 0) ∂d.μM = (volume d.E).toReal)
    (isAdmissibleH01 : (Vec3 → ℝ) → Prop)
    (hadm_z : isAdmissibleH01 vZ)
    (h_dirichlet_stab : ∀ φ : Vec3 → ℝ,
      isAdmissibleH01 φ →
      0 ≤ d.γ * ((∫ x, surfGradSq d.νE φ x ∂d.μM) - ∫ x, A_M_sq x * (φ x) ^ 2 ∂d.μM) +
        d.drho_g * ∫ x, vZ (d.νE x) * (φ x) ^ 2 ∂d.μM) :
    d.drho_g * (∫ x in d.E, |vZ x|) <
      (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * (volume d.W).toReal) := by
  let dp : PendantDrop :=
    { γ := d.γ, drho_g := d.drho_g, p0 := d.p0, P0 := d.P0,
      W_wet := Real.cos d.θY * (volume d.W).toReal,
      S_Gamma := Real.sin d.θY * d.P0,
      E := d.E, W := d.W, μM := d.μM, νE := d.νE, H_M := d.H_M, A_M_sq := A_M_sq,
      hγ := d.hγ, hg := d.hg, hP0 := d.hP0,
      hS_le := by
        have hsin1 : Real.sin d.θY ≤ 1 := Real.sin_le_one d.θY
        nlinarith [d.hP0],
      hE_meas := d.hE_meas, hE_neg := d.hE_neg, hE_fin := d.hE_fin, hV_pos := d.hV_pos,
      hW_meas := d.hW_meas, hW_fin := d.hW_fin, hA0_pos := d.hA0_pos,
      h_bdd := d.h_bdd, hM_neg := hM_neg, hM_pos := d.hM_pos,
      hfin := d.hfin, hmeas := d.hmeas, hunit := d.hunit,
      hA_sq_int := hA_sq_int, hA_sq_ge := hA_sq_ge, hYL := d.hYL,
      h_div3D := d.h_div3D, h_div_x := h_div_x, h_surf_div_ez := d.h_surf_div_ez,
      h_vert_stat := d.h_vert_stat,
      isAdmissibleH01 := isAdmissibleH01, hadm_z := hadm_z,
      h_dirichlet_stab := h_dirichlet_stab }
  have hp0 : 0 < d.p0 := (theorem_4A_dirichlet_pressure_stability dp).2.2.2.2.2.2.1
  exact (theorem_4B_duality_and_hydrophobic_ceilings d).2.2.1.mpr hp0

/-! ### Theorem 4C: Single-Global-Volume-Constraint 3D Stability Ceilings (Eqs. (26)--(27)) -/

/-- Theorem 4C (Single-Global-Volume-Constraint 3D Stability Ceilings, Eqs. (26)--(27),
    `eq:thm4c_pinch`, `eq:thm4c_tilt`):
    Proves `∫_M z < 0` and `0 < ∫_M z²` from `PendantDiv3D` + `V > 0`, constructs the exact
    volume-preserving `H_0^1(M)` test functions `φ_pinch = z (z - c)`, `φ_x = (x - x̄) z`,
    `φ_y = (y - ȳ) z`, proves `|∇_M(z(z-c))|² = (2 z - c)² (1 - ν_z²)` from `surfGradSq`,
    proves both 3D divergence conversions from `PendantDiv3D`, and derives both printed 3D
    stability ceilings Eqs. (26) and (27). -/
theorem theorem_4C_volume_constrained_ceilings (d : VolumeConstrainedPendant) :
    let c := (∫ x, (vZ x) ^ 2 ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let xBar := (∫ x, x 0 * vZ x ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let yBar := (∫ x, x 1 * vZ x ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let invLc2 := d.drho_g / d.γ
    c < 0 ∧
      (∫ x, vZ x * (vZ x - c) ∂d.μM) = 0 ∧
      (∫ x, (x 0 - xBar) * vZ x ∂d.μM) = 0 ∧
      (∫ x, (x 1 - yBar) * vZ x ∂d.μM) = 0 ∧
      (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) -
          invLc2 * (∫ x in d.E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c)) ≤
        ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM ∧
      ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
          (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) +
        2 * invLc2 * (∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|) ≤
        (∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
          (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by
  intro c xBar yBar invLc2
  have : IsFiniteMeasure d.μM := d.hfin
  rcases d.h_bdd with ⟨R, hRE, hRM⟩
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  set R0 := max R 0
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hcont_x0 : Continuous (fun x : Vec3 => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hcont_x1 : Continuous (fun x : Vec3 => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  -- Automatic integrability of polynomial moments on bounded `μM`:
  have hz_int : Integrable vZ d.μM := by
    refine Integrable.mono' (integrable_const R0) hcont_vZ.aestronglyMeasurable ?_
    filter_upwards [hRM] with x hx
    rw [Real.norm_eq_abs]; exact le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
  have hz2_int : Integrable (fun x => (vZ x) ^ 2) d.μM := by
    refine Integrable.mono' (integrable_const (R0 ^ 2)) (hcont_vZ.pow 2).aestronglyMeasurable ?_
    filter_upwards [hRM] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hxz_int : Integrable (fun x => x 0 * vZ x) d.μM := by
    refine Integrable.mono' (integrable_const (R0 ^ 2)) (hcont_x0.mul hcont_vZ).aestronglyMeasurable ?_
    filter_upwards [hRM] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |x 0| ≤ R0 := le_trans (abs_coord_le_norm x 0) (le_trans hx (le_max_left R 0))
    have h2 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
    nlinarith [abs_nonneg (x 0), abs_nonneg (vZ x)]
  have hyz_int : Integrable (fun x => x 1 * vZ x) d.μM := by
    refine Integrable.mono' (integrable_const (R0 ^ 2)) (hcont_x1.mul hcont_vZ).aestronglyMeasurable ?_
    filter_upwards [hRM] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |x 1| ≤ R0 := le_trans (abs_coord_le_norm x 1) (le_trans hx (le_max_left R 0))
    have h2 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
    nlinarith [abs_nonneg (x 1), abs_nonneg (vZ x)]
  -- Derive `0 < ∫_M z²` and `∫_M z < 0` from `PendantDiv3D` + `V > 0` + `hM_neg`:
  have hdepth := pendant_depth_pos d.E d.hE_meas d.hE_neg d.hE_fin d.hV_pos R hRE
  have h_div_z2 := pendant_div_z2_of_div3D d.E d.W d.μM d.νE d.hE_meas d.hE_neg d.hE_fin
    ⟨R, hRE, hRM⟩ d.hmeas d.hunit d.h_div3D
  have hint_nz2 : Integrable (fun x => (-vZ (d.νE x)) * (vZ x) ^ 2) d.μM := by
    have h1 := integrable_vZ_mul_of_bdd d.μM d.νE d.hmeas d.hunit R (R0 ^ 2) hRM
      (fun x => (vZ x) ^ 2) (hcont_vZ.pow 2) fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1' : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
        exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have hfn : (fun x => (-vZ (d.νE x)) * (vZ x) ^ 2) = fun x => -(vZ (d.νE x) * (vZ x) ^ 2) := by
      ext x; ring
    rw [hfn]; exact h1.neg
  have hz2_pos : 0 < ∫ x, (vZ x) ^ 2 ∂d.μM := by
    have hle : (∫ x, (-vZ (d.νE x)) * (vZ x) ^ 2 ∂d.μM) ≤ ∫ x, (vZ x) ^ 2 ∂d.μM := by
      refine integral_mono_ae hint_nz2 hz2_int ?_
      filter_upwards [d.hunit] with x hx
      have h1 : |vZ (d.νE x)| ≤ 1 := by linarith [abs_vZ_le_norm (d.νE x)]
      have h2 : -vZ (d.νE x) ≤ 1 := by linarith [(abs_le.mp h1).1]
      nlinarith [sq_nonneg (vZ x)]
    linarith [hdepth.2]
  have hz_neg : ∫ x, vZ x ∂d.μM < 0 := by
    have hnonpos : ∫ x, vZ x ∂d.μM ≤ 0 := integral_nonpos_of_ae d.hM_neg
    refine lt_of_le_of_ne hnonpos ?_
    intro hzero
    have hneg_zero : ∫ x, (-vZ x) ∂d.μM = 0 := by rw [integral_neg, hzero, neg_zero]
    have hae : (fun x => -vZ x) =ᵐ[d.μM] (fun _ => (0 : ℝ)) := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hz_int.neg).mp hneg_zero
      filter_upwards [d.hM_neg] with x hx
      show (0 : ℝ) ≤ -vZ x; linarith
    have hz2_zero : (∫ x, (vZ x) ^ 2 ∂d.μM) = 0 := by
      have h0 : (fun x => (vZ x) ^ 2) =ᵐ[d.μM] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with x hx
        have hzx : vZ x = 0 := by linarith
        simp [hzx]
      rw [integral_congr_ae h0, integral_zero]
    linarith
  have hz_ne : (∫ x, vZ x ∂d.μM) ≠ 0 := hz_neg.ne
  have hc_neg : c < 0 := div_neg_of_pos_of_neg hz2_pos hz_neg
  -- Mean-zero properties:
  have hmean_pinch : (∫ x, vZ x * (vZ x - c) ∂d.μM) = 0 := by
    have hrew : (fun x => vZ x * (vZ x - c)) = fun x => (vZ x) ^ 2 - c * vZ x := by
      ext x; ring
    rw [hrew, integral_sub hz2_int (hz_int.const_mul c), integral_const_mul]
    simp only [c]
    field_simp [hz_ne]
    ring
  have hmean_x : (∫ x, (x 0 - xBar) * vZ x ∂d.μM) = 0 := by
    have hrew : (fun x => (x 0 - xBar) * vZ x) = fun x => x 0 * vZ x - xBar * vZ x := by
      ext x; ring
    rw [hrew, integral_sub hxz_int (hz_int.const_mul xBar), integral_const_mul]
    simp only [xBar]
    field_simp [hz_ne]
    ring
  have hmean_y : (∫ x, (x 1 - yBar) * vZ x ∂d.μM) = 0 := by
    have hrew : (fun x => (x 1 - yBar) * vZ x) = fun x => x 1 * vZ x - yBar * vZ x := by
      ext x; ring
    rw [hrew, integral_sub hyz_int (hz_int.const_mul yBar), integral_const_mul]
    simp only [yBar]
    field_simp [hz_ne]
    ring
  -- Derive `h_pinch_grad` from `surfGradSq_pinch`:
  have h_pinch_grad : (∫ x, surfGradSq d.νE (fun p => vZ p * (vZ p - c)) x ∂d.μM) =
      ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM := by
    refine integral_congr_ae ?_
    filter_upwards [d.hunit] with x hx
    exact surfGradSq_pinch d.νE c x hx
  -- Derive `h_div_pinch` from `PendantDiv3D` applied to `g(x) = (z(z - c))²`:
  have h_div_pinch : (∫ x, vZ (d.νE x) * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) =
      ∫ x in d.E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c) := by
    let gp : Vec3 → ℝ := fun x => (vZ x * (vZ x - c)) ^ 2
    let dgp : Vec3 → ℝ := fun x => 2 * vZ x * (vZ x - c) * (2 * vZ x - c)
    have hgp_cont : Continuous gp := (hcont_vZ.mul (hcont_vZ.sub continuous_const)).pow 2
    have hdgp_cont : Continuous dgp :=
      ((continuous_const.mul hcont_vZ).mul (hcont_vZ.sub continuous_const)).mul
        ((continuous_const.mul hcont_vZ).sub continuous_const)
    have hintM : Integrable (fun x => vZ (d.νE x) * gp x) d.μM :=
      integrable_vZ_mul_of_bdd d.μM d.νE d.hmeas d.hunit R ((R0 * (R0 + |c|)) ^ 2) hRM gp hgp_cont
        fun x hx => by
          show |(vZ x * (vZ x - c)) ^ 2| ≤ (R0 * (R0 + |c|)) ^ 2
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hz1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
          have hzc : |vZ x - c| ≤ R0 + |c| := le_trans (abs_sub _ _) (by linarith)
          have hprod : |vZ x * (vZ x - c)| ≤ R0 * (R0 + |c|) := by
            rw [abs_mul]; exact mul_le_mul hz1 hzc (abs_nonneg _) hR_nn
          exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
    have hintW : IntegrableOn (fun xy : Vec2 => gp (vec3Pack xy 0)) d.W volume := by
      have h0 : (fun xy : Vec2 => gp (vec3Pack xy 0)) = fun _ => 0 := by
        ext xy; simp [gp, vZ_eq_apply, vec3Pack]
      rw [h0]; exact integrableOn_zero
    have hintE : IntegrableOn dgp d.E volume :=
      integrableOn_of_continuous_bdd d.E d.hE_meas d.hE_fin dgp hdgp_cont
        (2 * R0 * (R0 + |c|) * (2 * R0 + |c|)) fun x hx => by
          rw [Real.norm_eq_abs]
          have hz1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans (hRE x hx) (le_max_left R 0))
          have hzc : |vZ x - c| ≤ R0 + |c| := le_trans (abs_sub _ _) (by linarith)
          have h2zc : |2 * vZ x - c| ≤ 2 * R0 + |c| := by
            have := abs_sub (2 * vZ x) c
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
            linarith
          show |2 * vZ x * (vZ x - c) * (2 * vZ x - c)| ≤ 2 * R0 * (R0 + |c|) * (2 * R0 + |c|)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h12 : 2 * |vZ x| * |vZ x - c| ≤ 2 * R0 * (R0 + |c|) :=
            mul_le_mul (by linarith) hzc (abs_nonneg _) (by positivity)
          exact mul_le_mul h12 h2zc (abs_nonneg _) (by positivity)
    have hderiv : ∀ x : Vec3, HasDerivAt
        (fun z => gp (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dgp x) (vZ x) := by
      intro x
      have hfun : (fun z => gp (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) =
          fun z => (z * (z - c)) ^ 2 := by
        ext z; simp [gp, vZ_eq_apply, vec3Pack]
      rw [hfun]
      have h1 : HasDerivAt (fun z : ℝ => z * (z - c)) (2 * vZ x - c) (vZ x) := by
        have h := (hasDerivAt_id (vZ x)).mul ((hasDerivAt_id (vZ x)).sub_const c)
        have hfun1 : (fun z : ℝ => z * (z - c)) = (id * fun z : ℝ => id z - c) := rfl
        rw [hfun1]
        convert h using 1
        simp only [id_eq]; ring
      have h2 := h1.pow 2
      convert h2 using 1
      simp only [dgp]; ring
    have hdiv := d.h_div3D gp dgp hderiv hintM hintW hintE
    have hW0 : (∫ xy in d.W, gp (vec3Pack xy 0)) = 0 := by
      have h0 : (fun xy : Vec2 => gp (vec3Pack xy 0)) = fun _ => 0 := by
        ext xy; simp [gp, vZ_eq_apply, vec3Pack]
      rw [h0, integral_zero]
    rw [hW0, add_zero] at hdiv
    exact hdiv
  -- Derive `h_div_tilt` from `PendantDiv3D` applied to `g(x) = ((x_0 - x̄)² + (x_1 - ȳ)²) z²`:
  have h_div_tilt :
      (∫ x, vZ (d.νE x) * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
        (∫ x, vZ (d.νE x) * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM) =
      -2 * ∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x| := by
    let gt : Vec3 → ℝ := fun x => ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * (vZ x) ^ 2
    let dgt : Vec3 → ℝ := fun x => 2 * ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * vZ x
    have hcont_r2 : Continuous (fun x : Vec3 => (x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) :=
      ((hcont_x0.sub continuous_const).pow 2).add ((hcont_x1.sub continuous_const).pow 2)
    have hr2_bdd : ∀ x : Vec3, ‖x‖ ≤ R →
        (x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2 ≤ (R0 + |xBar|) ^ 2 + (R0 + |yBar|) ^ 2 := by
      intro x hx
      have h0 : |x 0 - xBar| ≤ R0 + |xBar| :=
        le_trans (abs_sub _ _) (by linarith [abs_coord_le_norm x 0, le_max_left R 0])
      have h1 : |x 1 - yBar| ≤ R0 + |yBar| :=
        le_trans (abs_sub _ _) (by linarith [abs_coord_le_norm x 1, le_max_left R 0])
      have h0sq : (x 0 - xBar) ^ 2 ≤ (R0 + |xBar|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq : (x 1 - yBar) ^ 2 ≤ (R0 + |yBar|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    set B_r2 := (R0 + |xBar|) ^ 2 + (R0 + |yBar|) ^ 2
    have hBr2_nn : 0 ≤ B_r2 := by positivity
    have hintMx : Integrable (fun x => vZ (d.νE x) * ((x 0 - xBar) * vZ x) ^ 2) d.μM :=
      integrable_vZ_mul_of_bdd d.μM d.νE d.hmeas d.hunit R (((R0 + |xBar|) * R0) ^ 2) hRM
        (fun x => ((x 0 - xBar) * vZ x) ^ 2) (((hcont_x0.sub continuous_const).mul hcont_vZ).pow 2)
        fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h0 : |x 0 - xBar| ≤ R0 + |xBar| :=
            le_trans (abs_sub _ _) (by linarith [abs_coord_le_norm x 0, le_max_left R 0])
          have hz1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
          have hprod : |(x 0 - xBar) * vZ x| ≤ (R0 + |xBar|) * R0 := by
            rw [abs_mul]; exact mul_le_mul h0 hz1 (abs_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
    have hintMy : Integrable (fun x => vZ (d.νE x) * ((x 1 - yBar) * vZ x) ^ 2) d.μM :=
      integrable_vZ_mul_of_bdd d.μM d.νE d.hmeas d.hunit R (((R0 + |yBar|) * R0) ^ 2) hRM
        (fun x => ((x 1 - yBar) * vZ x) ^ 2) (((hcont_x1.sub continuous_const).mul hcont_vZ).pow 2)
        fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |x 1 - yBar| ≤ R0 + |yBar| :=
            le_trans (abs_sub _ _) (by linarith [abs_coord_le_norm x 1, le_max_left R 0])
          have hz1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
          have hprod : |(x 1 - yBar) * vZ x| ≤ (R0 + |yBar|) * R0 := by
            rw [abs_mul]; exact mul_le_mul h1 hz1 (abs_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
    have hintM : Integrable (fun x => vZ (d.νE x) * gt x) d.μM := by
      have hfn : (fun x => vZ (d.νE x) * gt x) =
          fun x => vZ (d.νE x) * ((x 0 - xBar) * vZ x) ^ 2 +
            vZ (d.νE x) * ((x 1 - yBar) * vZ x) ^ 2 := by ext x; simp only [gt]; ring
      rw [hfn]; exact hintMx.add hintMy
    have hintW : IntegrableOn (fun xy : Vec2 => gt (vec3Pack xy 0)) d.W volume := by
      have h0 : (fun xy : Vec2 => gt (vec3Pack xy 0)) = fun _ => 0 := by
        ext xy; simp [gt, vZ_eq_apply, vec3Pack]
      rw [h0]; exact integrableOn_zero
    have hintE : IntegrableOn dgt d.E volume :=
      integrableOn_of_continuous_bdd d.E d.hE_meas d.hE_fin dgt
        ((continuous_const.mul hcont_r2).mul hcont_vZ) (2 * B_r2 * R0) fun x hx => by
          rw [Real.norm_eq_abs]
          have hr := hr2_bdd x (hRE x hx)
          have hr_nn : 0 ≤ (x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2 := by positivity
          have hz1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans (hRE x hx) (le_max_left R 0))
          show |2 * ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * vZ x| ≤ 2 * B_r2 * R0
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr_nn]
          exact mul_le_mul (by linarith) hz1 (abs_nonneg _) (by positivity)
    have hderiv : ∀ x : Vec3, HasDerivAt
        (fun z => gt (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dgt x) (vZ x) := by
      intro x
      have hfun : (fun z => gt (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) =
          fun z => ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * z ^ 2 := by
        ext z; simp [gt, vZ_eq_apply, vec3Pack]
      rw [hfun]
      have h := (hasDerivAt_pow 2 (vZ x)).const_mul ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2)
      convert h using 1
      simp only [dgt]; ring
    have hdiv := d.h_div3D gt dgt hderiv hintM hintW hintE
    have hW0 : (∫ xy in d.W, gt (vec3Pack xy 0)) = 0 := by
      have h0 : (fun xy : Vec2 => gt (vec3Pack xy 0)) = fun _ => 0 := by
        ext xy; simp [gt, vZ_eq_apply, vec3Pack]
      rw [h0, integral_zero]
    rw [hW0, add_zero] at hdiv
    have hlhs : (∫ x, vZ (d.νE x) * gt x ∂d.μM) =
        (∫ x, vZ (d.νE x) * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
          (∫ x, vZ (d.νE x) * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM) := by
      have hfn : (fun x => vZ (d.νE x) * gt x) =
          fun x => vZ (d.νE x) * ((x 0 - xBar) * vZ x) ^ 2 +
            vZ (d.νE x) * ((x 1 - yBar) * vZ x) ^ 2 := by ext x; simp only [gt]; ring
      rw [hfn, integral_add hintMx hintMy]
    have hrhs : (∫ x in d.E, dgt x) =
        -2 * ∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x| := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun d.hE_meas fun x hx => ?_
      have hneg : vZ x < 0 := d.hE_neg hx
      simp only [dgt, abs_of_neg hneg]; ring
    linarith
  -- Apply volume-constrained stability to `φ_pinch`, `φ_x`, `φ_y`:
  have hstab_pinch := d.h_stab (fun p => vZ p * (vZ p - c)) (d.hadm_pinch c) hmean_pinch
  have hstab_x := d.h_stab (fun p => (p 0 - xBar) * vZ p) (d.hadm_x xBar) hmean_x
  have hstab_y := d.h_stab (fun p => (p 1 - yBar) * vZ p) (d.hadm_y yBar) hmean_y
  rw [h_pinch_grad, h_div_pinch] at hstab_pinch
  set volP := ∫ x in d.E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c)
  set volT := ∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|
  have hpinch : (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) - invLc2 * volP ≤
      ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM := by
    have hdiv := div_nonneg hstab_pinch (le_of_lt d.hγ)
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    have hsimp : (d.γ * ((∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM) -
          ∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) + d.drho_g * volP) / d.γ =
        (∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM) -
          (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) + invLc2 * volP := by
      simp only [invLc2]
      field_simp [hγne]
    linarith
  have htilt : ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
          (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) +
        2 * invLc2 * volT ≤
        (∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
          (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by
    have hsum : 0 ≤ d.γ * (((∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM))) +
        d.drho_g * (-2 * volT) := by
      have hadd := add_nonneg hstab_x hstab_y
      have hdiv_g := congrArg (d.drho_g * ·) h_div_tilt
      linarith
    have hdiv := div_nonneg hsum (le_of_lt d.hγ)
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    have hsimp : (d.γ * (((∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM))) +
        d.drho_g * (-2 * volT)) / d.γ =
        ((∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) -
          2 * invLc2 * volT := by
      simp only [invLc2]
      field_simp [hγne]
      ring
    linarith
  exact ⟨hc_neg, hmean_pinch, hmean_x, hmean_y, hpinch, htilt⟩

end CapillaryWetting.Pendant

end
