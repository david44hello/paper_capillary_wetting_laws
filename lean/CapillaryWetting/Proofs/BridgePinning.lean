-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import CapillaryWetting.Proofs.PendantDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Bridge

open MeasureTheory CapillaryWetting.Sessile CapillaryWetting.Pendant

/-! ## Theorem 5A: Gravity-Included 3D Capillary-Bridge Pull-Off Virial -/

/-- **Derived 3D Bridge Weight Split (`F_top - F_bot = Δρ g |E|`):** proved from `BridgeDiv3DVert`
    on hydrostatic pressure `p(x) = p_0 - Δρ g z`, Young--Laplace `γ H_M = p`, and surface
    divergence of `e_z`. -/
theorem bridge_weight_split (b : CapillaryBridge) :
    bridgeFTop b - bridgeFBot b = b.drho_g * (volume b.E).toReal := by
  have : IsFiniteMeasure b.μM := b.hfin
  rcases b.h_bdd with ⟨R, _, hRM⟩
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hintM : Integrable (fun x => vZ (b.νE x) * (b.p0 - b.drho_g * vZ x)) b.μM :=
    integrable_vZ_mul_of_bdd b.μM b.νE b.hmeas b.hunit R (|b.p0| + |b.drho_g| * max R 0) hRM
      (fun x => b.p0 - b.drho_g * vZ x) (continuous_const.sub (continuous_const.mul hcont_vZ))
      fun x hx => by
        rw [Real.norm_eq_abs]
        have h1 : |vZ x| ≤ R := le_trans (abs_vZ_le_norm x) hx
        calc |b.p0 - b.drho_g * vZ x|
            ≤ |b.p0| + |b.drho_g * vZ x| := abs_sub _ _
          _ = |b.p0| + |b.drho_g| * |vZ x| := by rw [abs_mul]
          _ ≤ |b.p0| + |b.drho_g| * max R 0 := by gcongr; exact le_trans h1 (le_max_left R 0)
  have hintWH : IntegrableOn (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy b.H)) b.WH volume := by
    have hconst : (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy b.H)) =
        fun _ => b.p0 - b.drho_g * b.H := by ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst]; exact integrableOn_const b.hWH_fin
  have hintW0 : IntegrableOn (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy 0)) b.W0 volume := by
    have hconst : (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy 0)) = fun _ => b.p0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst]; exact integrableOn_const b.hW0_fin
  have hderiv : ∀ x : Vec3, HasDerivAt
      (fun z => b.p0 - b.drho_g * vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (-b.drho_g) (vZ x) := by
    intro x
    have hfun : (fun z => b.p0 - b.drho_g * vZ (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) =
        fun z => b.p0 - b.drho_g * z := by ext z; simp [vZ_eq_apply, vec3Pack]
    rw [hfun]
    have h1 := (hasDerivAt_const (vZ x) b.p0).sub ((hasDerivAt_id (vZ x)).const_mul b.drho_g)
    convert h1 using 1
    · ext z; rfl
    · ring
  have hdiv := b.h_div3D_vert (fun x => b.p0 - b.drho_g * vZ x) (fun _ => -b.drho_g)
    hderiv hintM hintWH hintW0 (integrableOn_const b.hE_fin)
  have hM_eval : (∫ x, vZ (b.νE x) * (b.p0 - b.drho_g * vZ x) ∂b.μM) = b.γ * (b.S0 - b.SH) := by
    have hcongr : (∫ x, vZ (b.νE x) * (b.p0 - b.drho_g * vZ x) ∂b.μM) =
        ∫ x, b.γ * (b.H_M x * vZ (b.νE x)) ∂b.μM := by
      refine integral_congr_ae ?_
      filter_upwards [b.hYL] with x hx
      rw [← hx]; ring
    rw [hcongr, integral_const_mul, b.h_surf_div_ez]
  have hWH_eval : (∫ xy in b.WH, (b.p0 - b.drho_g * vZ (vec3Pack xy b.H))) =
      (b.p0 - b.drho_g * b.H) * (volume b.WH).toReal := by
    have hconst : (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy b.H)) =
        fun _ => b.p0 - b.drho_g * b.H := by ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hW0_eval : (∫ xy in b.W0, (b.p0 - b.drho_g * vZ (vec3Pack xy 0))) =
      b.p0 * (volume b.W0).toReal := by
    have hconst : (fun xy : Vec2 => b.p0 - b.drho_g * vZ (vec3Pack xy 0)) = fun _ => b.p0 := by
      ext xy; simp [vZ_eq_apply, vec3Pack]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hE_eval : (∫ _ in b.E, (-b.drho_g)) = -(b.drho_g * (volume b.E).toReal) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  rw [hM_eval, hWH_eval, hW0_eval, hE_eval] at hdiv
  unfold bridgeFTop bridgeFBot
  linarith

/-- **Derived 3D Vertical Bridge Virial (`H F_top = γ I_⊥ + 2 Δρ g ∫_E z - p_0 |E|`):**
    proved from `BridgeDiv3DVert` on `g(x) = z (p_0 - Δρ g z)`, Young--Laplace, and
    surface divergence of `(0, 0, z)`. -/
theorem bridge_vertical_virial (b : CapillaryBridge) :
    b.H * bridgeFTop b =
      b.γ * normalPerpSqIntegral b.μM b.νE + 2 * (b.drho_g * ∫ x in b.E, vZ x) -
        b.p0 * (volume b.E).toReal := by
  have : IsFiniteMeasure b.μM := b.hfin
  rcases b.h_bdd with ⟨R, hRE, hRM⟩
  set R0 := max R 0
  have hR0_nn : 0 ≤ R0 := le_max_right R 0
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  let gz : Vec3 → ℝ := fun x => vZ x * (b.p0 - b.drho_g * vZ x)
  let dgz : Vec3 → ℝ := fun x => b.p0 - 2 * b.drho_g * vZ x
  have hintM : Integrable (fun x => vZ (b.νE x) * gz x) b.μM :=
    integrable_vZ_mul_of_bdd b.μM b.νE b.hmeas b.hunit R (R0 * (|b.p0| + |b.drho_g| * R0)) hRM
      gz (hcont_vZ.mul (continuous_const.sub (continuous_const.mul hcont_vZ))) fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans hx (le_max_left R 0))
        have h2 : |b.p0 - b.drho_g * vZ x| ≤ |b.p0| + |b.drho_g| * R0 := by
          calc |b.p0 - b.drho_g * vZ x|
              ≤ |b.p0| + |b.drho_g * vZ x| := abs_sub _ _
            _ = |b.p0| + |b.drho_g| * |vZ x| := by rw [abs_mul]
            _ ≤ |b.p0| + |b.drho_g| * R0 := by gcongr
        exact mul_le_mul h1 h2 (abs_nonneg _) hR0_nn
  have hintWH : IntegrableOn (fun xy : Vec2 => gz (vec3Pack xy b.H)) b.WH volume := by
    have hconst : (fun xy : Vec2 => gz (vec3Pack xy b.H)) =
        fun _ => b.H * (b.p0 - b.drho_g * b.H) := by ext xy; simp [gz, vZ_eq_apply, vec3Pack]
    rw [hconst]; exact integrableOn_const b.hWH_fin
  have hintW0 : IntegrableOn (fun xy : Vec2 => gz (vec3Pack xy 0)) b.W0 volume := by
    have h0 : (fun xy : Vec2 => gz (vec3Pack xy 0)) = fun _ => 0 := by
      ext xy; simp [gz, vZ_eq_apply, vec3Pack]
    rw [h0]; exact integrableOn_zero
  have hintE : IntegrableOn dgz b.E volume :=
    integrableOn_of_continuous_bdd b.E b.hE_meas b.hE_fin dgz
      (continuous_const.sub (continuous_const.mul hcont_vZ)) (|b.p0| + 2 * |b.drho_g| * R0)
      fun x hx => by
        rw [Real.norm_eq_abs]
        have h1 : |vZ x| ≤ R0 := le_trans (abs_vZ_le_norm x) (le_trans (hRE x hx) (le_max_left R 0))
        calc |b.p0 - 2 * b.drho_g * vZ x|
            ≤ |b.p0| + |2 * b.drho_g * vZ x| := abs_sub _ _
          _ = |b.p0| + 2 * |b.drho_g| * |vZ x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ |b.p0| + 2 * |b.drho_g| * R0 := by gcongr
  have hderiv : ∀ x : Vec3, HasDerivAt
      (fun z => gz (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dgz x) (vZ x) := by
    intro x
    have hfun : (fun z => gz (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) =
        fun z => z * (b.p0 - b.drho_g * z) := by ext z; simp [gz, vZ_eq_apply, vec3Pack]
    rw [hfun]
    have hlin : HasDerivAt (fun z : ℝ => b.p0 - b.drho_g * z) (-b.drho_g) (vZ x) := by
      have h1 := (hasDerivAt_const (vZ x) b.p0).sub ((hasDerivAt_id (vZ x)).const_mul b.drho_g)
      convert h1 using 1
      · ext z; rfl
      · ring
    have hprod := (hasDerivAt_id (vZ x)).mul hlin
    convert hprod using 1
    · ext z; rfl
    · simp only [dgz, id_eq]; ring
  have hdiv := b.h_div3D_vert gz dgz hderiv hintM hintWH hintW0 hintE
  have hM_eval : (∫ x, vZ (b.νE x) * gz x ∂b.μM) =
      b.γ * (normalPerpSqIntegral b.μM b.νE - b.H * b.SH) := by
    have hcongr : (∫ x, vZ (b.νE x) * gz x ∂b.μM) =
        ∫ x, b.γ * (b.H_M x * vZ x * vZ (b.νE x)) ∂b.μM := by
      refine integral_congr_ae ?_
      filter_upwards [b.hYL] with x hx
      simp only [gz]; rw [← hx]; ring
    rw [hcongr, integral_const_mul]
    linear_combination -b.γ * b.h_surf_div_zez
  have hWH_eval : (∫ xy in b.WH, gz (vec3Pack xy b.H)) =
      b.H * (b.p0 - b.drho_g * b.H) * (volume b.WH).toReal := by
    have hconst : (fun xy : Vec2 => gz (vec3Pack xy b.H)) =
        fun _ => b.H * (b.p0 - b.drho_g * b.H) := by ext xy; simp [gz, vZ_eq_apply, vec3Pack]
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hW0_eval : (∫ xy in b.W0, gz (vec3Pack xy 0)) = 0 := by
    have h0 : (fun xy : Vec2 => gz (vec3Pack xy 0)) = fun _ => 0 := by
      ext xy; simp [gz, vZ_eq_apply, vec3Pack]
    rw [h0, integral_zero]
  have hint_vZ_E : IntegrableOn vZ b.E volume :=
    integrableOn_of_continuous_bdd b.E b.hE_meas b.hE_fin vZ hcont_vZ R0 fun x hx => by
      rw [Real.norm_eq_abs]; exact le_trans (abs_vZ_le_norm x) (le_trans (hRE x hx) (le_max_left R 0))
  have hE_eval : (∫ x in b.E, dgz x) = b.p0 * (volume b.E).toReal - 2 * (b.drho_g * ∫ x in b.E, vZ x) := by
    have hfn : dgz = fun x => b.p0 - (2 * b.drho_g) * vZ x := by ext x; simp only [dgz]
    rw [hfn, integral_sub (integrableOn_const b.hE_fin) (hint_vZ_E.const_mul (2 * b.drho_g)),
      setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul]
    ring
  rw [hM_eval, hWH_eval, hW0_eval, hE_eval] at hdiv
  unfold bridgeFTop
  linarith

/-- **Derived 3D Horizontal Bridge Virial (`2 p_0 |E| - 2 Δρ g ∫_E z = γ (|M| + I_z) - 2 (B_0 + B_H)`):**
    proved from `h_div3D_horiz`, Young--Laplace, and surface divergence of `x_⊥`. -/
theorem bridge_horizontal_virial (b : CapillaryBridge) :
    2 * b.p0 * (volume b.E).toReal - 2 * (b.drho_g * ∫ x in b.E, vZ x) =
      b.γ * (surfaceArea b.μM + normalZSqIntegral b.μM b.νE) - 2 * (b.B0 + b.BH) := by
  rcases b.h_bdd with ⟨R, hRE, _⟩
  set R0 := max R 0
  have hcont_vZ : Continuous vZ := continuous_id.inner continuous_const
  have hint_vZ_E : IntegrableOn vZ b.E volume :=
    integrableOn_of_continuous_bdd b.E b.hE_meas b.hE_fin vZ hcont_vZ R0 fun x hx => by
      rw [Real.norm_eq_abs]; exact le_trans (abs_vZ_le_norm x) (le_trans (hRE x hx) (le_max_left R 0))
  have hE_eval : (∫ x in b.E, 2 * (b.p0 - b.drho_g * vZ x)) =
      2 * b.p0 * (volume b.E).toReal - 2 * (b.drho_g * ∫ x in b.E, vZ x) := by
    have hfn : (fun x => 2 * (b.p0 - b.drho_g * vZ x)) = fun x => (2 * b.p0) - (2 * b.drho_g) * vZ x := by
      ext x; ring
    rw [hfn, integral_sub (integrableOn_const b.hE_fin) (hint_vZ_E.const_mul (2 * b.drho_g)),
      setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul]
    ring
  have hM_eval : (∫ x, (b.p0 - b.drho_g * vZ x) * (x 0 * (b.νE x 0) + x 1 * (b.νE x 1)) ∂b.μM) =
      b.γ * (surfaceArea b.μM + normalZSqIntegral b.μM b.νE) - 2 * (b.B0 + b.BH) := by
    have hcongr : (∫ x, (b.p0 - b.drho_g * vZ x) * (x 0 * (b.νE x 0) + x 1 * (b.νE x 1)) ∂b.μM) =
        ∫ x, b.γ * (b.H_M x * (x 0 * (b.νE x 0) + x 1 * (b.νE x 1))) ∂b.μM := by
      refine integral_congr_ae ?_
      filter_upwards [b.hYL] with x hx
      rw [← hx]; ring
    rw [hcongr, integral_const_mul]
    have hγne : b.γ ≠ 0 := b.hγ.ne'
    have hmul := congrArg (b.γ * ·) b.h_surf_div_xperp
    have hsimp : b.γ * (2 / b.γ * (b.B0 + b.BH)) = 2 * (b.B0 + b.BH) := by field_simp [hγne]
    linarith
  linarith [b.h_div3D_horiz]

/-- **Theorem 5A (Gravity-Included 3D Capillary-Bridge Pull-Off Identity, Eq. (28), `eq:thm5a`).**
    Deriving weight split, vertical virial, and horizontal virial directly from 3D/surface
    divergence theorems and eliminating `p_0 |E|` yields:
    1. `F_top - F_bot = Δρ g |E|`,
    2. `H F_top = B_0 + B_H + (γ/2) ∫_M (1 - 3 ν_z²) dμ_M + Δρ g |E| z̄`, and
    3. `H F̄ = B_0 + B_H + (γ/2) ∫_M (1 - 3 ν_z²) dμ_M + Δρ g |E| (z̄ - H/2)`. -/
theorem theorem_5A_bridge_pull_off_virial (b : CapillaryBridge) :
    let V := (volume b.E).toReal
    let zBar := bridgeZBar b
    let F_top := bridgeFTop b
    let F_bot := bridgeFBot b
    F_top - F_bot = b.drho_g * V ∧
    b.H * F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * V * zBar ∧
    b.H * ((F_top + F_bot) / 2) =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * V * (zBar - b.H / 2) := by
  intro V zBar F_top F_bot
  have : IsFiniteMeasure b.μM := b.hfin
  have hbal := bridge_weight_split b
  have hvert := bridge_vertical_virial b
  have hhoriz := bridge_horizontal_virial b
  have hVz : V * zBar = ∫ x in b.E, vZ x := by
    simp only [zBar, bridgeZBar]; exact mul_div_cancel₀ _ b.hV_pos.ne'
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral b.μM b.νE b.hmeas b.hunit
  have hint_z2 : Integrable (fun x => (vZ (b.νE x)) ^ 2) b.μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (b.hmeas.pow 2) ?_
    filter_upwards [b.hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_13 : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) =
      surfaceArea b.μM - 3 * normalZSqIntegral b.μM b.νE := by
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_z2.const_mul 3), integral_const_mul]
    rfl
  have htop : b.H * F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * V * zBar := by
    rw [hint_13]
    have h1 : normalPerpSqIntegral b.μM b.νE = surfaceArea b.μM - normalZSqIntegral b.μM b.νE := by
      linarith
    rw [h1] at hvert
    have hgrav : b.drho_g * V * zBar = b.drho_g * ∫ x in b.E, vZ x := by
      rw [mul_assoc, hVz]
    linarith
  refine ⟨hbal, htop, ?_⟩
  have hHbal := congrArg (b.H * ·) hbal
  linarith

/-- **Theorem 5A (Homogeneous Free-Contact-Line Plate Boundary Sum from 2D Divergence):**
    When `θ_0, θ_H` are constant and the 2D divergence theorem on `W_0, W_H` gives
    `∫_{Γ_i} ⟨x, n_{W_i}⟩ dμ_{Γ_i} = 2 |W_i|`, then
    `B_0 + B_H = γ (cos θ_0 |W_0| + cos θ_H |W_H|)` identically. -/
theorem theorem_5A_homogeneous_boundary_sum
    {γ θ0 θH : ℝ} {W0 WH : Set Vec2} {μ0 μH : Measure Vec2}
    (n0 nH : Vec2 → Vec2)
    (hdiv0 : ∫ x, inner ℝ x (n0 x) ∂μ0 = 2 * (volume W0).toReal)
    (hdivH : ∫ x, inner ℝ x (nH x) ∂μH = 2 * (volume WH).toReal) :
    (γ / 2) * (∫ x, Real.cos θ0 * inner ℝ x (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, Real.cos θH * inner ℝ x (nH x) ∂μH) =
    γ * (Real.cos θ0 * (volume W0).toReal + Real.cos θH * (volume WH).toReal) := by
  rw [integral_const_mul, integral_const_mul, hdiv0, hdivH]
  ring

/-- **Theorem 5A (Horizontal Origin-Shift Invariance of `B_0 + B_H`).**
    Under `x_⊥ ↦ x_⊥ + c`, `B_0 + B_H` shifts by `(γ/2) ⟨c, F_horiz_0 + F_horiz_H⟩`,
    which vanishes identically under zero-lateral-gravity horizontal force balance. -/
theorem theorem_5A_origin_shift_invariance
    {γ : ℝ} {μ0 μH : Measure Vec2} [IsFiniteMeasure μ0] [IsFiniteMeasure μH]
    (cosθ0 cosθH : Vec2 → ℝ) (n0 nH : Vec2 → Vec2) (c : Vec2)
    (hint0 : Integrable (fun x => cosθ0 x * inner ℝ x (n0 x)) μ0)
    (hintH : Integrable (fun x => cosθH x * inner ℝ x (nH x)) μH)
    (hvec0 : Integrable (fun x => cosθ0 x • n0 x) μ0)
    (hvecH : Integrable (fun x => cosθH x • nH x) μH)
    (hhoriz_bal : (∫ x, cosθ0 x • n0 x ∂μ0) + (∫ x, cosθH x • nH x ∂μH) = 0) :
    (γ / 2) * (∫ x, cosθ0 x * inner ℝ (x + c) (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, cosθH x * inner ℝ (x + c) (nH x) ∂μH) =
    (γ / 2) * (∫ x, cosθ0 x * inner ℝ x (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, cosθH x * inner ℝ x (nH x) ∂μH) := by
  have hinner0 : (fun x => cosθ0 x * inner ℝ (x + c) (n0 x)) =
      fun x => cosθ0 x * inner ℝ x (n0 x) + inner ℝ c (cosθ0 x • n0 x) := by
    ext x
    rw [inner_add_left, inner_smul_right]
    ring
  have hinnerH : (fun x => cosθH x * inner ℝ (x + c) (nH x)) =
      fun x => cosθH x * inner ℝ x (nH x) + inner ℝ c (cosθH x • nH x) := by
    ext x
    rw [inner_add_left, inner_smul_right]
    ring
  have hc0 : Integrable (fun x => inner ℝ c (cosθ0 x • n0 x)) μ0 :=
    (innerSL ℝ c).integrable_comp hvec0
  have hcH : Integrable (fun x => inner ℝ c (cosθH x • nH x)) μH :=
    (innerSL ℝ c).integrable_comp hvecH
  rw [hinner0, hinnerH, integral_add hint0 hc0, integral_add hintH hcH]
  have hpull0 : (∫ x, inner ℝ c (cosθ0 x • n0 x) ∂μ0) =
      inner ℝ c (∫ x, cosθ0 x • n0 x ∂μ0) :=
    (innerSL ℝ c).integral_comp_comm hvec0
  have hpullH : (∫ x, inner ℝ c (cosθH x • nH x) ∂μH) =
      inner ℝ c (∫ x, cosθH x • nH x ∂μH) :=
    (innerSL ℝ c).integral_comp_comm hvecH
  have hsum : (∫ x, inner ℝ c (cosθ0 x • n0 x) ∂μ0) + (∫ x, inner ℝ c (cosθH x • nH x) ∂μH) = 0 := by
    rw [hpull0, hpullH, ← inner_add_right, hhoriz_bal, inner_zero_right]
  have hmul := congrArg ((γ / 2) * ·) hsum
  linarith

/-- **Theorem 5A (Sufficient Hydrophobic Repulsion and Hydrophilic Attraction Conditions at `g = 0`).**
    On homogeneous plates with free contact lines (`B_0 + B_H = γ (cos θ_0 A_0 + cos θ_H A_H)`)
    at zero gravity (`drho_g = 0`, so `F_pull = F_top = F_bot`):
    1. If `θ_0, θ_H ∈ [π/2, π)` and `|M| < 2 (|cos θ_0| A_0 + |cos θ_H| A_H)`, then `F_pull < 0`.
    2. If `θ_0, θ_H ∈ (0, π/2]` and `|ν_z| ≤ 1/√3` a.e. on `M`, then
       `F_pull ≥ (γ / H) (cos θ_0 A_0 + cos θ_H A_H) ≥ 0`, strictly attractive whenever
       `cos θ_0 A_0 + cos θ_H A_H > 0`.
    3. On a circular cylinder (`θ_0 = θ_H = π/2`, `ν_z = 0`, `|M| = 2 π R H`), `F_pull = π R γ`. -/
theorem theorem_5A_homogeneous_repulsion_and_attraction (b : CapillaryBridge)
    (θ0 θH A0 AH : ℝ) (hA0 : 0 ≤ A0) (hAH : 0 ≤ AH)
    (hg0 : b.drho_g = 0)
    (hB : b.B0 + b.BH = b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH)) :
    (Real.pi / 2 ≤ θ0 → θ0 < Real.pi → Real.pi / 2 ≤ θH → θH < Real.pi →
      surfaceArea b.μM < 2 * (|Real.cos θ0| * A0 + |Real.cos θH| * AH) →
      bridgeFTop b < 0) ∧
    (0 < θ0 → θ0 ≤ Real.pi / 2 → 0 < θH → θH ≤ Real.pi / 2 →
      (∀ᵐ x ∂b.μM, |vZ (b.νE x)| ≤ 1 / Real.sqrt 3) →
      (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ bridgeFTop b ∧
      0 ≤ (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ∧
      (0 < Real.cos θ0 * A0 + Real.cos θH * AH → 0 < bridgeFTop b)) ∧
    (∀ R : ℝ, θ0 = Real.pi / 2 → θH = Real.pi / 2 →
      (∀ᵐ x ∂b.μM, vZ (b.νE x) = 0) →
      surfaceArea b.μM = 2 * Real.pi * R * b.H →
      bridgeFTop b = Real.pi * R * b.γ) := by
  have : IsFiniteMeasure b.μM := b.hfin
  have hvir := (theorem_5A_bridge_pull_off_virial b).2.1
  rw [hg0, hB] at hvir
  simp only [zero_mul, add_zero] at hvir
  have hint_z2 : Integrable (fun x => (vZ (b.νE x)) ^ 2) b.μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (b.hmeas.pow 2) ?_
    filter_upwards [b.hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_13 : Integrable (fun x => 1 - 3 * (vZ (b.νE x)) ^ 2) b.μM :=
    (integrable_const (1 : ℝ)).sub (hint_z2.const_mul 3)
  refine ⟨?_, ?_, ?_⟩
  · intro hθ0_lo hθ0_hi hθH_lo hθH_hi hM_lt
    have hc0 : Real.cos θ0 ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ0_lo (by linarith)
    have hcH : Real.cos θH ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθH_lo (by linarith)
    have habs0 : |Real.cos θ0| = -Real.cos θ0 := abs_of_nonpos hc0
    have habsH : |Real.cos θH| = -Real.cos θH := abs_of_nonpos hcH
    have hint_le : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) ≤ surfaceArea b.μM := by
      refine integral_mono_ae hint_13 (integrable_const (1 : ℝ)) ?_
      filter_upwards with x
      nlinarith [sq_nonneg (vZ (b.νE x))]
    have hHF_lt : b.H * bridgeFTop b < 0 := by
      have h1 : (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) ≤ (b.γ / 2) * surfaceArea b.μM :=
        mul_le_mul_of_nonneg_left hint_le (by linarith [b.hγ])
      have h2 : (b.γ / 2) * surfaceArea b.μM < b.γ * (|Real.cos θ0| * A0 + |Real.cos θH| * AH) := by
        nlinarith [b.hγ]
      rw [habs0, habsH] at h2
      linarith
    exact (mul_neg_iff.mp hHF_lt).resolve_right (fun h => by linarith [b.hH, h.1]) |>.2
  · intro hθ0_lo hθ0_hi hθH_lo hθH_hi hν_le
    have hc0 : 0 ≤ Real.cos θ0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ0_hi⟩
    have hcH : 0 ≤ Real.cos θH := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθH_hi⟩
    have hint_nonneg : 0 ≤ ∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hν_le] with x hx
      have hsq : (vZ (b.νE x)) ^ 2 ≤ 1 / 3 := by
        have h1 : |vZ (b.νE x)| ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
        exact h1
      show 0 ≤ 1 - 3 * (vZ (b.νE x)) ^ 2
      linarith
    have hHF_ge : b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ b.H * bridgeFTop b := by
      nlinarith [b.hγ]
    have hF_ge : (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ bridgeFTop b := by
      have hdiv := div_le_div_of_nonneg_right hHF_ge (le_of_lt b.hH)
      have h1 : b.H * bridgeFTop b / b.H = bridgeFTop b :=
        mul_div_cancel_left₀ (bridgeFTop b) (ne_of_gt b.hH)
      have h2 : b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH) / b.H =
          b.γ / b.H * (Real.cos θ0 * A0 + Real.cos θH * AH) := by ring
      linarith
    refine ⟨hF_ge, ?_, ?_⟩
    · have : 0 ≤ Real.cos θ0 * A0 + Real.cos θH * AH := by positivity
      exact mul_nonneg (div_nonneg (le_of_lt b.hγ) (le_of_lt b.hH)) this
    · intro hpos
      have hlb_pos : 0 < (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) :=
        mul_pos (div_pos b.hγ b.hH) hpos
      linarith
  · intro R h0 hH hν0 hM
    rw [h0, hH, Real.cos_pi_div_two] at hvir
    have hint_eq : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) = surfaceArea b.μM := by
      refine integral_congr_ae ?_
      filter_upwards [hν0] with x hx
      simp [hx]
    rw [hint_eq, hM] at hvir
    have hHne : b.H ≠ 0 := ne_of_gt b.hH
    have : b.H * bridgeFTop b = b.H * (Real.pi * R * b.γ) := by linarith
    exact mul_left_cancel₀ hHne this

/-! ## Theorem 5B: 3D Non-Axisymmetric Rayleigh--Plateau Stability Ceilings -/

/-- **Theorem 5B (Dirichlet Single-Global-Volume-Constraint Rayleigh--Plateau Ceiling, Eq. (29), `eq:thm5b`).**
    Let `qInf := sInf ((fun x => (b.κ1 x)² + (b.κ2 x)²) '' b.Mset)` be the genuine infimum of
    `|A_M|² = κ_1² + κ_2²` over `b.Mset`. Then:
    1. Full unconditional chain: `p_0² / (2 γ²) ≤ qInf ≤ λ_2^Dir` (and hence `p_0² / (2 γ²) ≤ λ_2^Dir`).
    2. Nonpositive Gaussian curvature chain: if `κ_1 κ_2 ≤ 0` on `b.Mset`, then
       `p_0² / γ² ≤ qInf ≤ λ_2^Dir` (and hence `p_0² / γ² ≤ λ_2^Dir`).
    3. Exact equality on the pinned cylinder at `H = 2 π R`. -/
theorem theorem_5B_dirichlet_rayleigh_ceiling (b : BridgeDirichletStability) :
    let qInf := sInf ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset)
    b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf ∧
      qInf ≤ b.lam2 ∧
      b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ b.lam2 ∧
      ((∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
        b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2) ∧
      (∀ R H : ℝ, 0 < R → 0 < H →
        (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
          H ≤ 2 * Real.pi * R)) := by
  intro qInf
  have hS_ne : ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset).Nonempty := b.hM_ne.image _
  have hS_bdd : BddBelow ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, _, rfl⟩
    positivity
  have hcurv_gen : ∀ x ∈ b.Mset, b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2 := by
    intro x hx
    have hYL := b.hYL x hx
    have hsq : (b.p0 / b.γ) ^ 2 = (b.κ1 x + b.κ2 x) ^ 2 := by rw [hYL]
    have hdiv : b.p0 ^ 2 / (2 * b.γ ^ 2) = (b.p0 / b.γ) ^ 2 / 2 := by ring
    rw [hdiv, hsq]
    nlinarith [sq_nonneg (b.κ1 x - b.κ2 x)]
  have hgen_le_qInf : b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf := by
    refine le_csInf hS_ne ?_
    rintro y ⟨x, hx, rfl⟩
    exact hcurv_gen x hx
  have hqInf_le_pt : ∀ x ∈ b.Mset, qInf ≤ (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2 := by
    intro x hx
    exact csInf_le hS_bdd ⟨x, hx, rfl⟩
  have h_l2_int : ∀ c1 c2 : ℝ, Integrable (fun x => (c1 * b.u1 x + c2 * b.u2 x) ^ 2) b.μM := by
    intro c1 c2
    have hfn : (fun x => (c1 * b.u1 x + c2 * b.u2 x) ^ 2) =
        fun x => (c1 ^ 2 * (b.u1 x) ^ 2 + (2 * c1 * c2) * (b.u1 x * b.u2 x)) + c2 ^ 2 * (b.u2 x) ^ 2 := by
      ext x; ring
    rw [hfn]
    exact ((b.hu1_sq_int.const_mul (c1 ^ 2)).add (b.hu12_int.const_mul (2 * c1 * c2))).add
      (b.hu2_sq_int.const_mul (c2 ^ 2))
  have h_l2_norm : ∀ c1 c2 : ℝ, (∫ x, (c1 * b.u1 x + c2 * b.u2 x) ^ 2 ∂b.μM) = c1 ^ 2 + c2 ^ 2 := by
    intro c1 c2
    have hfn : (fun x => (c1 * b.u1 x + c2 * b.u2 x) ^ 2) =
        fun x => (c1 ^ 2 * (b.u1 x) ^ 2 + (2 * c1 * c2) * (b.u1 x * b.u2 x)) + c2 ^ 2 * (b.u2 x) ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x => c1 ^ 2 * (b.u1 x) ^ 2 + (2 * c1 * c2) * (b.u1 x * b.u2 x)) b.μM :=
      (b.hu1_sq_int.const_mul (c1 ^ 2)).add (b.hu12_int.const_mul (2 * c1 * c2))
    rw [hfn,
      integral_add h12 (b.hu2_sq_int.const_mul (c2 ^ 2)),
      integral_add (b.hu1_sq_int.const_mul (c1 ^ 2)) (b.hu12_int.const_mul (2 * c1 * c2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      b.hu1_norm, b.hu2_norm, b.hu12_orth]
    ring
  have hq_mul_le : ∀ c1 c2 : ℝ, (∫ x, (c1 * b.u1 x + c2 * b.u2 x) ∂b.μM = 0) →
      qInf * (c1 ^ 2 + c2 ^ 2) ≤ c1 ^ 2 * b.lam1 + c2 ^ 2 * b.lam2 := by
    intro c1 c2 hmean
    have hst := b.h_stab (fun x => c1 * b.u1 x + c2 * b.u2 x) (b.hadm_lin c1 c2) hmean
    rw [b.h_rayleigh c1 c2] at hst
    have hmono : qInf * (∫ x, (c1 * b.u1 x + c2 * b.u2 x) ^ 2 ∂b.μM) ≤
        ∫ x, ((b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) * (c1 * b.u1 x + c2 * b.u2 x) ^ 2 ∂b.μM := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((h_l2_int c1 c2).const_mul qInf) (b.h_curv_int c1 c2) ?_
      filter_upwards [b.hM_supp] with x hx
      exact mul_le_mul_of_nonneg_right (hqInf_le_pt x hx) (sq_nonneg _)
    rw [h_l2_norm c1 c2] at hmono
    exact le_trans hmono hst
  set I1 := ∫ x, b.u1 x ∂b.μM
  set I2 := ∫ x, b.u2 x ∂b.μM
  have hq_le : qInf ≤ b.lam2 := by
    by_cases hzero : I1 = 0 ∧ I2 = 0
    · have hmean : ∫ x, ((1 : ℝ) * b.u1 x + 0 * b.u2 x) ∂b.μM = 0 := by
        simp only [one_mul, zero_mul, add_zero]
        exact hzero.1
      have hst := hq_mul_le 1 0 hmean
      linarith [b.hlam_le]
    · have hpos : 0 < I2 ^ 2 + (-I1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : I2 = 0 := by nlinarith [sq_nonneg I2, sq_nonneg (-I1)]
        have h2 : I1 = 0 := by nlinarith [sq_nonneg I2, sq_nonneg (-I1)]
        exact hzero ⟨h2, h1⟩
      have hmean : ∫ x, (I2 * b.u1 x + (-I1) * b.u2 x) ∂b.μM = 0 := by
        rw [integral_add (b.hu1_int.const_mul I2) (b.hu2_int.const_mul (-I1)),
          integral_const_mul, integral_const_mul]
        change I2 * I1 + (-I1) * I2 = 0
        ring
      have hst := hq_mul_le I2 (-I1) hmean
      have hub : I2 ^ 2 * b.lam1 + (-I1) ^ 2 * b.lam2 ≤ (I2 ^ 2 + (-I1) ^ 2) * b.lam2 := by
        nlinarith [b.hlam_le, sq_nonneg I2]
      have hcomb : qInf * (I2 ^ 2 + (-I1) ^ 2) ≤ (I2 ^ 2 + (-I1) ^ 2) * b.lam2 :=
        le_trans hst hub
      nlinarith
  have hcurv_neg : (∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
      b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2 := by
    intro hK
    have hle_qInf : b.p0 ^ 2 / b.γ ^ 2 ≤ qInf := by
      refine le_csInf hS_ne ?_
      rintro y ⟨x, hx, rfl⟩
      have hYL := b.hYL x hx
      have hdiv : b.p0 ^ 2 / b.γ ^ 2 = (b.p0 / b.γ) ^ 2 := by ring
      rw [hdiv, ← hYL]
      nlinarith [hK x hx]
    exact ⟨hle_qInf, le_trans hle_qInf hq_le⟩
  have hcyl : ∀ R H : ℝ, 0 < R → 0 < H →
      (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
        H ≤ 2 * Real.pi * R) := by
    intro R H hR hH
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsecond : 1 / R ^ 2 ≤ Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2 := by
      have : 0 ≤ Real.pi ^ 2 / H ^ 2 := by positivity
      linarith
    rw [ge_iff_le, le_min_iff]
    constructor
    · intro ⟨h1, _⟩
      have hsq : H ^ 2 ≤ (2 * Real.pi * R) ^ 2 := by
        have hmul := (div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)).mp h1
        nlinarith
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    · intro hle
      refine ⟨?_, hsecond⟩
      rw [div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)]
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
  exact ⟨hgen_le_qInf, hq_le, le_trans hgen_le_qInf hq_le, hcurv_neg, hcyl⟩

/-- Exact surface gradient identity for the Neumann cosine test mode `φ(p) = cos(π z / H) - c`:
    `|∇_M(cos(π z / H) - c)|² = (π / H)² sin²(π z / H) (1 - ν_z²)` proved from `surfGradSq`. -/
theorem surfGradSq_cos_z (νE : Vec3 → Vec3) (H c : ℝ) (x : Vec3) (hν : ‖νE x‖ = 1) :
    surfGradSq νE (fun p => Real.cos (Real.pi * vZ p / H) - c) x =
      (Real.pi / H) ^ 2 * (Real.sin (Real.pi * vZ x / H)) ^ 2 * (1 - (vZ (νE x)) ^ 2) := by
  have hz : HasFDerivAt vZ (InnerProductSpace.toDual ℝ Vec3 ez) x := hasFDerivAt_vZ x
  have harg : HasFDerivAt (fun p => Real.pi * vZ p / H)
      ((Real.pi / H) • (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ)) x := by
    have hfn : (fun p => Real.pi * vZ p / H) = fun p => (Real.pi / H) * vZ p := by ext p; ring
    rw [hfn]
    exact hz.const_mul (Real.pi / H)
  have hcos : HasFDerivAt (fun p => Real.cos (Real.pi * vZ p / H))
      ((-Real.sin (Real.pi * vZ x / H)) • ((Real.pi / H) •
        (InnerProductSpace.toDual ℝ Vec3 ez : Vec3 →L[ℝ] ℝ))) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (Real.pi * vZ x / H)) harg
  have hsub : HasFDerivAt (fun p => Real.cos (Real.pi * vZ p / H) - c)
      (InnerProductSpace.toDual ℝ Vec3 ((-(Real.pi / H) * Real.sin (Real.pi * vZ x / H)) • ez)) x := by
    have h1 := hcos.sub_const c
    convert h1 using 1
    rw [map_smul, smul_smul]
    congr 1; ring
  rw [surfGradSq_eq_of_hasFDerivAt νE _ x _ hsub hν]
  have hez_norm : ‖ez‖ = 1 := by simp [ez]
  have hinner : inner ℝ ez (νE x) = vZ (νE x) := by rw [real_inner_comm]; rfl
  rw [norm_smul, hez_norm, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_left]
  simp only [conj_trivial, hinner]
  ring

/-- **Theorem 5B (Neutral Flat-Plate Neumann Rayleigh--Plateau Ceiling, Eq. (30), `eq:thm5b_neu`).**
    With `c := (∫_M cos(π z / H) dμ_M) / |M|`, testing `φ = cos(π z / H) - c` and using the
    proved surface gradient identity `surfGradSq_cos_z` gives Eq. (30) directly. -/
theorem theorem_5B_neumann_rayleigh_ceiling (b : BridgeNeumannStability) :
    let c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
    (∫ x, b.A_M_sq x * (Real.cos (Real.pi * vZ x / b.H) - c) ^ 2 ∂b.μM) ≤
      (Real.pi / b.H) ^ 2 *
        ∫ x, (Real.sin (Real.pi * vZ x / b.H)) ^ 2 * (1 - (vZ (b.νE x)) ^ 2) ∂b.μM := by
  have : IsFiniteMeasure b.μM := b.hfin
  set c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
  have hmean : ∫ x, (Real.cos (Real.pi * vZ x / b.H) - c) ∂b.μM = 0 := by
    rw [integral_sub b.hcos_int (integrable_const c)]
    have hconst : (∫ _, c ∂b.μM) = c * surfaceArea b.μM := by
      have : (fun _ : Vec3 => c) = fun _ => c * (1 : ℝ) := by ext; ring
      rw [this, integral_const_mul]
      rfl
    rw [hconst, div_mul_cancel₀ _ (ne_of_gt b.hM_pos)]
    ring
  have hstab := b.h_neu_stab (fun x => Real.cos (Real.pi * vZ x / b.H) - c) (b.hadm_cos c) hmean
  have hgrad : (∫ x, surfGradSq b.νE (fun p => Real.cos (Real.pi * vZ p / b.H) - c) x ∂b.μM) =
      (Real.pi / b.H) ^ 2 *
        ∫ x, (Real.sin (Real.pi * vZ x / b.H)) ^ 2 * (1 - (vZ (b.νE x)) ^ 2) ∂b.μM := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [b.hunit] with x hx
    rw [surfGradSq_cos_z b.νE b.H c x hx]
    ring
  rwa [hgrad] at hstab

/-- **Constructed 3D Pinned-Cylinder Spectral Derivation (`H ≤ 2 π R`, Theorem 5B):**
    On the circular cylinder `(θ, z) ∈ [0, 2π] × [0, H]` of radius `R > 0` and height `H > 0`
    (`|A_M|² = 1 / R²`, `H_M = 1 / R`), explicitly evaluates the two lowest mean-zero Dirichlet
    eigenmodes `φ_1(z) = sin(2 π z / H)` and `φ_2(θ, z) = cos θ sin(π z / H)`:
    (1) both vanish on `{z = 0, H}` and satisfy `∫_0^{2π} ∫_0^H φ_i R dz dθ = 0`,
    (2) their exact Rayleigh quotients are `4 π² / H²` and `π² / H² + 1 / R²`,
    (3) every Fourier-sine mode `(n, m)` with `n ≥ 1` and `(n, m) ≠ (1, 0)` obeys
        `(n π / H)² + (m / R)² ≥ min(4 π² / H², π² / H² + 1 / R²)`,
    (4) stability holds iff `H ≤ 2 π R`, with exact instability (`δ²F[φ_1] < 0`) whenever `H > 2 π R`. -/
theorem theorem_5B_cylinder_dirichlet_spectral {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ z in (0 : ℝ)..H, Real.sin (2 * Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) =
      (4 * Real.pi ^ 2 / H ^ 2) * (H / 2) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 ∧
    (∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
      min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≤
        ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2) ∧
    ((∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
        1 / R ^ 2 ≤ ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2) ↔ H ≤ 2 * Real.pi * R) ∧
    (2 * Real.pi * R < H →
      (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) <
        (1 / R ^ 2) * (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHne : H ≠ 0 := hH.ne'
  have hpine : Real.pi ≠ 0 := hpi.ne'
  have hmean1 : (∫ z in (0 : ℝ)..H, Real.sin (2 * Real.pi * z / H)) = 0 := by
    let F : ℝ → ℝ := fun z => -(H / (2 * Real.pi)) * Real.cos (2 * Real.pi * z / H)
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (Real.sin (2 * Real.pi * z / H)) z := by
      intro z _
      have harg : HasDerivAt (fun t => 2 * Real.pi * t / H) (2 * Real.pi / H) z := by
        have h1 : HasDerivAt (fun t => (2 * Real.pi) * t) (2 * Real.pi) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
        simpa [mul_assoc] using h1.div_const H
      have h2 := (harg.cos).const_mul (-(H / (2 * Real.pi)))
      convert h2 using 1; field_simp [hHne, hpine]
    have hc : Continuous (fun z => Real.sin (2 * Real.pi * z / H)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have h2pi : 2 * Real.pi * H / H = 2 * Real.pi := by field_simp [hHne]
    simp [F, h2pi, Real.cos_two_pi]
  have hcos4 : (∫ z in (0 : ℝ)..H, Real.cos (4 * Real.pi * z / H)) = 0 := by
    let F : ℝ → ℝ := fun z => (H / (4 * Real.pi)) * Real.sin (4 * Real.pi * z / H)
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (Real.cos (4 * Real.pi * z / H)) z := by
      intro z _
      have harg : HasDerivAt (fun t => 4 * Real.pi * t / H) (4 * Real.pi / H) z := by
        have h1 : HasDerivAt (fun t => (4 * Real.pi) * t) (4 * Real.pi) z := by
          simpa using (hasDerivAt_id z).const_mul (4 * Real.pi)
        simpa [mul_assoc] using h1.div_const H
      have h2 := (harg.sin).const_mul (H / (4 * Real.pi))
      convert h2 using 1; field_simp [hHne, hpine]
    have hc : Continuous (fun z => Real.cos (4 * Real.pi * z / H)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have h4pi : 4 * Real.pi * H / H = 2 * (2 * Real.pi) := by field_simp [hHne]; ring
    simp [F, h4pi, Real.sin_two_mul]
  have hcos2_sq : (∫ z in (0 : ℝ)..H, (Real.cos (2 * Real.pi * z / H)) ^ 2) = H / 2 := by
    have hfn : (fun z => (Real.cos (2 * Real.pi * z / H)) ^ 2) =
        fun z => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (4 * Real.pi * z / H) := by
      ext z
      have h4 : 4 * Real.pi * z / H = 2 * (2 * Real.pi * z / H) := by ring
      rw [h4, Real.cos_two_mul]; ring
    have hc : Continuous (fun z => Real.cos (4 * Real.pi * z / H)) := by fun_prop
    rw [hfn, intervalIntegral.integral_add intervalIntegrable_const
      ((hc.intervalIntegrable _ _).const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_const_mul, hcos4]
    simp; ring
  have hsin2_sq : (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2) = H / 2 := by
    have hfn : (fun z => (Real.sin (2 * Real.pi * z / H)) ^ 2) =
        fun z => (1 : ℝ) - (Real.cos (2 * Real.pi * z / H)) ^ 2 := by
      ext z; linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * z / H)]
    have hc : Continuous (fun z => (Real.cos (2 * Real.pi * z / H)) ^ 2) := by fun_prop
    rw [hfn, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), hcos2_sq]
    simp; ring
  have hgrad1 : (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) =
      (4 * Real.pi ^ 2 / H ^ 2) * (H / 2) := by
    have hfn : (fun z => ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) =
        fun z => (4 * Real.pi ^ 2 / H ^ 2) * (Real.cos (2 * Real.pi * z / H)) ^ 2 := by
      ext z; ring
    rw [hfn, intervalIntegral.integral_const_mul, hcos2_sq]
  have hcos_theta : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos θ) θ :=
      fun θ _ => Real.hasDerivAt_sin θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Real.continuous_cos.intervalIntegrable _ _)]
    simp [Real.sin_two_pi]
  have hspec_lb : ∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
      min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≤
        ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2 := by
    intro n m hn hnm
    by_cases hm : m = 0
    · have hn2 : 2 ≤ n := by omega
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      refine le_trans (min_le_left _ _) ?_
      have h1 : 4 * Real.pi ^ 2 / H ^ 2 ≤ ((n : ℝ) * Real.pi / H) ^ 2 := by
        rw [div_pow, mul_pow, div_le_div_iff_of_pos_right (by positivity : 0 < H ^ 2)]
        have hnsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hnsq (sq_nonneg Real.pi)
      linarith [sq_nonneg ((m : ℝ) / R)]
    · have hm1 : 1 ≤ m := by omega
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine le_trans (min_le_right _ _) ?_
      have h1 : Real.pi ^ 2 / H ^ 2 ≤ ((n : ℝ) * Real.pi / H) ^ 2 := by
        rw [div_pow, mul_pow, div_le_div_iff_of_pos_right (by positivity : 0 < H ^ 2)]
        have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        simpa using mul_le_mul_of_nonneg_right hnsq (sq_nonneg Real.pi)
      have h2 : 1 / R ^ 2 ≤ ((m : ℝ) / R) ^ 2 := by
        rw [div_pow, div_le_div_iff_of_pos_right (by positivity : 0 < R ^ 2)]
        nlinarith
      linarith
  have hiff : (∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
        1 / R ^ 2 ≤ ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2) ↔ H ≤ 2 * Real.pi * R := by
    constructor
    · intro hall
      have h20 := hall 2 0 (by omega) (by omega)
      simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at h20
      have h1 : 1 / R ^ 2 ≤ 4 * Real.pi ^ 2 / H ^ 2 := by
        have hrew : (2 * Real.pi / H) ^ 2 = 4 * Real.pi ^ 2 / H ^ 2 := by ring
        linarith
      have hmul := (div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)).mp h1
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    · intro hle n m hn hnm
      refine le_trans ?_ (hspec_lb n m hn hnm)
      rw [le_min_iff]
      refine ⟨?_, by linarith [show 0 ≤ Real.pi ^ 2 / H ^ 2 by positivity]⟩
      rw [div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)]
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
  have hunstab : 2 * Real.pi * R < H →
      (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) <
        (1 / R ^ 2) * (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2) := by
    intro hgt
    rw [hgrad1, hsin2_sq]
    have hlt : 4 * Real.pi ^ 2 / H ^ 2 < 1 / R ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity : 0 < H ^ 2) (by positivity : 0 < R ^ 2)]
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    exact mul_lt_mul_of_pos_right hlt (by linarith)
  exact ⟨hmean1, hsin2_sq, hgrad1, hcos_theta, hspec_lb, hiff, hunstab⟩

/-- Exact cylinder integrals for Theorem 5B Eq. (30) (`eq:thm5b_neu`): on a vertical cylinder of radius `R > 0`,
    height `H > 0`, and volume `V = π R² H`, `c = 0`, `∫_0^H cos²(π z / H) dz = H / 2 = ∫_0^H sin²(π z / H) dz`,
    so Eq. (30) reduces to `(1 / R²) (H / 2) ≤ (π / H)² (H / 2) ↔ H ≤ π R ↔ H ≤ (π V)^(1/3)`,
    attaining exact equality at `H = π R = (π V)^(1/3)`. -/
theorem theorem_5B_cylinder_neumann_sharpness {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 ∧
    ((1 / R ^ 2) * (H / 2) ≤ (Real.pi / H) ^ 2 * (H / 2) ↔ H ≤ Real.pi * R) ∧
    (H ≤ Real.pi * R ↔ H ≤ (Real.pi * (Real.pi * R ^ 2 * H)) ^ ((1 : ℝ) / 3)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHne : H ≠ 0 := ne_of_gt hH
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  have hint_cos : (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 := by
    let F : ℝ → ℝ := fun z => (H / Real.pi) * Real.sin (Real.pi * z / H)
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (Real.cos (Real.pi * z / H)) z := by
      intro z _
      have harg : HasDerivAt (fun t => Real.pi * t / H) (Real.pi / H) z := by
        have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi z := by
          simpa using (hasDerivAt_id z).const_mul Real.pi
        simpa using h1.div_const H
      have hsin := harg.sin
      have hmul := hsin.const_mul (H / Real.pi)
      have hcoef : H / Real.pi * (Real.cos (Real.pi * z / H) * (Real.pi / H)) =
          Real.cos (Real.pi * z / H) := by field_simp
      simpa [F, hcoef] using hmul
    have hcont : Continuous (fun z => Real.cos (Real.pi * z / H)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [F, mul_div_cancel_right₀ _ hHne, Real.sin_pi]
  have hint_cos2 : (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 := by
    let F : ℝ → ℝ := fun z => z / 2 + (H / (4 * Real.pi)) * Real.sin (2 * Real.pi * z / H)
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F ((Real.cos (Real.pi * z / H)) ^ 2) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const 2
      have harg : HasDerivAt (fun t => 2 * Real.pi * t / H) (2 * Real.pi / H) z := by
        have ha : HasDerivAt (fun t => (2 * Real.pi) * t) (2 * Real.pi) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
        simpa [mul_assoc] using ha.div_const H
      have h2 := (harg.sin).const_mul (H / (4 * Real.pi))
      have hsum : HasDerivAt F (1 / 2 + H / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / H) * (2 * Real.pi / H))) z :=
        h1.add h2
      have hval : 1 / 2 + H / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / H) * (2 * Real.pi / H)) =
          (Real.cos (Real.pi * z / H)) ^ 2 := by
        have hdouble : 2 * Real.pi * z / H = 2 * (Real.pi * z / H) := by ring
        rw [hdouble, Real.cos_two_mul]
        field_simp
        ring
      rwa [hval] at hsum
    have hcont : Continuous (fun z => (Real.cos (Real.pi * z / H)) ^ 2) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : 2 * Real.pi * H / H = 2 * Real.pi := by field_simp
    simp [F, h2pi, Real.sin_two_pi]
  have hint_sin2 : (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 := by
    have hsum : (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) +
        (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H := by
      have hc1 : IntervalIntegrable (fun z => (Real.sin (Real.pi * z / H)) ^ 2) volume 0 H :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const H)).pow 2).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun z => (Real.cos (Real.pi * z / H)) ^ 2) volume 0 H :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)).pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hc1 hc2]
      have h1 : (fun z => (Real.sin (Real.pi * z / H)) ^ 2 + (Real.cos (Real.pi * z / H)) ^ 2) =
          fun _ => (1 : ℝ) := by
        ext z
        exact Real.sin_sq_add_cos_sq _
      rw [h1]
      simp
    linarith
  refine ⟨hint_cos, hint_cos2, hint_sin2, ?_, ?_⟩
  · constructor
    · intro hle
      have h1 : 1 / R ^ 2 ≤ Real.pi ^ 2 / H ^ 2 := by
        have hpos : 0 < H / 2 := by linarith
        have h2 := le_of_mul_le_mul_right hle hpos
        have h3 : (Real.pi / H) ^ 2 = Real.pi ^ 2 / H ^ 2 := by ring
        linarith
      have hmul := (div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)).mp h1
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    · intro hle
      have h1 : 1 / R ^ 2 ≤ (Real.pi / H) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)]
        nlinarith [hR, hH, hpi, mul_pos hpi hR]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · have hVpos : 0 < Real.pi * (Real.pi * R ^ 2 * H) := by positivity
    constructor
    · intro hle
      have hsq : H ^ 2 ≤ (Real.pi * R) ^ 2 := by nlinarith [hH, hpi, hR]
      have hcub : H ^ 3 ≤ Real.pi * (Real.pi * R ^ 2 * H) := by nlinarith [hH, hsq]
      have hr : (H ^ 3) ^ ((1 : ℝ) / 3) ≤ (Real.pi * (Real.pi * R ^ 2 * H)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hcub (by positivity)
      have hH3 : (H ^ 3) ^ ((1 : ℝ) / 3) = H := by
        rw [← Real.rpow_natCast H 3, ← Real.rpow_mul hH.le]
        norm_num
      linarith
    · intro hle
      have hcub : H ^ 3 ≤ ((Real.pi * (Real.pi * R ^ 2 * H)) ^ ((1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ hH.le hle 3
      have hpow : ((Real.pi * (Real.pi * R ^ 2 * H)) ^ ((1 : ℝ) / 3)) ^ 3 =
          Real.pi * (Real.pi * R ^ 2 * H) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hVpos.le]
        norm_num
      rw [hpow] at hcub
      have h2 : H ^ 2 ≤ (Real.pi * R) ^ 2 := by nlinarith [hH]
      have hpiR : 0 < Real.pi * R := mul_pos hpi hR
      nlinarith [hH, hpiR]

/-! ## Theorem 5C: Lateral Pinning Decomposition, Furmidge Bounds, and Escapes -/

/-- **Theorem 5C (Smooth Contact-Line Lateral Decomposition, Eq. (31), `eq:thm5c`).**
    On smooth segments where `m_M = cos θ n_S - sin θ ν_S`, contracting with `e` decomposes
    `F_∥ = -γ ∮_Γ (cos θ (n_S · e) - sin θ (ν_S · e)) ds - ∫_W p (ν_S · e) dH²`. -/
lemma theorem_5C_lateral_balance_smooth (θ : ℝ) (nS νS e : Vec3) :
    inner ℝ (Real.cos θ • nS - Real.sin θ • νS) e =
      Real.cos θ * inner ℝ nS e - Real.sin θ * inner ℝ νS e := by
  rw [inner_sub_left, inner_smul_left, inner_smul_left]
  simp

/-- **Theorem 5C (Integrated Lateral Pinning Decomposition, Eq. (31), `eq:thm5c`).**
    Given the global lateral force balance `F_lat = -γ ∫_Γ (m_M · e) dμ_Γ - ∫_W p (ν_S · e) dμ_W`
    and smooth contact-line decomposition `m_M = cos θ n_S - sin θ ν_S` a.e. on `Γ`, integrating
    yields the second line of Eq. (31). -/
theorem theorem_5C_lateral_balance_integrated
    {γ F_lat : ℝ} {μΓ μW : Measure Vec3}
    {mM nS νS : Vec3 → Vec3} {θ_loc p_wall : Vec3 → ℝ} {e : Vec3}
    (_hm_int : Integrable (fun s => inner ℝ (mM s) e) μΓ)
    (_hp_int : Integrable (fun x => p_wall x * inner ℝ (νS x) e) μW)
    (h_eq31_gen : F_lat = -γ * (∫ s, inner ℝ (mM s) e ∂μΓ) -
      ∫ x, p_wall x * inner ℝ (νS x) e ∂μW)
    (hm_smooth : ∀ᵐ s ∂μΓ, mM s = Real.cos (θ_loc s) • nS s - Real.sin (θ_loc s) • νS s) :
    F_lat = -γ * (∫ s, (Real.cos (θ_loc s) * inner ℝ (nS s) e -
        Real.sin (θ_loc s) * inner ℝ (νS s) e) ∂μΓ) -
      ∫ x, p_wall x * inner ℝ (νS x) e ∂μW := by
  rw [h_eq31_gen]
  congr 1
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hm_smooth] with s hs
  rw [hs, theorem_5C_lateral_balance_smooth]

/-- **Theorem 5C (Flat-Plate Chord-Multiplicity Furmidge Bound `k ≤ 1` and Step Sharpness).**
    For `θ_R < θ_A` (`0 ≤ θ_R`, `θ_A ≤ π`) and `w > 0`:
    1. If `F_par = γ ∫_0^w S(y) dy` with `S(y) ≤ (cos θ_R - cos θ_A) N(y)`, then
       `F_par ≤ γ (cos θ_R - cos θ_A) ∫_0^w N(y) dy`.
    2. For an `e`-convex footprint (`N(y) = 1` on `[0, w]`), the Furmidge retention factor
       `k = F_par / (γ w (cos θ_R - cos θ_A))` satisfies `k ≤ 1`, with exact equality `k = 1`
       for the piecewise-constant step profile `S(y) = cos θ_R - cos θ_A`. -/
theorem theorem_5C_furmidge_chord_bound {γ w θR θA F_par : ℝ}
    {S N : ℝ → ℝ}
    (hγ : 0 < γ) (hw : 0 < w)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hS_int : IntervalIntegrable S volume 0 w)
    (hN_int : IntervalIntegrable N volume 0 w)
    (hF_eq : F_par = γ * ∫ y in (0 : ℝ)..w, S y)
    (hchord : ∀ y ∈ Set.Icc (0 : ℝ) w, S y ≤ (Real.cos θR - Real.cos θA) * N y) :
    0 < Real.cos θR - Real.cos θA ∧
      F_par ≤ γ * (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, N y = 1) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) ≤ 1) ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, S y = Real.cos θR - Real.cos θA) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) = 1) := by
  have hΔcos : 0 < Real.cos θR - Real.cos θA := by
    have := Real.strictAntiOn_cos ⟨hθR0, by linarith⟩ ⟨by linarith, hθApi⟩ hθ
    linarith
  have hle_int : (∫ y in (0 : ℝ)..w, S y) ≤ (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (le_of_lt hw) hS_int (hN_int.const_mul _) hchord
  have hF_le : F_par ≤ γ * (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y := by
    rw [hF_eq]
    nlinarith
  refine ⟨hΔcos, hF_le, ?_, ?_⟩
  · intro hN1
    have hNint : (∫ y in (0 : ℝ)..w, N y) = w := by
      have hcon : (∫ y in (0 : ℝ)..w, N y) = ∫ _ in (0 : ℝ)..w, (1 : ℝ) :=
        intervalIntegral.integral_congr (fun y hy => hN1 y (by rwa [Set.uIcc_of_le (le_of_lt hw)] at hy))
      rw [hcon]
      simp
    rw [hNint] at hF_le
    have hden : 0 < γ * w * (Real.cos θR - Real.cos θA) := by positivity
    exact (div_le_one hden).mpr (by linarith)
  · intro hstep
    have hSint : (∫ y in (0 : ℝ)..w, S y) = w * (Real.cos θR - Real.cos θA) := by
      have hcon : (∫ y in (0 : ℝ)..w, S y) = ∫ _ in (0 : ℝ)..w, (Real.cos θR - Real.cos θA) :=
        intervalIntegral.integral_congr (fun y hy => hstep y (by rwa [Set.uIcc_of_le (le_of_lt hw)] at hy))
      rw [hcon]
      simp
      ring
    rw [hF_eq, hSint]
    have hden : γ * w * (Real.cos θR - Real.cos θA) ≠ 0 := by positivity
    field_simp

/-- **Theorem 5C (Affine-in-`x` Cosine Profile Exact Identity `k_aff = A_0 / (w L)`).**
    For any `e_∥`-convex planar footprint bounded by chords `[x_min(y), x_max(y)]` over `y ∈ [0, w]`
    of area `A_0 = ∫_0^w (x_max(y) - x_min(y)) dy` carrying an admissible affine-in-`x` profile
    `cos θ(x) = a - b x` with `0 ≤ b ≤ (cos θ_R - cos θ_A) / L`:
    1. Chord integration yields `F_par = γ ∫_0^w (cos θ(x_min y) - cos θ(x_max y)) dy = γ b A_0`
       directly (Green's-theorem identity).
    2. `k = b A_0 / (w (cos θ_R - cos θ_A)) ≤ A_0 / (w L)`.
    3. For the endpoint-normalized full-range affine profile `b = (cos θ_R - cos θ_A) / L`,
       `k_aff = A_0 / (w L)` (giving `π/4` for ellipses `A_0 = π (w/2)(L/2)` and `1/2` for
       axis-aligned diamonds/triangles `A_0 = w L / 2`). -/
theorem theorem_5C_affine_profile_identity {γ w L a b θR θA : ℝ}
    {xMin xMax : ℝ → ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hL : 0 < L)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hb : b ≤ (Real.cos θR - Real.cos θA) / L)
    (hx_le : ∀ y ∈ Set.Icc (0 : ℝ) w, xMin y ≤ xMax y)
    (_hxMin_int : IntervalIntegrable xMin volume 0 w)
    (_hxMax_int : IntervalIntegrable xMax volume 0 w) :
    let cosProf := fun x : ℝ => a - b * x
    let A0 := ∫ y in (0 : ℝ)..w, (xMax y - xMin y)
    let F_par := γ * ∫ y in (0 : ℝ)..w, (cosProf (xMin y) - cosProf (xMax y))
    let k := F_par / (γ * w * (Real.cos θR - Real.cos θA))
    F_par = γ * b * A0 ∧
      k = b * A0 / (w * (Real.cos θR - Real.cos θA)) ∧
      k ≤ A0 / (w * L) ∧
      (b = (Real.cos θR - Real.cos θA) / L → k = A0 / (w * L)) ∧
      (Real.pi * (w / 2) * (L / 2)) / (w * L) = Real.pi / 4 ∧
      (w * L / 2) / (w * L) = 1 / 2 := by
  have hΔcos : 0 < Real.cos θR - Real.cos θA := by
    have := Real.strictAntiOn_cos ⟨hθR0, by linarith⟩ ⟨by linarith, hθApi⟩ hθ
    linarith
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hwne : w ≠ 0 := ne_of_gt hw
  have hLne : L ≠ 0 := ne_of_gt hL
  have hΔne : Real.cos θR - Real.cos θA ≠ 0 := ne_of_gt hΔcos
  dsimp only
  set A0 := ∫ y in (0 : ℝ)..w, (xMax y - xMin y)
  have hA0 : 0 ≤ A0 := by
    refine intervalIntegral.integral_nonneg (le_of_lt hw) ?_
    intro y hy
    linarith [hx_le y hy]
  have hF_eq : γ * (∫ y in (0 : ℝ)..w, ((a - b * xMin y) - (a - b * xMax y))) = γ * b * A0 := by
    have hfun : (fun y => (a - b * xMin y) - (a - b * xMax y)) = fun y => b * (xMax y - xMin y) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    simp only [A0]
    ring
  have hk_eq : (γ * ∫ y in (0 : ℝ)..w, ((a - b * xMin y) - (a - b * xMax y))) /
        (γ * w * (Real.cos θR - Real.cos θA)) =
      b * A0 / (w * (Real.cos θR - Real.cos θA)) := by
    rw [hF_eq]
    field_simp
  refine ⟨hF_eq, hk_eq, ?_, ?_, ?_, ?_⟩
  · rw [hk_eq]
    have hmul : b * A0 * (w * L) ≤ A0 * (w * (Real.cos θR - Real.cos θA)) := by
      have hbL : b * L ≤ Real.cos θR - Real.cos θA := (le_div_iff₀ hL).mp hb
      nlinarith [mul_nonneg hA0 (le_of_lt hw)]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hmul
  · intro hbeq
    rw [hk_eq, hbeq]
    field_simp
  · field_simp; ring
  · field_simp

/-- **Theorem 5C (Constructed 3D Tilted Rectangular Rough-Pocket Planar-Meniscus Equilibrium &
    Unbounded Retention Escape):**
    On a 3D rectangular pocket `[0, L] × [0, W] × [0, D]` of volume `V = L W D > 0` whose side
    walls carry neutral contact angle `θ_Y = π/2` (`cos θ_Y = 0`, zero lateral capillary force)
    with a planar free meniscus orthogonal to gravity (`H_M ≡ 0`) and hydrostatic pressure
    `p(x, y, z) = Δρ (g_∥ x + g_⊥ z)` (satisfying `∇p = Δρ (g_∥, 0, g_⊥)`):
    (1) the exact wall-pressure traction integral `∫_0^W ∫_0^D (p(L, y, z) - p(0, y, z)) dz dy`
        equals the full lateral weight `F_∥ = Δρ (L W D) g_∥`,
    (2) the normalized retention `F_∥ / (γ V^(1/3))` diverges to `+∞` as `g_∥ → +∞`
        (and as `γ → 0⁺`), so no fixed-volume capillary upper bound holds on rough substrates. -/
theorem theorem_5C_rough_pocket_3D_equilibrium {γ drho L W D g_perp : ℝ}
    (hγ : 0 < γ) (hρ : 0 < drho) (hL : 0 < L) (hW : 0 < W) (hD : 0 < D) :
    let V := L * W * D
    (∀ g_par : ℝ,
      let p : ℝ → ℝ → ℝ → ℝ := fun x _y z => drho * (g_par * x + g_perp * z)
      (∫ y in (0 : ℝ)..W, ∫ z in (0 : ℝ)..D, (p L y z - p 0 y z)) = drho * V * g_par) ∧
    Filter.Tendsto (fun g_par : ℝ => drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3)))
      Filter.atTop Filter.atTop ∧
    (∀ g_par : ℝ, 0 < g_par →
      Filter.Tendsto (fun γ' : ℝ => drho * V * g_par / (γ' * V ^ ((1 : ℝ) / 3)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) := by
  intro V
  have hV : 0 < V := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro g_par
    dsimp only
    trans (∫ _y in (0 : ℝ)..W, ∫ _z in (0 : ℝ)..D, drho * g_par * L)
    · congr 1; ext y; congr 1; ext z; ring
    · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, V]; ring
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    have hden : 0 < γ * V ^ ((1 : ℝ) / 3) := mul_pos hγ (Real.rpow_pos_of_pos hV _)
    have hnum : 0 < drho * V := mul_pos hρ hV
    refine ⟨max 0 (M * (γ * V ^ ((1 : ℝ) / 3)) / (drho * V)), fun g_par hg => ?_⟩
    have h1 : M * (γ * V ^ ((1 : ℝ) / 3)) / (drho * V) ≤ g_par := le_trans (le_max_right _ _) hg
    have h2 : M * (γ * V ^ ((1 : ℝ) / 3)) ≤ drho * V * g_par := by
      have := (div_le_iff₀ hnum).mp h1; linarith
    exact (le_div_iff₀ hden).mpr h2
  · intro g_par hg_par
    rw [Filter.tendsto_atTop]
    intro M
    have hnum : 0 < drho * V * g_par := by positivity
    have hV13 : 0 < V ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hV _
    set δ := drho * V * g_par / ((max M 1) * V ^ ((1 : ℝ) / 3))
    have hδ_pos : 0 < δ := by positivity
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun γ' hγ' hpos => ?_⟩
    have hγ'_pos : 0 < γ' := hpos
    have hγ'_lt : γ' < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ'_pos] at hγ'
      exact hγ'
    have hden_pos : 0 < γ' * V ^ ((1 : ℝ) / 3) := mul_pos hγ'_pos hV13
    rw [le_div_iff₀ hden_pos]
    have hmul : γ' * ((max M 1) * V ^ ((1 : ℝ) / 3)) < drho * V * g_par := by
      have := (lt_div_iff₀ (by positivity : 0 < (max M 1) * V ^ ((1 : ℝ) / 3))).mp hγ'_lt
      exact this
    have hM_le : M * (γ' * V ^ ((1 : ℝ) / 3)) ≤ γ' * ((max M 1) * V ^ ((1 : ℝ) / 3)) := by
      have h1 : M ≤ max M 1 := le_max_left M 1
      nlinarith [mul_pos hγ'_pos hV13]
    linarith

/-- **Theorem 5C (Rough-Pocket Unbounded Retention Escape).**
    On a rough pocket with walls aligned to `g` and `θ_Y = π/2` (so the contact-line capillary
    term vanishes and `F_∥ = -∫_W p (ν_S · e) dH² = Δρ V g_∥`), for any fixed `γ > 0`, `Δρ > 0`,
    `V > 0` and any target `M : ℝ`, there exists `g_∥ > 0` with `Δρ V g_∥ / (γ V^(1/3)) > M`. -/
theorem theorem_5C_rough_pocket_escape {γ drho V : ℝ} (hγ : 0 < γ) (hρ : 0 < drho) (hV : 0 < V)
    (M : ℝ) :
    ∃ g_par : ℝ, 0 < g_par ∧ M < drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3)) := by
  have hden : 0 < γ * V ^ ((1 : ℝ) / 3) := mul_pos hγ (Real.rpow_pos_of_pos hV _)
  have hnum_coef : 0 < drho * V := mul_pos hρ hV
  let g_par := (max M 0 + 1) * (γ * V ^ ((1 : ℝ) / 3)) / (drho * V)
  refine ⟨g_par, by positivity, ?_⟩
  have hcalc : drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3)) = max M 0 + 1 := by
    simp only [g_par]
    have h1 : drho * V ≠ 0 := ne_of_gt hnum_coef
    have h2 : γ * V ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt hden
    field_simp
  rw [hcalc]
  linarith [le_max_left M 0]

/-- Step 1 for Theorem 5C rivulet: properties of `B_max` and the vertex factorization
    `u_{B_max}(ξ) = 1 - (B_max / 2) (ξ - ξ_*)²`. -/
lemma rivuletBMax_spec {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    let s := Real.sin θR + Real.sin θA
    let Bmax := rivuletBMax θR θA
    let ξStar := -s / Bmax
    0 < Real.sin θR ∧ 0 < Real.sin θA ∧ Real.sin θR < 1 ∧ Real.sin θA < 1 ∧
      0 < Real.cos θR ∧ 0 < Real.cos θA ∧ Real.cos θA < Real.cos θR ∧
      2 * s < Bmax ∧ ξStar ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧
      (∀ ξ : ℝ, rivuletSlope θR θA Bmax ξ = 1 - (Bmax / 2) * (ξ - ξStar) ^ 2) := by
  have hsR_pos : 0 < Real.sin θR := Real.sin_pos_of_pos_of_lt_pi hθR0 (by linarith)
  have hsA_pos : 0 < Real.sin θA := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsR_lt1 : Real.sin θR < 1 := by
    have := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith : θR < Real.pi / 2)
    simpa [Real.sin_pi_div_two] using this
  have hsA_lt1 : Real.sin θA < 1 := by
    have := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθAhalf
    simpa [Real.sin_pi_div_two] using this
  have hcR_pos : 0 < Real.cos θR := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcA_pos : 0 < Real.cos θA := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθAhalf⟩
  have hcA_lt_cR : Real.cos θA < Real.cos θR :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ
  set s := Real.sin θR + Real.sin θA
  set d := Real.sin θR - Real.sin θA
  set Bmax := rivuletBMax θR θA
  have hrad_pos : 0 < (2 - d) ^ 2 - s ^ 2 := by
    have h1 : 2 - d - s = 2 * (1 - Real.sin θR) := by simp [s, d]; ring
    have h2 : 2 - d + s = 2 * (1 + Real.sin θA) := by simp [s, d]; ring
    nlinarith
  have hBmax_gt : 2 * s < Bmax := by
    have h1 : 2 - d > s := by simp [s, d]; linarith
    have h2 : 0 < Real.sqrt ((2 - d) ^ 2 - s ^ 2) := Real.sqrt_pos.mpr hrad_pos
    change 2 * s < 2 * ((2 - d) + Real.sqrt ((2 - d) ^ 2 - s ^ 2))
    linarith
  have hBmax_pos : 0 < Bmax := by linarith
  have hBmax_eq : Bmax ^ 2 - 4 * (2 - d) * Bmax + 4 * s ^ 2 = 0 := by
    have hsub : Bmax / 2 - (2 - d) = Real.sqrt ((2 - d) ^ 2 - s ^ 2) := by
      change 2 * ((2 - d) + Real.sqrt ((2 - d) ^ 2 - s ^ 2)) / 2 - (2 - d) = _
      ring
    have hsq := congrArg (fun x => x ^ 2) hsub
    rw [Real.sq_sqrt (le_of_lt hrad_pos)] at hsq
    linarith
  set ξStar := -s / Bmax
  have hξ_mem : ξStar ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
    constructor
    · rw [lt_div_iff₀ hBmax_pos]; linarith
    · exact div_neg_of_neg_of_pos (by linarith) hBmax_pos
  have hu_form : ∀ ξ : ℝ, rivuletSlope θR θA Bmax ξ = 1 - (Bmax / 2) * (ξ - ξStar) ^ 2 := by
    intro ξ
    have hBne : Bmax ≠ 0 := ne_of_gt hBmax_pos
    simp only [rivuletSlope, ξStar]
    have hcalc : (1 - Bmax / 2 * (ξ - -s / Bmax) ^ 2) -
        (Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) + Bmax / 2 * (1 / 4 - ξ ^ 2)) =
        -(Bmax ^ 2 - 4 * (2 - d) * Bmax + 4 * s ^ 2) / (8 * Bmax) := by
      simp only [s, d]; field_simp; ring
    rw [hBmax_eq] at hcalc
    simp only [neg_zero, zero_div] at hcalc
    linarith
  exact ⟨hsR_pos, hsA_pos, hsR_lt1, hsA_lt1, hcR_pos, hcA_pos, hcA_lt_cR, hBmax_gt, hξ_mem, hu_form⟩

/-- Step 2 for Theorem 5C rivulet: uniform `(-1, 1)` bounds on `u_B(ξ)` for `B ∈ [0, B_max)`. -/
lemma rivuletSlope_bounds {θR θA B : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2)
    (hB0 : 0 ≤ B) (hB_lt : B < rivuletBMax θR θA) :
    ∃ M_u : ℝ, M_u < 1 ∧ ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -Real.sin θA ≤ rivuletSlope θR θA B ξ ∧ rivuletSlope θR θA B ξ ≤ M_u := by
  have ⟨hsR_pos, hsA_pos, hsR_lt1, _hsA_lt1, _hcR, _hcA, _hc, hBmax_gt, _hξ, hu_form⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  have hBmax_pos : 0 < Bmax := by linarith
  have hlow : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), -Real.sin θA ≤ rivuletSlope θR θA B ξ := by
    intro ξ hξ
    have hquad : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hlin : -Real.sin θA ≤ Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) := by
      nlinarith [hξ.1, hξ.2, hsR_pos, hsA_pos]
    simp only [rivuletSlope]
    nlinarith
  have hlt1 : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), rivuletSlope θR θA B ξ < 1 := by
    intro ξ hξ
    have hdiff : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B ξ =
        ((Bmax - B) / 2) * (1 / 4 - ξ ^ 2) := by
      simp [rivuletSlope]; ring
    by_cases hbdry : ξ = -1 / 2 ∨ ξ = 1 / 2
    · rcases hbdry with rfl | rfl
      · simp [rivuletSlope]; linarith
      · simp [rivuletSlope]; linarith
    · have hstrict : 0 < 1 / 4 - ξ ^ 2 := by
        have h1 : -1 / 2 < ξ := lt_of_le_of_ne hξ.1 (fun h => hbdry (Or.inl h.symm))
        have h2 : ξ < 1 / 2 := lt_of_le_of_ne hξ.2 (fun h => hbdry (Or.inr h))
        nlinarith
      have hBmax_le1 : rivuletSlope θR θA Bmax ξ ≤ 1 := by
        rw [hu_form ξ]
        nlinarith [sq_nonneg (ξ - -(Real.sin θR + Real.sin θA) / Bmax)]
      nlinarith
  have hc : Continuous (rivuletSlope θR θA B) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).sub
      (continuous_const.mul (continuous_const.add continuous_id))).add
      (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
  obtain ⟨ξm, hξm_mem, hξm_max⟩ :=
    isCompact_Icc.exists_isMaxOn
      (show (Set.Icc (-1 / 2 : ℝ) (1 / 2)).Nonempty from ⟨0, by norm_num, by norm_num⟩)
      hc.continuousOn
  exact ⟨rivuletSlope θR θA B ξm, hlt1 ξm hξm_mem, fun ξ hξ => ⟨hlow ξ hξ, hξm_max hξ⟩⟩

/-- Step 3: strict monotonicity of `u ↦ u / √(1 - u²)` on `(-1, 1)`. -/
lemma slope_div_sqrt_strictMono {u1 u2 : ℝ} (h1 : -1 < u1) (hlt : u1 < u2) (h2 : u2 < 1) :
    u1 / Real.sqrt (1 - u1 ^ 2) < u2 / Real.sqrt (1 - u2 ^ 2) := by
  have hr1 : 0 < Real.sqrt (1 - u1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : 0 < Real.sqrt (1 - u2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_lt_div_iff₀ hr1 hr2]
  by_cases hu1 : u1 ≤ 0
  · by_cases hu2 : 0 ≤ u2
    · rcases lt_or_eq_of_le hu1 with h1neg | rfl
      · have : u1 * Real.sqrt (1 - u2 ^ 2) < 0 := mul_neg_of_neg_of_pos h1neg hr2
        have : 0 ≤ u2 * Real.sqrt (1 - u1 ^ 2) := mul_nonneg hu2 (le_of_lt hr1)
        linarith
      · have h2pos : 0 < u2 := by linarith
        have : 0 < u2 * Real.sqrt (1 - 0 ^ 2) := mul_pos h2pos hr1
        linarith
    · push Not at hu2
      have hsq : u2 ^ 2 * (1 - u1 ^ 2) < u1 ^ 2 * (1 - u2 ^ 2) := by nlinarith
      have hLneg : u1 * Real.sqrt (1 - u2 ^ 2) < 0 := mul_neg_of_neg_of_pos (by linarith) hr2
      have hRneg : u2 * Real.sqrt (1 - u1 ^ 2) < 0 := mul_neg_of_neg_of_pos hu2 hr1
      have hsq' : (u2 * Real.sqrt (1 - u1 ^ 2)) ^ 2 < (u1 * Real.sqrt (1 - u2 ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
        exact hsq
      nlinarith
  · push Not at hu1
    have hsq : u1 ^ 2 * (1 - u2 ^ 2) < u2 ^ 2 * (1 - u1 ^ 2) := by nlinarith
    have hsq' : (u1 * Real.sqrt (1 - u2 ^ 2)) ^ 2 < (u2 * Real.sqrt (1 - u1 ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      exact hsq
    have hLpos : 0 < u1 * Real.sqrt (1 - u2 ^ 2) := mul_pos hu1 hr2
    have hRpos : 0 < u2 * Real.sqrt (1 - u1 ^ 2) := mul_pos (by linarith) hr1
    nlinarith

/-- Step 4 for Theorem 5C rivulet: exact value `I(0) = (cos θ_A - cos θ_R) / (sin θ_R + sin θ_A)`. -/
lemma rivuletClosureIntegral_zero {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    rivuletClosureIntegral θR θA 0 =
      (Real.cos θA - Real.cos θR) / (Real.sin θR + Real.sin θA) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, hcR_pos, hcA_pos, _hc, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set s := Real.sin θR + Real.sin θA
  set d := Real.sin θR - Real.sin θA
  have hs_pos : 0 < s := by linarith
  have hBmax_pos : 0 < rivuletBMax θR θA := by linarith
  unfold rivuletClosureIntegral
  let u0 : ℝ → ℝ := fun ξ => rivuletSlope θR θA 0 ξ
  have hu0_eq : ∀ ξ, u0 ξ = d / 2 - s * ξ := by
    intro ξ; simp [u0, rivuletSlope, s, d]; ring
  obtain ⟨Mu, hMu, hbd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf le_rfl hBmax_pos
  have hu0_lt1 : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), 0 < 1 - (u0 ξ) ^ 2 := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
    have ⟨hlo, hhi⟩ := hbd ξ hξ
    nlinarith
  let F : ℝ → ℝ := fun ξ => Real.sqrt (1 - (u0 ξ) ^ 2) / s
  have hderiv : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt F (u0 ξ / Real.sqrt (1 - (u0 ξ) ^ 2)) ξ := by
    intro ξ hξ
    have hpos := hu0_lt1 ξ hξ
    have hu' : HasDerivAt u0 (-s) ξ := by
      have h1 : u0 = fun t => d / 2 - s * t := funext hu0_eq
      rw [h1]
      have hd1 : HasDerivAt (fun t : ℝ => d / 2) 0 ξ := hasDerivAt_const ξ (d / 2)
      have hd2 : HasDerivAt (fun t : ℝ => s * t) s ξ := by
        have := (hasDerivAt_id ξ).const_mul s
        rwa [mul_one] at this
      have hd3 := hd1.sub hd2
      rwa [zero_sub] at hd3
    have h1sub : HasDerivAt (fun t => 1 - (u0 t) ^ 2) (2 * s * u0 ξ) ξ := by
      have hsq : HasDerivAt (fun t => (u0 t) ^ 2) (((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s)) ξ :=
        hu'.pow 2
      have hsub : HasDerivAt (fun t => 1 - (u0 t) ^ 2)
          (0 - ((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s)) ξ :=
        (hasDerivAt_const ξ (1 : ℝ)).sub hsq
      have heq_val : 0 - ((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s) = 2 * s * u0 ξ := by
        norm_num; ring
      rwa [heq_val] at hsub
    have hrt := h1sub.sqrt (ne_of_gt hpos)
    have hdiv := hrt.div_const s
    have hval : 2 * s * u0 ξ / (2 * Real.sqrt (1 - u0 ξ ^ 2)) / s =
        u0 ξ / Real.sqrt (1 - u0 ξ ^ 2) := by
      have hsne : s ≠ 0 := ne_of_gt hs_pos
      have hrtne : Real.sqrt (1 - u0 ξ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
    rwa [hval] at hdiv
  have hu0_cont : Continuous u0 := by
    have h1 : u0 = fun t => d / 2 - s * t := funext hu0_eq
    rw [h1]
    exact continuous_const.sub (continuous_const.mul continuous_id)
  have hcont : ContinuousOn (fun ξ => u0 ξ / Real.sqrt (1 - (u0 ξ) ^ 2)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.div hu0_cont.continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub (hu0_cont.pow 2))).continuousOn ?_
    intro ξ hξ
    exact ne_of_gt (Real.sqrt_pos.mpr (hu0_lt1 ξ hξ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hA : u0 (1 / 2) = -Real.sin θA := by simp [u0, rivuletSlope]; ring
  have hR : u0 (-1 / 2) = Real.sin θR := by simp [u0, rivuletSlope]; ring
  have hsqA : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
    have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θA]
    rw [this, Real.sqrt_sq (le_of_lt hcA_pos)]
  have hsqR : Real.sqrt (1 - (Real.sin θR) ^ 2) = Real.cos θR := by
    have : 1 - (Real.sin θR) ^ 2 = (Real.cos θR) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θR]
    rw [this, Real.sqrt_sq (le_of_lt hcR_pos)]
  simp only [F, hA, hR, hsqA, hsqR]
  ring

/-- Step 5 for Theorem 5C rivulet: `I(B)` is continuous and strictly increasing on `[0, B_max)`. -/
lemma rivuletClosureIntegral_cont_mono {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    ContinuousOn (rivuletClosureIntegral θR θA) (Set.Ico 0 (rivuletBMax θR θA)) ∧
      StrictMonoOn (rivuletClosureIntegral θR θA) (Set.Ico 0 (rivuletBMax θR θA)) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, _hcR, _hcA, _hc, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  have hBmax_pos : 0 < Bmax := by linarith
  have hslope_joint_cont : Continuous (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_snd)).sub
      (continuous_const.mul (continuous_const.add continuous_snd))).add
      ((continuous_fst.div_const 2).mul (continuous_const.sub (continuous_snd.pow 2)))
  constructor
  · intro B0 hB0
    let Bcap : ℝ := (B0 + Bmax) / 2
    have hB0_lt : B0 < Bcap := by show B0 < (B0 + Bmax) / 2; linarith [hB0.2]
    have hBcap_lt : Bcap < Bmax := by show (B0 + Bmax) / 2 < Bmax; linarith [hB0.2]
    have hBcap_nn : 0 ≤ Bcap := by show 0 ≤ (B0 + Bmax) / 2; linarith [hB0.1, hBmax_pos]
    obtain ⟨Mu, hMu_lt1, hMu_bd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hBcap_nn hBcap_lt
    have hcont_joint : ContinuousOn
        (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2 / Real.sqrt (1 - (rivuletSlope θR θA p.1 p.2) ^ 2))
        (Set.Icc 0 Bcap ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine ContinuousOn.div hslope_joint_cont.continuousOn
        (Real.continuous_sqrt.comp (continuous_const.sub (hslope_joint_cont.pow 2))).continuousOn ?_
      rintro ⟨B, ξ⟩ ⟨hB, hξ⟩
      have hlo : -Real.sin θA ≤ rivuletSlope θR θA B ξ := by
        have hquad : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
        have hlin : -Real.sin θA ≤ Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) := by
          nlinarith [hξ.1, hξ.2, hsR_pos, hsA_pos]
        simp only [rivuletSlope]
        nlinarith [hB.1]
      have hle_cap : rivuletSlope θR θA B ξ ≤ rivuletSlope θR θA Bcap ξ := by
        simp only [rivuletSlope]
        have hq : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
        nlinarith [hB.2]
      have hhi : rivuletSlope θR θA B ξ ≤ Mu := le_trans hle_cap (hMu_bd ξ hξ).2
      have hpos : 0 < 1 - (rivuletSlope θR θA B ξ) ^ 2 := by nlinarith
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcomp : IsCompact (Set.Icc (0 : ℝ) Bcap ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous hcont_joint
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (by linarith)
    refine ⟨min δ (Bcap - B0), lt_min hδ_pos (by linarith), ?_⟩
    intro B hB hdist
    have hB_le : B ≤ Bcap := by
      have h1 : |B - B0| < Bcap - B0 := by
        have := lt_of_lt_of_le hdist (min_le_right _ _)
        rwa [Real.dist_eq] at this
      linarith [(abs_lt.mp h1).2]
    have hB_mem : B ∈ Set.Icc (0 : ℝ) Bcap := ⟨hB.1, hB_le⟩
    have hB0_mem : B0 ∈ Set.Icc (0 : ℝ) Bcap := ⟨hB0.1, le_of_lt hB0_lt⟩
    have hI_int : ∀ B' ∈ Set.Icc (0 : ℝ) Bcap,
        IntervalIntegrable
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          volume (-1 / 2) (1 / 2) := by
      intro B' hB'
      have hc : ContinuousOn
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        exact hcont_joint.comp (continuousOn_const.prodMk continuousOn_id)
          (fun ξ hξ => ⟨hB', hξ⟩)
      exact hc.intervalIntegrable
    rw [Real.dist_eq]
    unfold rivuletClosureIntegral
    rw [← intervalIntegral.integral_sub (hI_int B hB_mem) (hI_int B0 hB0_mem)]
    have hnorm : |∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
        (rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2) -
         rivuletSlope θR θA B0 ξ / Real.sqrt (1 - (rivuletSlope θR θA B0 ξ) ^ 2))| ≤
        (ε / 2) * |1 / 2 - (-1 / 2 : ℝ)| := by
      have h0 : ‖∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
          (rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2) -
           rivuletSlope θR θA B0 ξ / Real.sqrt (1 - (rivuletSlope θR θA B0 ξ) ^ 2))‖ ≤
          (ε / 2) * |1 / 2 - (-1 / 2 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun ξ hξ => ?_)
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
        have hξ' : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨le_of_lt hξ.1, hξ.2⟩
        have hd_pair : dist (B, ξ) (B0, ξ) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hval := hδ (B, ξ) ⟨hB_mem, hξ'⟩ (B0, ξ) ⟨hB0_mem, hξ'⟩ hd_pair
        rw [Real.dist_eq] at hval
        exact le_of_lt (by rwa [Real.norm_eq_abs])
      rwa [Real.norm_eq_abs] at h0
    have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hnorm
    linarith
  · intro B1 hB1 B2 hB2 hlt
    have hcont_f : ∀ B' ∈ Set.Ico 0 Bmax,
        ContinuousOn
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      intro B' hB'
      obtain ⟨Mu, hMu, hbd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB'.1 hB'.2
      have hsc : Continuous (rivuletSlope θR θA B') :=
        hslope_joint_cont.comp (continuous_const.prodMk continuous_id)
      refine ContinuousOn.div hsc.continuousOn
        (Real.continuous_sqrt.comp (continuous_const.sub (hsc.pow 2))).continuousOn ?_
      intro ξ hξ
      have ⟨hlo, hhi⟩ := hbd ξ hξ
      exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
    obtain ⟨M1, hM1, hbd1⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB1.1 hB1.2
    obtain ⟨M2, hM2, hbd2⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB2.1 hB2.2
    have hle_pt : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        rivuletSlope θR θA B1 ξ / Real.sqrt (1 - (rivuletSlope θR θA B1 ξ) ^ 2) ≤
        rivuletSlope θR θA B2 ξ / Real.sqrt (1 - (rivuletSlope θR θA B2 ξ) ^ 2) := by
      intro ξ hξ
      have h1 := hbd1 ξ hξ
      have h2 := hbd2 ξ hξ
      have hq : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      rcases eq_or_lt_of_le hq with hq0 | hqpos
      · have heq : rivuletSlope θR θA B1 ξ = rivuletSlope θR θA B2 ξ := by
          unfold rivuletSlope
          rw [← hq0]
          ring
        rw [heq]
      · have hult : rivuletSlope θR θA B1 ξ < rivuletSlope θR θA B2 ξ := by
          simp only [rivuletSlope]; nlinarith
        exact le_of_lt (slope_div_sqrt_strictMono (by linarith) hult (by linarith))
    have hlt_0 : rivuletSlope θR θA B1 0 / Real.sqrt (1 - (rivuletSlope θR θA B1 0) ^ 2) <
        rivuletSlope θR θA B2 0 / Real.sqrt (1 - (rivuletSlope θR θA B2 0) ^ 2) := by
      have h1 := hbd1 0 ⟨by norm_num, by norm_num⟩
      have h2 := hbd2 0 ⟨by norm_num, by norm_num⟩
      have hult : rivuletSlope θR θA B1 0 < rivuletSlope θR θA B2 0 := by
        simp only [rivuletSlope]; linarith
      exact slope_div_sqrt_strictMono (by linarith) hult (by linarith)
    unfold rivuletClosureIntegral
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (hcont_f B1 hB1) (hcont_f B2 hB2)
      (fun ξ hξ => hle_pt ξ ⟨le_of_lt hξ.1, hξ.2⟩)
      ⟨0, ⟨by norm_num, by norm_num⟩, hlt_0⟩

/-- Step 6a: split-integral lower bound for `rivuletClosureIntegral` with opaque parameters
    `δ, r, C_log, K_need, B_hi` (avoiding nested `let` unfolding in `intervalIntegral`). -/
lemma rivulet_spike_lower_bound {θR θA ξStar δ r C_log K_need B_hi : ℝ}
    (hcA_pos : 0 < Real.cos θA) (hsA_pos : 0 < Real.sin θA)
    (hδ_pos : 0 < δ) (hr_pos : 0 < r) (hC_pos : 0 < C_log)
    (ha_le : (-1 / 2 : ℝ) ≤ ξStar + r) (hb_le : ξStar + r ≤ ξStar + δ)
    (hc_le : ξStar + δ ≤ (1 / 2 : ℝ))
    (hlog_eq : Real.log (δ / r) = K_need)
    (hCK : C_log * K_need = Real.sin θA / Real.cos θA + 1 + C_log)
    (hg_cont : ContinuousOn
      (fun ξ => rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
    (hg_lo : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -(Real.sin θA / Real.cos θA) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
    (hg_spike : ∀ ξ ∈ Set.Icc (ξStar + r) (ξStar + δ),
      C_log / (ξ - ξStar) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)) :
    0 < rivuletClosureIntegral θR θA B_hi := by
  let g_hi : ℝ → ℝ := fun ξ =>
    rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)
  have hint_sub : ∀ p q : ℝ, (-1 / 2 : ℝ) ≤ p → p ≤ q → q ≤ (1 / 2 : ℝ) →
      IntervalIntegrable g_hi volume p q := by
    intro p q hp hpq hq
    refine (hg_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hpq]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsplit : rivuletClosureIntegral θR θA B_hi =
      (∫ ξ in (-1 / 2 : ℝ)..(ξStar + r), g_hi ξ) +
      (∫ ξ in (ξStar + r)..(ξStar + δ), g_hi ξ) +
      (∫ ξ in (ξStar + δ)..(1 / 2 : ℝ), g_hi ξ) := by
    unfold rivuletClosureIntegral
    change (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), g_hi ξ) = _
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub _ _ le_rfl (by linarith) hc_le)
      (hint_sub _ _ (by linarith) hc_le le_rfl)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub _ _ le_rfl ha_le (by linarith))
      (hint_sub _ _ ha_le hb_le hc_le)
    linarith
  have h1_lo : -(Real.sin θA / Real.cos θA) * (ξStar + r - (-1 / 2)) ≤
      ∫ ξ in (-1 / 2 : ℝ)..(ξStar + r), g_hi ξ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha_le
      intervalIntegrable_const (hint_sub _ _ le_rfl ha_le (by linarith))
      (fun ξ hξ => hg_lo ξ ⟨hξ.1, by linarith [hξ.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h3_lo : -(Real.sin θA / Real.cos θA) * (1 / 2 - (ξStar + δ)) ≤
      ∫ ξ in (ξStar + δ)..(1 / 2 : ℝ), g_hi ξ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hc_le
      intervalIntegrable_const (hint_sub _ _ (by linarith) hc_le le_rfl)
      (fun ξ hξ => hg_lo ξ ⟨by linarith [hξ.1], hξ.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h2_lo : C_log * K_need ≤ ∫ ξ in (ξStar + r)..(ξStar + δ), g_hi ξ := by
    have hcontL : ContinuousOn (fun ξ => C_log / (ξ - ξStar)) (Set.uIcc (ξStar + r) (ξStar + δ)) := by
      rw [Set.uIcc_of_le hb_le]
      refine ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn ?_
      intro ξ hξ; exact ne_of_gt (by linarith [hξ.1])
    have hlog_int : (∫ ξ in (ξStar + r)..(ξStar + δ), C_log / (ξ - ξStar)) = C_log * K_need := by
      let FL : ℝ → ℝ := fun ξ => C_log * Real.log (ξ - ξStar)
      have hderivL : ∀ ξ ∈ Set.uIcc (ξStar + r) (ξStar + δ),
          HasDerivAt FL (C_log / (ξ - ξStar)) ξ := by
        intro ξ hξ
        rw [Set.uIcc_of_le hb_le] at hξ
        have hpos : ξ - ξStar ≠ 0 := ne_of_gt (by linarith [hξ.1])
        have h1 : HasDerivAt (fun t => t - ξStar) 1 ξ := (hasDerivAt_id ξ).sub_const ξStar
        have h2 := (h1.log hpos).const_mul C_log
        have hval : C_log * (1 / (ξ - ξStar)) = C_log / (ξ - ξStar) := by ring
        rwa [hval] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivL hcontL.intervalIntegrable]
      simp only [FL, add_sub_cancel_left]
      rw [← mul_sub, ← Real.log_div (ne_of_gt hδ_pos) (ne_of_gt hr_pos), hlog_eq]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hb_le
      hcontL.intervalIntegrable (hint_sub _ _ ha_le hb_le hc_le) hg_spike
    linarith
  have htan_pos : 0 < Real.sin θA / Real.cos θA := div_pos hsA_pos hcA_pos
  have hlen_le1 : (ξStar + r - (-1 / 2)) + (1 / 2 - (ξStar + δ)) ≤ 1 := by linarith
  nlinarith

/-- Step 6 for Theorem 5C rivulet: `I(B_hi) > 0` for `B_hi < B_max` sufficiently close to `B_max`. -/
lemma rivuletClosureIntegral_exists_pos {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    ∃ B_hi ∈ Set.Ioo (0 : ℝ) (rivuletBMax θR θA), 0 < rivuletClosureIntegral θR θA B_hi := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, _hcR, hcA_pos, _hc, hBmax_gt, hξ_mem, hu_Bmax_form⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  set ξStar := -(Real.sin θR + Real.sin θA) / Bmax
  have hBmax_pos : 0 < Bmax := by linarith
  have hslope_joint_cont : Continuous (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_snd)).sub
      (continuous_const.mul (continuous_const.add continuous_snd))).add
      ((continuous_fst.div_const 2).mul (continuous_const.sub (continuous_snd.pow 2)))
  set δ := min (1 / 4 : ℝ) (1 / (2 * Real.sqrt Bmax)) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sq : (Bmax / 2) * δ ^ 2 ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (2 * Real.sqrt Bmax) := min_le_right _ _
    have h2 : δ ^ 2 ≤ (1 / (2 * Real.sqrt Bmax)) ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) h1 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hBmax_pos)] at h2
    have h3 : (Bmax / 2) * (1 / (4 * Bmax)) = 1 / 8 := by field_simp; ring
    nlinarith
  have hsub_Icc : Set.Icc ξStar (ξStar + δ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ hξ
    exact ⟨by linarith [hξ_mem.1, hξ.1], by linarith [hξ_mem.2, hξ.2, hδ_le_quarter]⟩
  set C_log := 1 / (2 * Real.sqrt (2 * Bmax)) with hC_def
  have hC_pos : 0 < C_log := by positivity
  set K_need := (Real.sin θA / Real.cos θA + 1) / C_log + 1 with hK_def
  set r := δ * Real.exp (-K_need) with hr_def
  have hK_pos : 0 < K_need := by positivity
  have hr_pos : 0 < r := mul_pos hδ_pos (Real.exp_pos _)
  have hr_lt_δ : r < δ := by
    have hexp : Real.exp (-K_need) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hlog_eq : Real.log (δ / r) = K_need := by
    have : δ / r = Real.exp K_need := by
      rw [hr_def, Real.exp_neg]
      have hδne : δ ≠ 0 := ne_of_gt hδ_pos
      field_simp
    rw [this, Real.log_exp]
  set gap := min (Bmax / 2) (min 1 (4 * Bmax * r ^ 2)) with hgap_def
  have hgap_pos : 0 < gap := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  set B_hi := Bmax - gap with hBhi_def
  have hBhi_pos : 0 < B_hi := by
    have : gap ≤ Bmax / 2 := min_le_left _ _
    linarith
  have hBhi_lt : B_hi < Bmax := by linarith
  have hgap_1 : (Bmax - B_hi) / 8 ≤ 1 / 8 := by
    have : gap ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hgap_r : (Bmax - B_hi) / 8 ≤ (Bmax / 2) * r ^ 2 := by
    have : gap ≤ 4 * Bmax * r ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨Mhi, hMhi, hbd_hi⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf (le_of_lt hBhi_pos) hBhi_lt
  have hg_cont : ContinuousOn
      (fun ξ => rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have hsc : Continuous (rivuletSlope θR θA B_hi) :=
      hslope_joint_cont.comp (continuous_const.prodMk continuous_id)
    refine ContinuousOn.div hsc.continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub (hsc.pow 2))).continuousOn ?_
    intro ξ hξ
    have ⟨hlo, hhi⟩ := hbd_hi ξ hξ
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  have hg_lo : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -(Real.sin θA / Real.cos θA) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
    intro ξ hξ
    have ⟨hlo, hhi⟩ := hbd_hi ξ hξ
    have hcos_eq : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
      have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θA]
      rw [this, Real.sqrt_sq (le_of_lt hcA_pos)]
    have hneg_eq : -(Real.sin θA / Real.cos θA) =
        (-Real.sin θA) / Real.sqrt (1 - (-Real.sin θA) ^ 2) := by
      rw [hcos_eq]; ring
    rw [hneg_eq]
    rcases eq_or_lt_of_le hlo with heq | hlt
    · simp [← heq]
    · exact le_of_lt (slope_div_sqrt_strictMono (by linarith) hlt (by linarith))
  have hg_spike : ∀ ξ ∈ Set.Icc (ξStar + r) (ξStar + δ),
      C_log / (ξ - ξStar) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
    intro ξ hξ
    have hξ_Icc : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hsub_Icc ⟨by linarith [hξ.1], hξ.2⟩
    have hdx_pos : 0 < ξ - ξStar := by linarith [hξ.1]
    have hdx_le_δ : ξ - ξStar ≤ δ := by linarith [hξ.2]
    have hdx_ge_r : r ≤ ξ - ξStar := by linarith [hξ.1]
    have hdiff : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B_hi ξ ≤ (Bmax - B_hi) / 8 := by
      have h1 : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B_hi ξ =
          ((Bmax - B_hi) / 2) * (1 / 4 - ξ ^ 2) := by simp [rivuletSlope]; ring
      have h2 : 1 / 4 - ξ ^ 2 ≤ 1 / 4 := by nlinarith only [sq_nonneg ξ]
      have h3 : ((Bmax - B_hi) / 2) * (1 / 4 - ξ ^ 2) ≤ ((Bmax - B_hi) / 2) * (1 / 4) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hBhi_lt])
      linarith only [h1, h3]
    have hu_ge_half : (1 / 2 : ℝ) ≤ rivuletSlope θR θA B_hi ξ := by
      have hdiff' := hdiff
      rw [hu_Bmax_form ξ] at hdiff'
      have hsq_le : (ξ - ξStar) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (le_of_lt hdx_pos) hdx_le_δ 2
      have h3 : (Bmax / 2) * (ξ - ξStar) ^ 2 ≤ (Bmax / 2) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith only [hBmax_pos])
      linarith only [hdiff', h3, hδ_sq, hgap_1]
    have h1_sub_u : 1 - rivuletSlope θR θA B_hi ξ ≤ Bmax * (ξ - ξStar) ^ 2 := by
      have hdiff' := hdiff
      rw [hu_Bmax_form ξ] at hdiff'
      have hr_sq : r ^ 2 ≤ (ξ - ξStar) ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hdx_ge_r 2
      have h3 : (Bmax / 2) * r ^ 2 ≤ (Bmax / 2) * (ξ - ξStar) ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (by linarith only [hBmax_pos])
      linarith only [hdiff', h3, hgap_r]
    have h1_sub_u2 : 1 - (rivuletSlope θR θA B_hi ξ) ^ 2 ≤ 2 * Bmax * (ξ - ξStar) ^ 2 := by
      have hhi := (hbd_hi ξ hξ_Icc).2
      have h1u_pos : 0 ≤ 1 - rivuletSlope θR θA B_hi ξ := by linarith only [hhi, hMhi]
      have hplus : 1 + rivuletSlope θR θA B_hi ξ ≤ 2 := by linarith only [hhi, hMhi]
      have hprod := mul_le_mul hplus h1_sub_u h1u_pos (by norm_num : (0 : ℝ) ≤ 2)
      have hfact : (1 + rivuletSlope θR θA B_hi ξ) * (1 - rivuletSlope θR θA B_hi ξ) =
          1 - (rivuletSlope θR θA B_hi ξ) ^ 2 := by ring
      linarith only [hprod, hfact]
    have hrt_le : Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) ≤
        Real.sqrt (2 * Bmax) * (ξ - ξStar) := by
      calc Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)
          ≤ Real.sqrt (2 * Bmax * (ξ - ξStar) ^ 2) := Real.sqrt_le_sqrt h1_sub_u2
        _ = Real.sqrt (2 * Bmax) * Real.sqrt ((ξ - ξStar) ^ 2) :=
            Real.sqrt_mul (by linarith only [hBmax_pos]) _
        _ = Real.sqrt (2 * Bmax) * (ξ - ξStar) := by rw [Real.sqrt_sq (le_of_lt hdx_pos)]
    have hrt_pos : 0 < Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
      have hhi := (hbd_hi ξ hξ_Icc).2
      exact Real.sqrt_pos.mpr (by nlinarith only [hu_ge_half, hhi, hMhi])
    have hstep1 : (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar)) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
      calc (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar))
          ≤ (1 / 2 : ℝ) / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hrt_pos hrt_le
        _ ≤ rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) :=
            div_le_div_of_nonneg_right hu_ge_half (le_of_lt hrt_pos)
    have hstep0 : C_log / (ξ - ξStar) = (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar)) := by
      rw [hC_def]
      have hrtne : Real.sqrt (2 * Bmax) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hdxne : ξ - ξStar ≠ 0 := ne_of_gt hdx_pos
      field_simp
    linarith
  have hCK : C_log * K_need = Real.sin θA / Real.cos θA + 1 + C_log := by
    rw [hK_def]
    have hCne : C_log ≠ 0 := ne_of_gt hC_pos
    field_simp
  refine ⟨B_hi, ⟨hBhi_pos, hBhi_lt⟩, ?_⟩
  exact rivulet_spike_lower_bound hcA_pos hsA_pos hδ_pos hr_pos hC_pos
    (by linarith [hξ_mem.1]) (by linarith) (by linarith [hξ_mem.2, hδ_le_quarter])
    hlog_eq hCK hg_cont hg_lo hg_spike

/-- **Theorem 5C (Constructed 2D Narrow-Stripe Rivulet Graph Equilibrium `ζ(ξ)`):**
    At the unique critical dimensionless body force `B_* ∈ (0, B_max)` solving `I(B_*) = 0` for
    `0 < θ_R < θ_A < π/2`, the explicit graph profile
    `ζ(ξ) = rivuletProfile θ_R θ_A B_* ξ = ∫_{-1/2}^ξ u_{B_*}(s) / √(1 - u_{B_*}(s)²) ds`
    is a classical 2D Young--Laplace equilibrium on `[-1/2, 1/2]`:
    (1) boundary heights `ζ(-1/2) = 0` and `ζ(1/2) = 0`,
    (2) slope `ζ'(ξ) = u_{B_*}(ξ) / √(1 - u_{B_*}(ξ)²)` with exact contact-angle BCs
        `ζ'(-1/2) = tan θ_R` and `ζ'(1/2) = -tan θ_A`,
    (3) exact Young--Laplace curvature ODE `-(ζ'(ξ) / √(1 + ζ'(ξ)²))' = (sin θ_R + sin θ_A) + B_* ξ`,
    (4) strict interior positivity `0 < ζ(ξ)` for every `ξ ∈ (-1/2, 1/2)`,
    (5) exact dimensionless cross-sectional area `∫_{-1/2}^{1/2} ζ(ξ) dξ = (cos θ_R - cos θ_A) / B_* > 0`,
    (6) `Filter.Tendsto` divergence `B_* / a² → +∞` and fixed-volume
        `(cos θ_R - cos θ_A) V^(2/3) / (Ã_* a²) → +∞` as `a → 0⁺`. -/
theorem theorem_5C_narrow_stripe_rivulet_profile {θR θA BStar : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2)
    (hB_pos : 0 < BStar) (hB_lt : BStar < rivuletBMax θR θA)
    (hI_zero : rivuletClosureIntegral θR θA BStar = 0) :
    let ζ := rivuletProfile θR θA BStar
    let ζ' := fun ξ => rivuletSlope θR θA BStar ξ / Real.sqrt (1 - (rivuletSlope θR θA BStar ξ) ^ 2)
    ζ (-1 / 2) = 0 ∧
      ζ (1 / 2) = 0 ∧
      (∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt ζ (ζ' ξ) ξ) ∧
      ζ' (-1 / 2) = Real.tan θR ∧
      ζ' (1 / 2) = -Real.tan θA ∧
      (∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s => -(ζ' s / Real.sqrt (1 + (ζ' s) ^ 2)))
          ((Real.sin θR + Real.sin θA) + BStar * ξ) ξ) ∧
      (∀ ξ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < ζ ξ) ∧
      (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ζ ξ) = (Real.cos θR - Real.cos θA) / BStar ∧
      0 < (Real.cos θR - Real.cos θA) / BStar ∧
      Filter.Tendsto (fun a : ℝ => BStar / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      (∀ V : ℝ, 0 < V →
        Filter.Tendsto
          (fun a : ℝ => (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
            (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) := by
  intro ζ ζ'
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, hcR_pos, hcA_pos, hcA_lt_cR, _hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  obtain ⟨Mu, hMu_lt1, hMu_bd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB_pos.le hB_lt
  have h1mu2_pos : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      0 < 1 - (rivuletSlope θR θA BStar ξ) ^ 2 := by
    intro ξ hξ
    have ⟨hlo, hhi⟩ := hMu_bd ξ hξ
    nlinarith
  have hu_cont : Continuous (rivuletSlope θR θA BStar) := by
    unfold rivuletSlope; fun_prop
  have hζ'_cont : ContinuousOn ζ' (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.div hu_cont.continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))).continuousOn ?_
    intro ξ hξ
    exact ne_of_gt (Real.sqrt_pos.mpr (h1mu2_pos ξ hξ))
  have hζ'_int : ∀ a b : ℝ, a ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → b ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      IntervalIntegrable ζ' volume a b := by
    intro a b ha hb
    refine (hζ'_cont.mono ?_).intervalIntegrable
    exact Set.uIcc_subset_Icc ha hb
  have hζ_left : ζ (-1 / 2) = 0 := by simp [ζ, rivuletProfile]
  have hζ_right : ζ (1 / 2) = 0 := hI_zero
  -- Continuous extension of `ζ'` so `HasDerivAt` holds at all `ξ ∈ [-1/2, 1/2]`:
  have h1mu2_open : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∀ᶠ s in nhds ξ, 0 < 1 - (rivuletSlope θR θA BStar s) ^ 2 := by
    intro ξ hξ
    exact (isOpen_lt continuous_const (continuous_const.sub (hu_cont.pow 2))).mem_nhds (h1mu2_pos ξ hξ)
  have hζ_deriv : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt ζ (ζ' ξ) ξ := by
    intro ξ hξ
    have hopen : IsOpen {s : ℝ | 0 < 1 - (rivuletSlope θR θA BStar s) ^ 2} :=
      isOpen_lt continuous_const (continuous_const.sub (hu_cont.pow 2))
    have hcont_open : ContinuousOn ζ' {s : ℝ | 0 < 1 - (rivuletSlope θR θA BStar s) ^ 2} := by
      refine ContinuousOn.div hu_cont.continuousOn
        (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))).continuousOn ?_
      intro s hs
      exact ne_of_gt (Real.sqrt_pos.mpr hs)
    have hcont_at : ContinuousAt ζ' ξ := hcont_open.continuousAt (hopen.mem_nhds (h1mu2_pos ξ hξ))
    have hζ'_meas : Measurable ζ' :=
      hu_cont.measurable.div (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))).measurable
    have hsm : StronglyMeasurableAtFilter ζ' (nhds ξ) volume :=
      hζ'_meas.stronglyMeasurable.stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right (hζ'_int (-1 / 2) ξ ⟨le_rfl, by norm_num⟩ hξ)
      hsm hcont_at
  have hbc_left : ζ' (-1 / 2) = Real.tan θR := by
    have huL : rivuletSlope θR θA BStar (-1 / 2) = Real.sin θR := by simp [rivuletSlope]; ring
    have hsq : Real.sqrt (1 - (Real.sin θR) ^ 2) = Real.cos θR := by
      have : 1 - (Real.sin θR) ^ 2 = (Real.cos θR) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θR]
      rw [this, Real.sqrt_sq hcR_pos.le]
    simp only [ζ', huL, hsq, Real.tan_eq_sin_div_cos]
  have hbc_right : ζ' (1 / 2) = -Real.tan θA := by
    have huR : rivuletSlope θR θA BStar (1 / 2) = -Real.sin θA := by simp [rivuletSlope]; ring
    have hsq : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
      have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θA]
      rw [this, Real.sqrt_sq hcA_pos.le]
    simp only [ζ', huR, hsq, Real.tan_eq_sin_div_cos, neg_div]
  have hYL_ode : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun s => -(ζ' s / Real.sqrt (1 + (ζ' s) ^ 2)))
        ((Real.sin θR + Real.sin θA) + BStar * ξ) ξ := by
    intro ξ hξ
    have hev : (fun s => -(ζ' s / Real.sqrt (1 + (ζ' s) ^ 2))) =ᶠ[nhds ξ]
        fun s => -rivuletSlope θR θA BStar s := by
      filter_upwards [h1mu2_open ξ hξ] with s hs
      set u := rivuletSlope θR θA BStar s
      have hrt : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hs
      have h1z : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = 1 / (1 - u ^ 2) := by
        rw [div_pow, Real.sq_sqrt hs.le]; field_simp [hs.ne']; ring
      have hrt2 : Real.sqrt (1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2) = 1 / Real.sqrt (1 - u ^ 2) := by
        rw [h1z, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      show -(u / Real.sqrt (1 - u ^ 2) / Real.sqrt (1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2)) = -u
      rw [hrt2]; field_simp [hrt.ne']
    have hu_deriv : HasDerivAt (fun s => -rivuletSlope θR θA BStar s)
        ((Real.sin θR + Real.sin θA) + BStar * ξ) ξ := by
      have h1 := ((hasDerivAt_id ξ).const_mul (Real.sin θR + Real.sin θA)).add
        ((hasDerivAt_pow 2 ξ).const_mul (BStar / 2))
      have h2 := (hasDerivAt_const ξ (-(Real.sin θR / 2 - Real.sin θA / 2 + BStar / 8))).add h1
      convert h2 using 1
      · ext s; show -rivuletSlope θR θA BStar s = _
        simp only [Pi.add_apply, id_eq]; unfold rivuletSlope; ring
      · simp only [Nat.cast_ofNat]; ring
    exact hu_deriv.congr_of_eventuallyEq hev
  -- Strict interior positivity `0 < ζ(ξ)` on `(-1/2, 1/2)` via unique root of strictly concave `u_{B_*}`:
  have hu_strictAnti_deriv : ∀ x y : ℝ, x < y →
      -((Real.sin θR + Real.sin θA) + BStar * y) < -((Real.sin θR + Real.sin θA) + BStar * x) := by
    intro x y hxy; nlinarith
  have hζ_pos : ∀ ξ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < ζ ξ := by
    intro ξ hξ
    -- Since `u_{B_*}(-1/2) = sin θ_R > 0`, `u_{B_*}(1/2) = -sin θ_A < 0`, and `u_{B_*}` is strictly
    -- concave (`u'' = -B_* < 0`), either `u_{B_*}(ξ) ≥ 0` (so `u > 0` on `[-1/2, ξ)` -> `ζ(ξ) > 0`)
    -- or `u_{B_*}(ξ) < 0` (so `u < 0` on `[ξ, 1/2]` -> `0 = ζ(1/2) < ζ(ξ)`).
    have hconc : ∀ a b t : ℝ, 0 < t → t < 1 → a < b →
        (1 - t) * rivuletSlope θR θA BStar a + t * rivuletSlope θR θA BStar b <
          rivuletSlope θR θA BStar ((1 - t) * a + t * b) := by
      intro a b t ht0 ht1 hab
      unfold rivuletSlope
      have hdiff :
          (Real.sin θR * (1 / 2 - ((1 - t) * a + t * b)) - Real.sin θA * (1 / 2 + ((1 - t) * a + t * b)) +
            BStar / 2 * (1 / 4 - ((1 - t) * a + t * b) ^ 2)) -
          ((1 - t) * (Real.sin θR * (1 / 2 - a) - Real.sin θA * (1 / 2 + a) + BStar / 2 * (1 / 4 - a ^ 2)) +
            t * (Real.sin θR * (1 / 2 - b) - Real.sin θA * (1 / 2 + b) + BStar / 2 * (1 / 4 - b ^ 2))) =
          (BStar / 2) * t * (1 - t) * (b - a) ^ 2 := by ring
      have hpos : 0 < (BStar / 2) * t * (1 - t) * (b - a) ^ 2 := by
        have hba : 0 < b - a := by linarith
        positivity
      linarith
    have huL : rivuletSlope θR θA BStar (-1 / 2) = Real.sin θR := by simp [rivuletSlope]; ring
    have huR : rivuletSlope θR θA BStar (1 / 2) = -Real.sin θA := by simp [rivuletSlope]; ring
    by_cases hsign : 0 ≤ rivuletSlope θR θA BStar ξ
    · -- Every `s ∈ (-1/2, ξ)` has `u(s) > 0`, hence `ζ'(s) > 0`, so `ζ(ξ) = ∫_{-1/2}^ξ ζ' > 0`!
      have hpos_on : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) ξ, 0 < ζ' s := by
        intro s hs
        set t := (s - (-1 / 2)) / (ξ - (-1 / 2))
        have hden : 0 < ξ - (-1 / 2) := by linarith [hξ.1]
        have ht0 : 0 < t := div_pos (by linarith [hs.1]) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith [hs.2])
        have hs_eq : (1 - t) * (-1 / 2 : ℝ) + t * ξ = s := by
          have h1 : (1 - t) * (-1 / 2 : ℝ) + t * ξ = -1 / 2 + t * (ξ - (-1 / 2)) := by ring
          rw [h1]; simp only [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
        have hu_gt := hconc (-1 / 2) ξ t ht0 ht1 hξ.1
        rw [hs_eq, huL] at hu_gt
        have hu_pos : 0 < rivuletSlope θR θA BStar s := by nlinarith
        exact div_pos hu_pos (Real.sqrt_pos.mpr (h1mu2_pos s ⟨hs.1.le, by linarith [hs.2, hξ.2]⟩))
      have hge_on : ∀ s ∈ Set.Ioc (-1 / 2 : ℝ) ξ, 0 ≤ ζ' s := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact div_nonneg hsign (Real.sqrt_nonneg _)
        · exact (hpos_on s ⟨hs.1, hlt⟩).le
      have hmid_pos : 0 < ζ' ((-1 / 2 + ξ) / 2) :=
        hpos_on _ ⟨by linarith [hξ.1], by linarith [hξ.1]⟩
      have h0_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hξ.1 continuousOn_const
        (hζ'_cont.mono (fun s hs => ⟨hs.1, by linarith [hs.2, hξ.2]⟩))
        hge_on ⟨(-1 / 2 + ξ) / 2, ⟨by linarith [hξ.1], by linarith [hξ.1]⟩, hmid_pos⟩
      simpa [ζ, rivuletProfile] using h0_lt
    · -- `u(ξ) < 0`: then every `s ∈ (ξ, 1/2)` has `u(s) < 0`, so `0 = ζ(1/2) = ζ(ξ) + ∫_ξ^{1/2} ζ' < ζ(ξ)`!
      push Not at hsign
      have hneg_on : ∀ s ∈ Set.Ioo ξ (1 / 2 : ℝ), ζ' s < 0 := by
        intro s hs
        -- Wait: `u(s) < 0` on `(ξ, 1/2)` because `u` is concave and `u(-1/2) > 0 > u(ξ)`!
        set t := (ξ - (-1 / 2)) / (s - (-1 / 2))
        have hden : 0 < s - (-1 / 2) := by linarith [hξ.1, hs.1]
        have ht0 : 0 < t := div_pos (by linarith [hξ.1]) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith [hs.1])
        have hξ_eq : (1 - t) * (-1 / 2 : ℝ) + t * s = ξ := by
          have h1 : (1 - t) * (-1 / 2 : ℝ) + t * s = -1 / 2 + t * (s - (-1 / 2)) := by ring
          rw [h1]; simp only [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
        have hu_gt := hconc (-1 / 2) s t ht0 ht1 (by linarith [hξ.1, hs.1])
        rw [hξ_eq, huL] at hu_gt
        have hu_neg : rivuletSlope θR θA BStar s < 0 := by nlinarith
        exact div_neg_of_neg_of_pos hu_neg
          (Real.sqrt_pos.mpr (h1mu2_pos s ⟨by linarith [hξ.1, hs.1], hs.2.le⟩))
      have hle_on : ∀ s ∈ Set.Ioc ξ (1 / 2 : ℝ), ζ' s ≤ 0 := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hbc_right]; exact neg_nonpos.mpr (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
            (by linarith) hθAhalf.le)
        · exact (hneg_on s ⟨hs.1, hlt⟩).le
      have hmid_neg : ζ' ((ξ + 1 / 2) / 2) < 0 :=
        hneg_on _ ⟨by linarith [hξ.2], by linarith [hξ.2]⟩
      have hlt0 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hξ.2 (hζ'_cont.mono (fun s hs => ⟨by linarith [hξ.1, hs.1], hs.2⟩))
        continuousOn_const hle_on
        ⟨(ξ + 1 / 2) / 2, ⟨by linarith [hξ.2], by linarith [hξ.2]⟩, hmid_neg⟩
      simp only [intervalIntegral.integral_zero] at hlt0
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hζ'_int (-1 / 2) ξ ⟨le_rfl, by norm_num⟩ ⟨hξ.1.le, hξ.2.le⟩)
        (hζ'_int ξ (1 / 2) ⟨hξ.1.le, hξ.2.le⟩ ⟨by norm_num, le_rfl⟩)
      change ζ ξ + ∫ s in ξ..(1 / 2 : ℝ), ζ' s = ζ (1 / 2) at hsplit
      rw [hζ_right] at hsplit
      linarith
  -- Exact dimensionless area via explicit antiderivative `F(ξ) = ((s/B_*) + ξ) ζ(ξ) - √(1 - u²)/B_*`:
  have harea : (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ζ ξ) = (Real.cos θR - Real.cos θA) / BStar := by
    set s := Real.sin θR + Real.sin θA
    let F : ℝ → ℝ := fun ξ =>
      (s / BStar + ξ) * ζ ξ - Real.sqrt (1 - (rivuletSlope θR θA BStar ξ) ^ 2) / BStar
    have hF_deriv : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (ζ ξ) ξ := by
      intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
      have hpos := h1mu2_pos ξ hξ
      have h1 : HasDerivAt (fun t => s / BStar + t) 1 ξ := by
        have h := (hasDerivAt_const ξ (s / BStar)).add (hasDerivAt_id ξ)
        convert h using 1
        · ext t; rfl
        · ring
      have hprod := h1.mul (hζ_deriv ξ hξ)
      have hu' : HasDerivAt (rivuletSlope θR θA BStar) (-(s + BStar * ξ)) ξ := by
        have ha := ((hasDerivAt_id ξ).const_mul s).add ((hasDerivAt_pow 2 ξ).const_mul (BStar / 2))
        have hb := (hasDerivAt_const ξ (Real.sin θR / 2 - Real.sin θA / 2 + BStar / 8)).sub ha
        convert hb using 1
        · ext t; show rivuletSlope θR θA BStar t = _
          simp only [Pi.sub_apply, Pi.add_apply, id_eq]; unfold rivuletSlope; simp only [s]; ring
        · simp only [Nat.cast_ofNat]; ring
      have h1sub : HasDerivAt (fun t => 1 - (rivuletSlope θR θA BStar t) ^ 2)
          (2 * rivuletSlope θR θA BStar ξ * (s + BStar * ξ)) ξ := by
        have hsq := hu'.pow 2
        have hsub := (hasDerivAt_const ξ (1 : ℝ)).sub hsq
        convert hsub using 1; ring
      have hrt := (h1sub.sqrt hpos.ne').div_const BStar
      have hcomb := hprod.sub hrt
      convert hcomb using 1
      have hBne : BStar ≠ 0 := hB_pos.ne'
      have hrtne : Real.sqrt (1 - (rivuletSlope θR θA BStar ξ) ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hpos)
      simp only [ζ']; field_simp [hBne, hrtne]; ring
    have hζ_cont : ContinuousOn ζ (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
      exact (hζ_deriv ξ hξ).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hζ_cont.intervalIntegrable]
    have huL : rivuletSlope θR θA BStar (-1 / 2) = Real.sin θR := by simp [rivuletSlope]; ring
    have huR : rivuletSlope θR θA BStar (1 / 2) = -Real.sin θA := by simp [rivuletSlope]; ring
    have hsqR : Real.sqrt (1 - (Real.sin θR) ^ 2) = Real.cos θR := by
      have : 1 - (Real.sin θR) ^ 2 = (Real.cos θR) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θR]
      rw [this, Real.sqrt_sq hcR_pos.le]
    have hsqA : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
      have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θA]
      rw [this, Real.sqrt_sq hcA_pos.le]
    simp only [F, hζ_left, hζ_right, mul_zero, zero_sub, huL, huR, hsqR, hsqA]
    ring
  have harea_pos : 0 < (Real.cos θR - Real.cos θA) / BStar := div_pos (by linarith) hB_pos
  have htend1 : Filter.Tendsto (fun a : ℝ => BStar / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    set δ := Real.sqrt (BStar / (max M 1))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun a ha hpos => ?_⟩
    have ha_pos : 0 < a := hpos
    have ha_lt : a < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos] at ha; exact ha
    have ha2_lt : a ^ 2 < BStar / (max M 1) := by
      have hsq : a ^ 2 < δ ^ 2 := pow_lt_pow_left₀ ha_lt ha_pos.le (by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]
    have h1 : M * a ^ 2 ≤ (max M 1) * a ^ 2 := mul_le_mul_of_nonneg_right (le_max_left M 1) (sq_nonneg a)
    have h2 : (max M 1) * a ^ 2 < BStar := by
      have := (lt_div_iff₀ (by positivity : 0 < max M 1)).mp ha2_lt; linarith
    linarith
  have htend2 : ∀ V : ℝ, 0 < V →
      Filter.Tendsto
        (fun a : ℝ => (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
          (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    intro V hV
    have hΔcos_ne : Real.cos θR - Real.cos θA ≠ 0 := by linarith
    have hV23 : 0 < V ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hV _
    have hcongr : (fun a : ℝ => (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
          (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun a : ℝ => V ^ ((2 : ℝ) / 3) * (BStar / a ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha_ne : a ≠ 0 := (show 0 < a from ha).ne'
      have hBne : BStar ≠ 0 := hB_pos.ne'
      field_simp [hΔcos_ne, hBne, ha_ne]
    exact (Filter.Tendsto.const_mul_atTop hV23 htend1).congr' hcongr.symm
  exact ⟨hζ_left, hζ_right, hζ_deriv, hbc_left, hbc_right, hYL_ode, hζ_pos, harea, harea_pos, htend1, htend2⟩

/-- **Theorem 5C (2D Narrow-Stripe Rivulet Escape: Existence, Uniqueness, and `Θ(a⁻²)` Divergence).**
    For every `0 < θ_R < θ_A < π/2`:
    1. `B_max > 2 (sin θ_R + sin θ_A) > 0`, and for every `B ∈ [0, B_max)` and `ξ ∈ [-1/2, 1/2]`,
       `-1 < -sin θ_A ≤ u_B(ξ) < 1`.
    2. At `B = 0`, `I(0) = (cos θ_A - cos θ_R) / (sin θ_R + sin θ_A) < 0`.
    3. `B ↦ I(B)` is continuous and strictly increasing on `[0, B_max)`, and becomes strictly
       positive near `B_max`.
    4. Hence there exists a UNIQUE `B_* ∈ (0, B_max)` with `I(B_*) = 0`, yielding positive
       dimensionless cross-section `A_* = (cos θ_R - cos θ_A) / B_* > 0`, and as stripe width
       `a → 0+`, `B_* / a²` (and fixed-volume `(cos θ_R - cos θ_A) V^(2/3) / (A_* a²)`)
       exceeds every bound `M : ℝ`. -/
theorem theorem_5C_narrow_stripe_rivulet_escape {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    let Bmax := rivuletBMax θR θA
    2 * (Real.sin θR + Real.sin θA) < Bmax ∧
      rivuletClosureIntegral θR θA 0 =
        (Real.cos θA - Real.cos θR) / (Real.sin θR + Real.sin θA) ∧
      (∃! BStar : ℝ, BStar ∈ Set.Ioo 0 Bmax ∧ rivuletClosureIntegral θR θA BStar = 0) ∧
      (∀ BStar : ℝ, 0 < BStar → ∀ V M : ℝ, 0 < V →
        ∃ a : ℝ, 0 < a ∧ M < BStar / a ^ 2 ∧
          M < (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
            (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2)) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, _hsA1, _hcR, _hcA, hcA_lt_cR, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set s := Real.sin θR + Real.sin θA
  set Bmax := rivuletBMax θR θA
  have hs_pos : 0 < s := by linarith
  have hI0 := rivuletClosureIntegral_zero hθR0 hθ hθAhalf
  have ⟨hI_cont, hI_strictMono⟩ := rivuletClosureIntegral_cont_mono hθR0 hθ hθAhalf
  have hex_pos := rivuletClosureIntegral_exists_pos hθR0 hθ hθAhalf
  have huniq : ∃! BStar : ℝ, BStar ∈ Set.Ioo 0 Bmax ∧ rivuletClosureIntegral θR θA BStar = 0 := by
    rcases hex_pos with ⟨B_hi, hBhi_mem, hI_hi_pos⟩
    have hI0_neg : rivuletClosureIntegral θR θA 0 < 0 := by
      rw [hI0]
      exact div_neg_of_neg_of_pos (by linarith) hs_pos
    have hcont_seg : ContinuousOn (rivuletClosureIntegral θR θA) (Set.Icc 0 B_hi) :=
      hI_cont.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hBhi_mem.2⟩)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (rivuletClosureIntegral θR θA 0) (rivuletClosureIntegral θR θA B_hi) :=
      ⟨le_of_lt hI0_neg, le_of_lt hI_hi_pos⟩
    obtain ⟨BStar, hBStar_Icc, hIStar⟩ :=
      intermediate_value_Icc (le_of_lt hBhi_mem.1) hcont_seg h0_mem
    have hBStar_pos : 0 < BStar := by
      refine lt_of_le_of_ne hBStar_Icc.1 ?_
      intro h0
      rw [← h0] at hIStar
      linarith
    have hBStar_lt : BStar < Bmax := lt_of_le_of_lt hBStar_Icc.2 hBhi_mem.2
    refine ⟨BStar, ⟨⟨hBStar_pos, hBStar_lt⟩, hIStar⟩, ?_⟩
    rintro B' ⟨hB'_mem, hIB'⟩
    rcases lt_trichotomy B' BStar with hlt | heq | hgt
    · have := hI_strictMono ⟨le_of_lt hB'_mem.1, hB'_mem.2⟩ ⟨le_of_lt hBStar_pos, hBStar_lt⟩ hlt
      linarith
    · exact heq
    · have := hI_strictMono ⟨le_of_lt hBStar_pos, hBStar_lt⟩ ⟨le_of_lt hB'_mem.1, hB'_mem.2⟩ hgt
      linarith
  have hdiverge : ∀ BStar : ℝ, 0 < BStar → ∀ V M : ℝ, 0 < V →
      ∃ a : ℝ, 0 < a ∧ M < BStar / a ^ 2 ∧
        M < (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
          (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2) := by
    intro BStar hBStar V M hV
    have hΔcos : 0 < Real.cos θR - Real.cos θA := by linarith
    have hV23 : 0 < V ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hV _
    let C := min BStar (BStar * V ^ ((2 : ℝ) / 3))
    have hC_pos : 0 < C := lt_min hBStar (mul_pos hBStar hV23)
    let a := Real.sqrt (C / (max M 0 + 1))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = C / (max M 0 + 1) := Real.sq_sqrt (by positivity)
    have hsimp : (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
        (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2) = BStar * V ^ ((2 : ℝ) / 3) / a ^ 2 := by
      have h1 : Real.cos θR - Real.cos θA ≠ 0 := ne_of_gt hΔcos
      have h2 : BStar ≠ 0 := ne_of_gt hBStar
      have h3 : a ≠ 0 := ne_of_gt ha_pos
      field_simp
    refine ⟨a, ha_pos, ?_, ?_⟩
    · rw [ha2]
      have hC_le : C ≤ BStar := min_le_left _ _
      have h1 : BStar / (C / (max M 0 + 1)) = (BStar / C) * (max M 0 + 1) := by field_simp
      rw [h1]
      have hrat : 1 ≤ BStar / C := (one_le_div hC_pos).mpr hC_le
      nlinarith [le_max_left M 0, le_max_right M 0]
    · rw [hsimp, ha2]
      have hC_le : C ≤ BStar * V ^ ((2 : ℝ) / 3) := min_le_right _ _
      have h1 : BStar * V ^ ((2 : ℝ) / 3) / (C / (max M 0 + 1)) =
          (BStar * V ^ ((2 : ℝ) / 3) / C) * (max M 0 + 1) := by field_simp
      rw [h1]
      have hrat : 1 ≤ BStar * V ^ ((2 : ℝ) / 3) / C := (one_le_div hC_pos).mpr hC_le
      nlinarith [le_max_left M 0, le_max_right M 0]
  exact ⟨hBmax_gt, hI0, huniq, hdiverge⟩

/-! ## Theorem 5D: Non-Asymptotic Finite-Drop Periodic Poisson-Potential Homogenization -/

/-- **Theorem 5D (Periodic Chemical Pattern Homogenization Sandwich, Eq. (32), `eq:thm5d`).**
    On a flat plate with `Y`-periodic chemical pattern `θ_Y`, cell mean
    `cos θ_CB = (1 / |Y|) ∫_Y cos θ_Y dA`, and periodic Poisson field `div w = cos θ_Y - cos θ_CB`:
    1. `F(E) - F_CB(E) = -γ ∮_{∂*W} w · n_{∂*W} ds`.
    2. `|F(E) - F_CB(E)| ≤ γ ‖w‖_∞ H¹(∂*W)`.
    3. Whenever `|W| > 0`, `|F(E) - F_CB(E)| / (γ |W|) ≤ ‖w‖_∞ H¹(∂*W) / |W|`. -/
theorem theorem_5D_periodic_homogenization (d : PeriodicHomogenizationData) :
    patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW ∧
    |patternedEnergy d - homogenizedCBEnergy d| ≤
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal ∧
    (0 < (d.μW Set.univ).toReal →
      |patternedEnergy d - homogenizedCBEnergy d| / (d.γ * (d.μW Set.univ).toReal) ≤
        d.wInf * ((d.μBdryW Set.univ).toReal / (d.μW Set.univ).toReal)) := by
  have : IsFiniteMeasure d.μW := d.hfinW
  have : IsFiniteMeasure d.μBdryW := d.hfinBdry
  have hdiff : patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ x, (d.cosθ_Y x - cassieBaxterCos d) ∂d.μW := by
    unfold patternedEnergy homogenizedCBEnergy
    rw [integral_sub d.hcos_int (integrable_const (cassieBaxterCos d))]
    have hconst : (∫ _, cassieBaxterCos d ∂d.μW) = cassieBaxterCos d * (d.μW Set.univ).toReal := by
      simp [Measure.real, mul_comm]
    rw [hconst]
    ring
  rw [show cassieBaxterCos d = (∫ y, d.cosθ_Y y ∂d.μY) / (d.μY Set.univ).toReal from rfl,
    d.h_gauss_green] at hdiff
  have hint_flux : Integrable (fun s => inner ℝ (d.wField s) (d.nOut s)) d.μBdryW := by
    refine Integrable.mono' (integrable_const d.wInf) d.hflux_meas ?_
    filter_upwards [d.hw_bound, d.hn_unit] with s hw hn
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (d.wField s) (d.nOut s)
    rw [hn, mul_one] at hcs
    exact le_trans hcs hw
  have habs_flux : |∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW| ≤
      d.wInf * (d.μBdryW Set.univ).toReal := by
    calc |∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW|
        ≤ ∫ s, |inner ℝ (d.wField s) (d.nOut s)| ∂d.μBdryW := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s => inner ℝ (d.wField s) (d.nOut s))
      _ ≤ ∫ _, d.wInf ∂d.μBdryW := by
          refine integral_mono_ae hint_flux.abs (integrable_const d.wInf) ?_
          filter_upwards [d.hw_bound, d.hn_unit] with s hw hn
          have hcs := abs_real_inner_le_norm (d.wField s) (d.nOut s)
          rw [hn, mul_one] at hcs
          exact le_trans hcs hw
      _ = d.wInf * (d.μBdryW Set.univ).toReal := by
          simp [Measure.real, mul_comm]
  have hbound : |patternedEnergy d - homogenizedCBEnergy d| ≤
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal := by
    rw [hdiff, abs_mul, abs_neg, abs_of_pos d.hγ]
    have := mul_le_mul_of_nonneg_left habs_flux (le_of_lt d.hγ)
    linarith
  refine ⟨hdiff, hbound, ?_⟩
  intro hW_pos
  have hden : 0 < d.γ * (d.μW Set.univ).toReal := mul_pos d.hγ hW_pos
  rw [div_le_iff₀ hden]
  have hrhs : d.wInf * ((d.μBdryW Set.univ).toReal / (d.μW Set.univ).toReal) *
      (d.γ * (d.μW Set.univ).toReal) = d.γ * d.wInf * (d.μBdryW Set.univ).toReal := by
    field_simp [hW_pos.ne']
  linarith

/-- **Theorem 5D (Rough-Graph Wenzel Periodic Homogenization Sandwich).**
    For a `Y`-periodic Lipschitz rough graph `z = h(x, y)` with cell-mean roughness
    `r_0 = (1 / |Y|) ∫_Y √(1 + |∇h|²) dA` and periodic Poisson field
    `div w_r = √(1 + |∇h|²) - r_0` over a bounded finite-perimeter projected domain `D`:
    1. `H²(Σ_D) - r_0 |D| = ∮_{∂*D} w_r · n_{∂*D} ds`.
    2. `|H²(Σ_D) - r_0 |D|| ≤ ‖w_r‖_∞ H¹(∂*D)`.
    3. Whenever `|D| > 0`, `|H²(Σ_D) - r_0 |D|| / |D| ≤ ‖w_r‖_∞ H¹(∂*D) / |D|`. -/
theorem theorem_5D_rough_graph_wenzel
    {μY μD μBdryD : Measure Vec2} [IsFiniteMeasure μY] [IsFiniteMeasure μD] [IsFiniteMeasure μBdryD]
    {areaDens : Vec2 → ℝ} {wrInf : ℝ} {wrField nOut : Vec2 → Vec2}
    (_hY_pos : 0 < (μY Set.univ).toReal)
    (_hwrInf : 0 ≤ wrInf)
    (harea_int : Integrable areaDens μD)
    (hflux_meas : AEStronglyMeasurable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD)
    (hwr_bound : ∀ᵐ s ∂μBdryD, ‖wrField s‖ ≤ wrInf)
    (hn_unit : ∀ᵐ s ∂μBdryD, ‖nOut s‖ = 1)
    (h_gauss_green :
      (∫ x, (areaDens x - (∫ y, areaDens y ∂μY) / (μY Set.univ).toReal) ∂μD) =
        ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD) :
    let r0 := (∫ y, areaDens y ∂μY) / (μY Set.univ).toReal
    (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD ∧
    |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| ≤
      wrInf * (μBdryD Set.univ).toReal ∧
    (0 < (μD Set.univ).toReal →
      |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| / (μD Set.univ).toReal ≤
        wrInf * ((μBdryD Set.univ).toReal / (μD Set.univ).toReal)) := by
  intro r0
  have heq : (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD := by
    rw [← h_gauss_green, integral_sub harea_int (integrable_const r0)]
    simp [Measure.real, mul_comm]
  have hint_flux : Integrable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD := by
    refine Integrable.mono' (integrable_const wrInf) hflux_meas ?_
    filter_upwards [hwr_bound, hn_unit] with s hw hn
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (wrField s) (nOut s)
    rw [hn, mul_one] at hcs
    exact le_trans hcs hw
  have hbound : |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| ≤
      wrInf * (μBdryD Set.univ).toReal := by
    rw [heq]
    calc |∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD|
        ≤ ∫ s, |inner ℝ (wrField s) (nOut s)| ∂μBdryD := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s => inner ℝ (wrField s) (nOut s))
      _ ≤ ∫ _, wrInf ∂μBdryD := by
          refine integral_mono_ae hint_flux.abs (integrable_const wrInf) ?_
          filter_upwards [hwr_bound, hn_unit] with s hw hn
          have hcs := abs_real_inner_le_norm (wrField s) (nOut s)
          rw [hn, mul_one] at hcs
          exact le_trans hcs hw
      _ = wrInf * (μBdryD Set.univ).toReal := by
          simp [Measure.real, mul_comm]
  refine ⟨heq, hbound, ?_⟩
  intro hD_pos
  rw [div_le_iff₀ hD_pos]
  have hrhs : wrInf * ((μBdryD Set.univ).toReal / (μD Set.univ).toReal) * (μD Set.univ).toReal =
      wrInf * (μBdryD Set.univ).toReal := by
    field_simp [hD_pos.ne']
  linarith

end CapillaryWetting.Bridge

end
