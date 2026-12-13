module

public import OAI.NumberTheory.DirichletL.Hecke.StripActual
public import OAI.NumberTheory.DirichletL.Hecke.Origin

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePresentation
open scoped Classical Topology
open HeckeFamily

def generator (η : Character) : O := ConcretePrimeRowBridge.idealGenerator η.modulus

instance (η : Character) : NeZero <| generator η :=
  ⟨ConcretePrimeRowBridge.idealGenerator_ne_zero η.modulus η.modulus_ne_bot⟩

section
variable (η : Character)

theorem span_generator : ⟮generator η⟯ = η.modulus :=
  ConcretePrimeRowBridge.span_idealGenerator η.modulus

def quotientEquiv : (O ⧸ ⟮generator η⟯) ≃+* (O ⧸ η.modulus) :=
  Ideal.quotEquivOfEq <| span_generator η

def principalResidue : MulChar (O ⧸ ⟮generator η⟯) ℂ :=
  CharacterTransport.pullback (quotientEquiv η) η.residue

@[simp] theorem principalResidue_mk (z : O) :
    principalResidue η (Ideal.Quotient.mk ⟮generator η⟯ z) =
      elementCoeff η z := rfl

theorem principalResidue_unit (u : Oˣ) :
    principalResidue η (Ideal.Quotient.mk ⟮generator η⟯ (u : O)) = 1 := by
  exact η.unit_trivial u

def principalCharacter : Character :=
  HeckePrimitive.character (generator η) (principalResidue η) <| principalResidue_unit η

@[simp] theorem principalCharacter_elementCoeff (z : O) :
    elementCoeff (principalCharacter η) z = elementCoeff η z := principalResidue_mk η z

theorem principalResidue_primitive
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) :
    FiniteFourier.IsPrimitiveOnIdeals <| principalResidue η :=
  CharacterTransport.primitive_pullback (quotientEquiv η) η.residue hp

end

private theorem pullback_one {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    CharacterTransport.pullback e (1 : MulChar S ℂ) = 1 := by
  apply MulChar.ext'
  intro x
  rw [CharacterTransport.pullback_apply]
  by_cases hx : IsUnit x
  · have hxe : IsUnit <| e x := hx.map e.toMonoidHom
    rw [MulChar.one_apply hxe, MulChar.one_apply hx]
  · have he : ¬ IsUnit (e x) := by
      intro h
      apply hx
      simpa using h.map e.symm.toMonoidHom
    rw [MulChar.map_nonunit _ he, MulChar.map_nonunit _ hx]

variable (η : Character)

theorem principalResidue_ne_one (hη : η.residue ≠ 1) :
    principalResidue η ≠ 1 := by
  intro h
  have he := congrArg (CharacterTransport.pullback (quotientEquiv η).symm) h
  rw [principalResidue, CharacterTransport.pullback_symm, pullback_one] at he
  exact hη he

theorem LFunction_principalCharacter (hη : η.residue ≠ 1) (s : ℂ) :
    LFunction (principalCharacter η) s = LFunction η s := by
  have ha := LFunction_entire_nonprincipal (principalCharacter η) <| principalResidue_ne_one η hη
  have he : LFunction (principalCharacter η) = LFunction η := by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr ha |>.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr <| LFunction_entire_nonprincipal η hη) (z₀ := (2 : ℂ))
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    unfold LFunction
    congr 1
    apply continuedLattice_eq_of_elementCoeff_eq _ _ (principalCharacter_elementCoeff η)
      (by linarith) <| by intro h; norm_num [h] at hz
  exact congr_fun he s

theorem uniform_strip_bound
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) (hη : η.residue ≠ 1)
    (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip) :
    ‖LFunction η z‖ ≤
      36 * ((1 + HeckeStrip.leftConstant) * HeckeReciprocalBound.bound (11/10)) *
        (η.modulus.absNorm : ℝ) ^ᵣ (3/5) * (3 + |z.im|)^2 := by
  have h := HeckeStripActual.uniform_strip_bound (generator η) (principalResidue η)
    (principalResidue_unit η) (principalResidue_primitive η hp) (principalResidue_ne_one η hη) z hz
  change ‖LFunction (principalCharacter η) z‖ ≤ _ at h
  rw [LFunction_principalCharacter η hη z] at h
  simpa only [HeckeStripActual.conductor, span_generator] using h

end OAI.SevenEighths.HeckePresentation

namespace OAI.SevenEighths.HeckePrincipalStrip
open scoped Classical Topology
open HeckeFamily HeckeTheta

def normalized (η : Character) (s : ℂ) : ℂ := HeckeOrigin.poleRemoved η s / (s+2)

theorem normalized_diffContOnCl (η : Character) :
    DiffContOnCl ℂ (normalized η) HeckeStrip.strip := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  exact HeckeOrigin.poleRemoved_entire η z |>.div (differentiableAt_id.add_const 2)
    (HeckeStrip.shift_ne_zero z <| HeckeStrip.closure_strip_subset hz) |>.differentiableWithinAt

theorem norm_sub_one_le_shift (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip) :
    ‖z-1‖ ≤ ‖z+2‖ := by
  have h : ‖z+2‖^2 - ‖z-1‖^2 = 6*z.re+3 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  nlinarith [hz.1, norm_nonneg (z-1), norm_nonneg (z+2)]

theorem normalized_norm_le (η : Character) {z : ℂ} (hz : z ∈ HeckeStrip.closedStrip)
    (h0 : z ≠ 0) (h1 : z ≠ 1) : ‖normalized η z‖ ≤ ‖LFunction η z‖ := by
  unfold normalized
  rw [HeckeOrigin.poleRemoved_eq η h0 h1, norm_div, norm_mul]
  apply div_le_iff₀ (lt_of_lt_of_le zero_lt_one <| HeckeStrip.shift_norm_lower z hz) |>.mpr
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (norm_sub_one_le_shift z hz)
    <| norm_nonneg <| LFunction η z

section
variable (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip)
include hz

private theorem norm_z_le_height :
    ‖z‖ ≤ 3 + |z.im| := by
  apply Complex.norm_le_abs_re_add_abs_im z |>.trans
  have hr : |z.re| ≤ 3 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  linarith

private theorem norm_sub_one_le_height :
    ‖z-1‖ ≤ 3 + |z.im| := by
  apply Complex.norm_le_abs_re_add_abs_im (z-1) |>.trans
  have hr : |z.re-1| ≤ 3 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  linarith

end

theorem regularized_completion_bound (η : Character) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ HeckeStrip.closedStrip,
      ‖HeckeMellinIdentity.regularized (pair <| coefficients η) z‖ ≤ C * (3+|z.im|)^2 := by
  let P := pair <| coefficients η
  have hstrong := P.isStrongFEPair_toStrongFEPair
  obtain ⟨C, hC, hbound⟩ := VerticalContourShift.mellin_uniform_strip_bound P.f_modif
    (-(1/10)) (11/10) (hstrong.hasMellin _).1 (hstrong.hasMellin _).1
  let D := C + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro z hz
  have hΛ : ‖P.Λ₀ z‖ ≤ C := hbound z hz.1 hz.2
  have hT : 1 ≤ 3+|z.im| := by linarith [abs_nonneg z.im]
  have hz0 := norm_z_le_height z hz
  have hz1 := norm_sub_one_le_height z hz
  unfold HeckeMellinIdentity.regularized
  change ‖z*(z-1)*P.Λ₀ z - (z-1)*P.f₀ + z*P.ε*P.g₀‖ ≤ _
  apply norm_add_le _ _ |>.trans
  apply add_le_add (norm_sub_le _ _) (le_refl ‖z*P.ε*P.g₀‖) |>.trans
  simp only [norm_mul]
  calc
    _ ≤ (3+|z.im|)*(3+|z.im|)*C + (3+|z.im|)*‖P.f₀‖ +
        (3+|z.im|)*‖P.ε‖*‖P.g₀‖ := by gcongr
    _ ≤ D*(3+|z.im|)^2 := by
      dsimp [D]
      have hf := norm_nonneg P.f₀
      have hg := mul_nonneg (norm_nonneg P.ε) <| norm_nonneg P.g₀
      have hsq : 3+|z.im| ≤ (3+|z.im|)^2 := by nlinarith
      nlinarith

theorem normalized_exp_growth (η : Character) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ HeckeStrip.strip,
      ‖normalized η z‖ ≤ A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, hCbound⟩ := regularized_completion_bound η
  obtain ⟨G, hG, hGbound⟩ := CubicGammaExponential.inverse_Gamma_strip_exp_bound_complex
    (9/10) <| 21/10
  let S := Real.pi ^ᵣ (-(1/10)) + Real.pi ^ᵣ (11/10)
  refine ⟨9*S*G*C, Real.pi+2, by positivity, by positivity, ?_⟩
  intro z hz
  have hzc : z ∈ HeckeStrip.closedStrip := ⟨hz.1.le, hz.2.le⟩
  have hp : ‖(Real.pi : ℂ)^z‖ ≤ S := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact VerticalContourShift.rpow_between_endpoints Real.pi (-(1/10)) (11/10) z.re
      Real.pi_pos hzc.1 hzc.2
  have hg : ‖(Complex.Gamma <| z+1)⁻¹‖ ≤ G*Real.exp (Real.pi*|z.im|) := by
    simpa using hGbound (z+1) <| by constructor <;> simp only [Complex.add_re, Complex.one_re] <;>
      linarith [hzc.1, hzc.2]
  have ht : (3+|z.im|)^2 ≤ 9*Real.exp (2*|z.im|) := by
    have he := Real.add_one_le_exp |z.im|
    have ht0 := abs_nonneg z.im
    have hle : 3+|z.im| ≤ 3*Real.exp |z.im| := by linarith
    have hsq := sq_le_sq₀ (by positivity : 0 ≤ 3+|z.im|) (by positivity : 0 ≤ 3*Real.exp |z.im|) |>.mpr hle
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    norm_num at hsq ⊢
    exact hsq
  unfold normalized HeckeOrigin.poleRemoved
  simp only [norm_div, norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ‖(Real.pi : ℂ)^z‖ * ‖(Complex.Gamma <| z+1)⁻¹‖ *
        ‖HeckeMellinIdentity.regularized (pair <| coefficients η) z‖ := by
      apply div_le_self (by positivity) (HeckeStrip.shift_norm_lower z hzc) |>.trans
      bound
    _ ≤ S * (G*Real.exp (Real.pi*|z.im|)) * (C*(3+|z.im|)^2) := by
      gcongr
      exact hCbound z hzc
    _ ≤ S * (G*Real.exp (Real.pi*|z.im|)) * (C*(9*Real.exp (2*|z.im|))) := by gcongr
    _ = _ := by
      rw [show (Real.pi+2)*|z.im| = Real.pi*|z.im| + 2*|z.im| by ring, Real.exp_add]
      ring

theorem primitive_normalized_bound (c : O) [NeZero c]
    (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk ⟮c⟯ (u : O)) = 1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ)
    (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip) :
    ‖normalized (HeckePrimitive.character c χ hu) z‖ ≤
      36 * ((1+HeckeStrip.leftConstant)*HeckeReciprocalBound.bound (11/10)) *
        HeckeStripActual.conductor c ^ᵣ (3/5) * (3+|z.im|)^2 := by
  let η := HeckePrimitive.character c χ hu
  let D := HeckeReciprocalBound.bound <| 11/10
  have hD : 0 ≤ D := tsum_nonneg fun _ => norm_nonneg _
  have hc := HeckeStrip.leftConstant_pos
  have hQ := HeckeStripActual.conductor_ge_one c
  apply HeckeStrip.uniform_strip_bound (HeckeStripActual.conductor c)
    ((1+HeckeStrip.leftConstant)*D) hQ (by positivity) (normalized η)
    (normalized_diffContOnCl η) (normalized_exp_growth η) ?_ ?_ z hz
  · intro w hw
    apply normalized_norm_le η ⟨by rw [hw], by rw [hw]; norm_num⟩ (by intro h; simp [h] at hw)
      (by intro h; norm_num [h] at hw) |>.trans
    have hb := HeckeStrip.left_boundary_of_functional_equation
      (HeckeStripActual.conductor c) D (lt_of_lt_of_le zero_lt_one hQ) hD
      (LFunction η) (LFunction <| HeckePrimitive.character c χ⁻¹
        <| HeckePrimitive.inverse_unit_trivial c χ hu) (TraceCharacter.normalizedGauss c χ)
      (TraceCharacter.normalizedGauss_norm c χ hp)
      (fun _ hs => HeckeStripActual.functional_equation_left c χ hu hp hs)
      (fun _ hs => HeckeStripActual.LFunction_norm_le _ (by norm_num : (1 : ℝ)<11/10) hs.ge) w hw
    apply hb.trans
    have hbase : HeckeStrip.leftConstant*D ≤ (1+HeckeStrip.leftConstant)*D := by nlinarith
    gcongr
  · intro w hw
    apply normalized_norm_le η ⟨by rw [hw]; norm_num, by rw [hw]⟩ (by intro h; norm_num [h] at hw)
      (by intro h; norm_num [h] at hw) |>.trans
    apply HeckeStripActual.LFunction_norm_le η (by norm_num : (1 : ℝ)<11/10) hw.ge |>.trans
    nlinarith

variable (η : Character)

theorem poleRemoved_principalCharacter (s : ℂ) :
    HeckeOrigin.poleRemoved (HeckePresentation.principalCharacter η) s =
      HeckeOrigin.poleRemoved η s := by
  have he : HeckeOrigin.poleRemoved (HeckePresentation.principalCharacter η) =
      HeckeOrigin.poleRemoved η := by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (HeckeOrigin.poleRemoved_entire _) |>.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      <| HeckeOrigin.poleRemoved_entire _) (z₀ := (2 : ℂ))
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds
      (by norm_num : (1 : ℝ)<(2 : ℂ).re)] with z hz
    have h0 : z ≠ 0 := by intro h; norm_num [h] at hz
    have h1 : z ≠ 1 := by intro h; norm_num [h] at hz
    rw [HeckeOrigin.poleRemoved_eq _ h0 h1, HeckeOrigin.poleRemoved_eq _ h0 h1]
    congr 1
    unfold LFunction
    congr 1
    exact continuedLattice_eq_of_elementCoeff_eq _ _
      (HeckePresentation.principalCharacter_elementCoeff η) (by linarith) h1
  exact congr_fun he s

theorem uniform_normalized_strip_bound
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue)
    (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip) :
    ‖normalized η z‖ ≤
      36 * ((1+HeckeStrip.leftConstant)*HeckeReciprocalBound.bound (11/10)) *
        (η.modulus.absNorm : ℝ) ^ᵣ (3/5) * (3+|z.im|)^2 := by
  have h := primitive_normalized_bound (HeckePresentation.generator η)
    (HeckePresentation.principalResidue η) (HeckePresentation.principalResidue_unit η)
    (HeckePresentation.principalResidue_primitive η hp) z hz
  change ‖normalized (HeckePresentation.principalCharacter η) z‖ ≤ _ at h
  unfold normalized at h ⊢
  rw [poleRemoved_principalCharacter] at h
  simpa only [HeckeStripActual.conductor, HeckePresentation.span_generator] using h

def sourceNormalized (s : ℂ) : ℂ :=
  HeckeOrigin.poleRemoved η s / (s+1)

theorem sourceNormalized_norm_le (z : ℂ)
    (hz : z ∈ HeckeStrip.closedStrip) :
    ‖sourceNormalized η z‖ ≤ 3 * ‖normalized η z‖ := by
  have hlow : (9/10 : ℝ) ≤ ‖z+1‖ := by
    have hre := Complex.re_le_norm <| z+1
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith [hz.1]
  have hn2 := HeckeStrip.shift_ne_zero z hz
  have hratio : ‖z+2‖ ≤ 3*‖z+1‖ := by
    have ht := norm_add_le (z+1) (1 : ℂ)
    rw [norm_one, show z+1+1=z+2 by ring] at ht
    linarith
  rw [show sourceNormalized η z = normalized η z * ((z+2)/(z+1)) by
    unfold sourceNormalized normalized
    field_simp, norm_mul, norm_div]
  have hd := div_le_iff₀ (norm_pos_iff.mpr <| norm_pos_iff.mp <| by linarith) |>.mpr hratio
  nlinarith [norm_nonneg (normalized η z)]

theorem uniform_source_normalized_strip_bound
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue)
    (z : ℂ) (hz : z ∈ HeckeStrip.closedStrip) :
    ‖sourceNormalized η z‖ ≤
      108 * ((1+HeckeStrip.leftConstant)*HeckeReciprocalBound.bound (11/10)) *
        (η.modulus.absNorm : ℝ) ^ᵣ (3/5) * (3+|z.im|)^2 := by
  apply sourceNormalized_norm_le η z hz |>.trans
  convert (mul_le_mul_of_nonneg_left (uniform_normalized_strip_bound η hp z hz) (by norm_num : (0 : ℝ) ≤ 3)) using 1 ; ring

end OAI.SevenEighths.HeckePrincipalStrip

namespace OAI.SevenEighths.HeckeLogarithmicInput
open scoped Classical Topology
open HeckeFamily

section
variable (η : Character)

def regular (s : ℂ) : ℂ :=
  if η.residue = 1 then HeckePrincipalStrip.sourceNormalized η s else LFunction η s

theorem regular_eq_nonprincipal (hη : η.residue ≠ 1) :
    regular η = LFunction η := by funext s; simp [regular, hη]

theorem regular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regular η) s := by
  have hplus : s+1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
    linarith
  by_cases hη : η.residue = 1
  · rw [show regular η = HeckePrincipalStrip.sourceNormalized η by
        funext z; simp [regular, hη]]
    exact HeckeOrigin.poleRemoved_entire η s |>.div (differentiableAt_id.add_const 1) hplus
  · rw [regular_eq_nonprincipal η hη]
    exact LFunction_entire_nonprincipal η hη s

theorem regular_ne_zero {s : ℂ}
    (hs : HeckeZeroSupremum.beta < s.re) : regular η s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith [HeckeZeroSupremum.half_le_beta]
  have h0 : s ≠ 0 := by intro h; simp [h] at hs0
  have hplus : s+1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
    linarith
  by_cases hη : η.residue = 1
  · simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized]
    apply div_ne_zero _ hplus
    by_cases h1 : s = 1
    · subst s; exact HeckeOrigin.poleRemoved_one_ne_zero η hη
    · rw [HeckeOrigin.poleRemoved_eq η h0 h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1)
        <| HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η hs <| Or.inl h1
  · rw [regular_eq_nonprincipal η hη]
    exact HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η hs <| Or.inr hη

end

theorem principal_regular_factor_bound {s : ℂ} (hs : 0 ≤ s.re) :
    ‖s-1‖ ≤ ‖s+1‖ := by
  have he : ‖s+1‖^2 - ‖s-1‖^2 = 4*s.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  nlinarith [norm_nonneg (s-1), norm_nonneg (s+1)]

theorem regular_norm_le (η : Character) {σ : ℝ} (hσ : 1 < σ)
    {s : ℂ} (hs : σ ≤ s.re) : ‖regular η s‖ ≤ HeckeReciprocalBound.bound σ := by
  by_cases hη : η.residue = 1
  · have h0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
    have h1 : s ≠ 1 := by intro h; simp [h] at hs; linarith
    have hp : 0 < ‖s+1‖ := by
      have hr := Complex.re_le_norm <| s+1
      simp only [Complex.add_re, Complex.one_re] at hr
      linarith
    simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized,
      HeckeOrigin.poleRemoved_eq η h0 h1, norm_div, norm_mul]
    apply le_trans _ <| HeckeStripActual.LFunction_norm_le η hσ hs
    apply div_le_iff₀ hp |>.mpr
    nlinarith [principal_regular_factor_bound (s := s) (by linarith), norm_nonneg (LFunction η s)]
  · rw [regular_eq_nonprincipal η hη]
    exact HeckeStripActual.LFunction_norm_le η hσ hs

def uniformConstant : ℝ :=
  108*((1+HeckeStrip.leftConstant)*HeckeReciprocalBound.bound (11/10))

theorem uniformConstant_nonneg : 0 ≤ uniformConstant := by
  have hc := HeckeStrip.leftConstant_pos
  have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg fun _ => norm_nonneg _
  unfold uniformConstant
  positivity

variable (η : Character)

theorem modulus_norm_ge_one : 1 ≤ (η.modulus.absNorm : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot

theorem regular_strip_bound
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) (z : ℂ)
    (hz : z ∈ HeckeStrip.closedStrip) :
    ‖regular η z‖ ≤ uniformConstant * (η.modulus.absNorm : ℝ) ^ᵣ (3/5) *
      (3+|z.im|)^2 := by
  by_cases hη : η.residue = 1
  · simpa only [regular, ite_eq_left hη, uniformConstant] using
      HeckePrincipalStrip.uniform_source_normalized_strip_bound η hp z hz
  · rw [regular_eq_nonprincipal η hη]
    apply HeckePresentation.uniform_strip_bound η hp hη z hz |>.trans
    have hc := HeckeStrip.leftConstant_pos
    have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg fun _ => norm_nonneg _
    unfold uniformConstant
    gcongr ; norm_num

theorem regular_right_growth
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) {z : ℂ}
    (hz : -(1/10 : ℝ) ≤ z.re) :
    ‖regular η z‖ ≤ uniformConstant * (η.modulus.absNorm : ℝ) ^ᵣ (3/5) *
      (3+|z.im|)^2 := by
  by_cases hright : z.re ≤ 11/10
  · exact regular_strip_bound η hp z ⟨hz, hright⟩
  · apply regular_norm_le η (by norm_num : (1 : ℝ)<11/10) (le_of_not_ge hright) |>.trans
    have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg fun _ => norm_nonneg _
    have hc := HeckeStrip.leftConstant_pos
    have hC : HeckeReciprocalBound.bound (11/10) ≤ uniformConstant := by
      unfold uniformConstant; nlinarith
    have hQ : 1 ≤ (η.modulus.absNorm : ℝ) ^ᵣ (3/5) :=
      Real.one_le_rpow (modulus_norm_ge_one η) <| by norm_num
    have hT : 1 ≤ (3+|z.im|)^2 := by nlinarith [abs_nonneg z.im]
    exact hC.trans <| le_mul_of_one_le_right uniformConstant_nonneg hQ |>.trans
      <| le_mul_of_one_le_right (mul_nonneg uniformConstant_nonneg (by linarith : 0 ≤ (η.modulus.absNorm : ℝ) ^ᵣ (3/5))) hT

theorem regular_ne_zero_on_disk (a e t : ℝ)
    (ha : HeckeZeroSupremum.beta ≤ a) (he : 0 < e) {z : ℂ}
    (hz : z ∈ Metric.ball ((2 : ℂ)+t*Complex.I) (2-a-2*e)) :
    regular η z ≠ 0 := by
  apply regular_ne_zero η
  have hn : ‖z-((2 : ℂ)+t*Complex.I)‖ < 2-a-2*e := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hr := Complex.abs_re_le_norm <| z-((2 : ℂ)+t*Complex.I)
  have hrl := neg_abs_le (z-((2 : ℂ)+t*Complex.I)).re
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re] at hr hrl
  linarith

theorem reciprocal_norm_le_regular_inverse {s : ℂ}
    (hs : HeckeZeroSupremum.beta < s.re) :
    ‖HeckeReciprocal.reciprocal η s‖ ≤ ‖(regular η s)⁻¹‖ := by
  have hs0 : 0 < s.re := by linarith [HeckeZeroSupremum.half_le_beta]
  have h0 : s ≠ 0 := by intro h; simp [h] at hs0
  by_cases hη : η.residue = 1
  · by_cases h1 : s = 1
    · subst s
      rw [HeckeReciprocal.reciprocal_principal_one η hη, norm_zero]
      exact norm_nonneg _
    have hp : s+1 ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
      linarith
    have hL := HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η hs <| Or.inl h1
    rw [show HeckeReciprocal.reciprocal η s =
        (s-1)/(s+1)*(regular η s)⁻¹ by
      rw [HeckeReciprocal.reciprocal_eq_inv η h0 h1]
      simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized,
        HeckeOrigin.poleRemoved_eq η h0 h1]
      field_simp, norm_mul]
    apply mul_le_of_le_one_left <| norm_nonneg _
    rw [norm_div]
    exact div_le_one (norm_pos_iff.mpr hp) |>.mpr <| principal_regular_factor_bound hs0.le
  · simp only [HeckeReciprocal.reciprocal, regular, ite_eq_right hη, le_refl]

theorem regular_disk_growth
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) (a e t : ℝ)
    (ha : (1/2 : ℝ) ≤ a) (he : 0 ≤ e) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((2 : ℂ)+t*Complex.I) (2-a-2*e)) :
    ‖regular η z‖ ≤ 4*uniformConstant * (η.modulus.absNorm : ℝ) ^ᵣ (3/5) *
      (3+|t|)^2 := by
  have hn : ‖z-((2 : ℂ)+t*Complex.I)‖ ≤ 2-a-2*e := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hr := Complex.abs_re_le_norm <| z-((2 : ℂ)+t*Complex.I)
  have hi := Complex.abs_im_le_norm <| z-((2 : ℂ)+t*Complex.I)
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im] at hr hi
  have hzre : -(1/10 : ℝ) ≤ z.re := by
    have hh := neg_abs_le <| z.re-2
    linarith
  have hheight : 3+|z.im| ≤ 2*(3+|t|) := by
    have hab := abs_add_le (z.im-t) t
    rw [sub_add_cancel] at hab
    linarith [abs_nonneg t]
  apply regular_right_growth η hp hzre |>.trans
  have hsq : (3+|z.im|)^2 ≤ 4*(3+|t|)^2 := by
    have h := sq_le_sq₀ (by positivity : 0 ≤ 3+|z.im|)
      (by positivity : 0 ≤ 2*(3+|t|)) |>.mpr hheight
    nlinarith
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hsq <| mul_nonneg uniformConstant_nonneg <| Real.rpow_nonneg (by positivity) _
    _ = _ := by ring

end OAI.SevenEighths.HeckeLogarithmicInput
