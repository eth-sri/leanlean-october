module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicBounded
public import OAI.NumberTheory.DirichletL.Hecke.ModulusRefinement

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDyadicReflection

section
open scoped Classical Topology
open Set Complex HeckeFamily HeckePrimitive HeckeStripActual
variable (c : O) [NeZero c]

theorem functional_equation (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk ⟮c⟯ (u : O))=1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ≠1)
    {s : ℂ} (hs : s.re<1) :
    LFunction (character c χ hu) s = TraceCharacter.normalizedGauss c χ *
      (HeckeStrip.completionScale <| conductor c : ℂ)^(1-2*s) *
      (Complex.Gamma (1-s)/Complex.Gamma s) *
      LFunction (character c χ⁻¹ <| inverse_unit_trivial c χ hu) (1-s) := by
  by_cases h0 : s=0
  · subst s
    rw [LFunction_eq_uncompleted c χ hu hp hχ]
    simp
  have h1 : s≠1 := by intro h; norm_num [h] at hs
  have hs0 := sub_ne_zero.mpr <| Ne.symm h1
  have hs1 : 1-s≠1 := by intro h; apply h0; linear_combination -h
  have he := completedL_functional_equation c χ hu hp hs0 hs1
  rw [sub_sub_cancel] at he
  rw [LFunction_eq_uncompleted c χ hu hp hχ,he,
    completedL_eq_standard c χ⁻¹ (inverse_unit_trivial c χ hu) hp.inv hs0 hs1 <| Complex.Gamma_ne_zero_of_re_pos <| by simp; linarith]
  have hpow : (HeckeStrip.completionScale <| conductor c : ℂ)^(-s)*
      (HeckeStrip.completionScale <| conductor c : ℂ)^(1-s)=
      (HeckeStrip.completionScale <| conductor c : ℂ)^(1-2*s) := by
    rw [←Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr (HeckeStrip.completionScale_pos _
        <| lt_of_lt_of_le zero_lt_one <| conductor_ge_one c).ne']
    congr 1
    ring
  grind

theorem gamma_real_ratio_bound : ∃ C : ℝ, 0<C ∧
    ∀ x ∈ Icc (-(1/10 : ℝ)) <| 1/2, Real.Gamma (1-x)/Real.Gamma (x+2)≤C := by
  have hcont : ContinuousOn (fun x : ℝ => Real.Gamma (1-x)/Real.Gamma (x+2))
      <| Icc (-(1/10 : ℝ)) <| 1/2 := by
    intro x hx
    have hnum : DifferentiableAt ℝ Real.Gamma <| 1-x :=
      Real.differentiableAt_Gamma <| by grind
    have hden : DifferentiableAt ℝ Real.Gamma <| x+2 :=
      Real.differentiableAt_Gamma <| by grind
    exact ((hnum.continuousAt.comp (g := Real.Gamma) (f := fun y : ℝ => 1-y) (show ContinuousAt (1-·) x by fun_prop)).div
      (hden.continuousAt.comp (g := Real.Gamma) (f := fun y : ℝ => y+2) (show ContinuousAt (·+2) x by fun_prop))
      (Real.Gamma_pos_of_pos <| show 0<x+2 by linarith [hx.1]).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx
  exact le_abs_self _ |>.trans <| hC x hx |>.trans <| by linarith [le_abs_self C]

theorem gamma_ratio_strip_bound : ∃ C : ℝ, 0<C ∧ ∀ s : ℂ,
    -(1/10 : ℝ)≤s.re → s.re≤1/2 →
    ‖Complex.Gamma (1-s)/Complex.Gamma s‖≤C*(3+|s.im|)^2 := by
  obtain ⟨C,hC,hreal⟩ := gamma_real_ratio_bound
  refine ⟨C,hC,?_⟩
  intro s hl hr
  have hb := CubicReflectionKernel.Gamma_shifted_pair_bound
    (1/2) (1/2-s.re) (-s.im) 2 (by linarith) <| by norm_num; linarith
  have hnum : ((1/2 : ℝ) : ℂ)+((1/2-s.re : ℝ)+(-s.im)*I)=1-s := by
    apply Complex.ext <;> simp; ring
  have hden : ((1/2 : ℝ) : ℂ)-((1/2-s.re : ℝ)+(-s.im)*I)+(2 : ℕ)=s+2 := by
    apply Complex.ext <;> simp
  simp only [ofReal_neg] at hb
  rw [hnum,hden] at hb
  have hb' : ‖Complex.Gamma (1-s)/Complex.Gamma (s+2)‖≤C := by
    apply hb.trans
    convert (hreal s.re ⟨hl,hr⟩) using 1; congr 1 <;> ring_nf
  have heq : Complex.Gamma (1-s)/Complex.Gamma s =
      (∏ k ∈ Finset.range 2, (s+k))*(Complex.Gamma (1-s)/Complex.Gamma (s+2)) := by
    rw [div_eq_mul_inv,CubicReflectionKernel.inverse_Gamma_shift s 2]
    simp only [Nat.cast_ofNat,div_eq_mul_inv]
    ring
  have hs : ‖s‖≤1+|s.im| := by
    have hsr : |s.re|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith
  have hf := CubicReflectionKernel.norm_Gamma_shift_factor s 2
  norm_num only [Nat.cast_ofNat] at hf
  have hf' :=
    hf.trans <| pow_le_pow_left₀ (by positivity) (show ‖s‖+2≤3+|s.im| by linarith) 2
  rw [heq,norm_mul]
  exact mul_le_mul hf' hb' (norm_nonneg _) (sq_nonneg _) |>.trans_eq <| mul_comm _ _

theorem completionScale_rpow_le {Q x : ℝ} (hQ : 0<Q) (hx : 0≤x) :
    HeckeStrip.completionScale Q ^ x≤Q^(x/2) := by
  have hs3 : Real.sqrt 3≤2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hscale : HeckeStrip.completionScale Q≤Real.sqrt Q := by
    unfold HeckeStrip.completionScale
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤3)]
    apply div_le_iff₀ (by positivity : 0<2*Real.pi) |>.mpr
    nlinarith [Real.sqrt_nonneg Q,Real.pi_gt_three]
  exact le_of_le_of_eq (Real.rpow_le_rpow
      (HeckeStrip.completionScale_pos Q hQ).le hscale hx) <| by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hQ.le]
      congr 1
      ring

theorem primitive_reflected_bound : ∃ C : ℝ, 0<C ∧
    ∀ (c : O) [NeZero c] (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
      (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk ⟮c⟯ (u : O))=1)
      (_hp : FiniteFourier.IsPrimitiveOnIdeals χ), χ≠1 →
    ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 →
    ‖LFunction (character c χ hu) s‖≤
      C*conductor c^(1/2-s.re)*(3+|s.im|)^2*
        ‖LFunction (character c χ⁻¹ <| inverse_unit_trivial c χ hu) <| 1-s‖ := by
  obtain ⟨C,hC,hgamma⟩ := gamma_ratio_strip_bound
  refine ⟨C,hC,?_⟩
  intro c _ χ hu hp hχ s hl hr
  rw [functional_equation c χ hu hp hχ <| by linarith,norm_mul,norm_mul,norm_mul,
    TraceCharacter.normalizedGauss_norm c χ hp,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos <| HeckeStrip.completionScale_pos _
      <| lt_of_lt_of_le zero_lt_one <| conductor_ge_one c]
  have hscale := completionScale_rpow_le
    (lt_of_lt_of_le zero_lt_one <| conductor_ge_one c) <| show 0≤1-2*s.re by linarith
  rw [show (1-2*s).re=1-2*s.re by simp]
  rw [show (1-2*s.re)/2=1/2-s.re by ring] at hscale
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul hscale (hgamma s hl hr)
        (norm_nonneg _) <| Real.rpow_nonneg (by exact_mod_cast conductor_ge_one c |>.trans' zero_le_one) _)
        <| norm_nonneg _) <| by ring

end
open scoped Classical Topology ComplexConjugate
open Complex HeckeFamily HeckePresentation HeckeFiniteDeletion

theorem family_reflected_bound : ∃ C : ℝ, 0<C ∧ ∀ η : Character,
    FiniteFourier.IsPrimitiveOnIdeals η.residue → η.residue≠1 →
    ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 →
    ‖LFunction η s‖≤C*(η.modulus.absNorm : ℝ)^(1/2-s.re)*(3+|s.im|)^2*
      ‖LFunction η <| 1-conj s‖ := by
  obtain ⟨C,hC,hbound⟩ := primitive_reflected_bound
  refine ⟨C,hC,?_⟩
  intro η hp hη s hl hr
  have h := hbound (generator η) (principalResidue η) (principalResidue_unit η)
    (principalResidue_primitive η hp) (principalResidue_ne_one η hη) s hl hr
  have hi : HeckePrimitive.character (generator η) (principalResidue η)⁻¹
      (HeckePrimitive.inverse_unit_trivial (generator η) (principalResidue η) <| principalResidue_unit η) =
      (principalCharacter η).inverse := rfl
  rw [hi,LFunction_inverse_conj (principalCharacter η) <| principalResidue_ne_one η hη,
    norm_conj,map_sub,map_one] at h
  change ‖LFunction (principalCharacter η) s‖≤_ at h
  rw [LFunction_principalCharacter η hη,LFunction_principalCharacter η hη] at h
  simpa only [HeckeStripActual.conductor,span_generator] using h

theorem LFunction_eq_of_mask_entire (χ ψ : Character) (hχ : χ.residue≠1)
    (hmask : ∀ J : Ideal O, idealCoeff χ J=
      if IsCoprime J χ.modulus then idealCoeff ψ J else 0) (s : ℂ) :
    LFunction χ s=LFunction ψ s*factors χ.modulus ψ s := by
  have hψ := fun h => hχ <| principal_iff_of_mask χ ψ hmask |>.mpr h
  have ha := LFunction_entire_nonprincipal χ hχ
  have he : LFunction χ=(fun z => LFunction ψ z*factors χ.modulus ψ z) := by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr ha |>.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr <| LFunction_entire_nonprincipal ψ hψ |>.mul <| factors_differentiable _ _) (z₀ := (2 : ℂ))
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (1 : ℝ)<(2 : ℂ).re)] with z hz
    exact LFunction_eq_of_mask_right χ ψ hmask hz
  exact congr_fun he s

theorem original_reflected_bound : ∃ C : ℝ, 0<C ∧ ∀ χ ψ : Character,
    FiniteFourier.IsPrimitiveOnIdeals ψ.residue → χ.residue≠1 →
    (∀ J : Ideal O, idealCoeff χ J=
      if IsCoprime J χ.modulus then idealCoeff ψ J else 0) →
    ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 →
    ‖LFunction χ s‖≤C*(ψ.modulus.absNorm : ℝ)^(1/2-s.re)*(3+|s.im|)^2*
      ‖LFunction χ <| 1-conj s‖*
      (‖factors χ.modulus ψ s‖*‖(factors χ.modulus ψ <| 1-conj s)⁻¹‖) := by
  obtain ⟨C,hC,hbound⟩ := family_reflected_bound
  refine ⟨C,hC,?_⟩
  intro χ ψ hp hχ hmask s hl hr
  have h := hbound ψ hp (fun h => hχ <| principal_iff_of_mask χ ψ hmask |>.mpr h) s hl hr
  have hd : factors χ.modulus ψ (1-conj s)≠0 := factors_ne_zero _ _ <| by simp; linarith
  rw [show LFunction ψ (1-conj s)=LFunction χ (1-conj s)*(factors χ.modulus ψ <| 1-conj s)⁻¹ by
    rw [LFunction_eq_of_mask_entire χ ψ hχ hmask]
    field_simp,norm_mul] at h
  rw [LFunction_eq_of_mask_entire χ ψ hχ hmask,norm_mul]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right h <| norm_nonneg _) <| by ring

theorem original_reflected_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ χ : Character, χ.residue≠1 →
    ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 →
    ‖LFunction χ s‖≤C*(χ.modulus.absNorm : ℝ)^(1/2-s.re)*
      𝒩 (HeckeDeletionBounds.radical χ.modulus)^(max (-s.re) 0+2*ε)*
      (3+|s.im|)^2*‖LFunction χ <| 1-conj s‖ := by
  obtain ⟨Cg,hCg,hreflect⟩ := original_reflected_bound
  obtain ⟨Cl,hCl,hleft⟩ := HeckeDeletionBounds.factors_any_re_subpower_bound ε hε
  obtain ⟨Cr,hCr,hright⟩ := HeckeDeletionBounds.factors_radical_subpower_bound (1/2) ε (by norm_num) hε
  refine ⟨Cg*Cl*Cr,by positivity,?_⟩
  intro χ hχ s hl hr
  obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
  have hR : 0<𝒩 (HeckeDeletionBounds.radical χ.modulus) := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| HeckeDeletionBounds.radical_ne_zero χ.modulus
  have hd₁ := hleft χ.modulus ψ s
  have hd : ‖factors χ.modulus ψ s‖*‖(factors χ.modulus ψ <| 1-conj s)⁻¹‖≤
      Cl*Cr*𝒩 (HeckeDeletionBounds.radical χ.modulus)^(max (-s.re) 0+2*ε) := le_of_le_of_eq (mul_le_mul hd₁ (by
          have h := hright χ.modulus ψ (1-conj s) <| by simp; linarith
          exact le_add_of_nonneg_left (norm_nonneg _) |>.trans h) (norm_nonneg _) <| mul_nonneg hCl.le <| Real.rpow_nonneg hR.le _) <| by
        have he : 𝒩 (HeckeDeletionBounds.radical χ.modulus)^(max (-s.re) 0+ε)*
            𝒩 (HeckeDeletionBounds.radical χ.modulus)^ε =
            𝒩 (HeckeDeletionBounds.radical χ.modulus)^(max (-s.re) 0+2*ε) := by
          rw [←Real.rpow_add hR]
          congr 1
          ring
        grind
  have hQ' : (ψ.modulus.absNorm : ℝ)^(1/2-s.re)≤(χ.modulus.absNorm : ℝ)^(1/2-s.re) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) <| by linarith
  calc
    _ ≤ Cg*(χ.modulus.absNorm : ℝ)^(1/2-s.re)*(3+|s.im|)^2*
        ‖LFunction χ <| 1-conj s‖*
        (Cl*Cr*𝒩 (HeckeDeletionBounds.radical χ.modulus)^(max (-s.re) 0+2*ε)) :=
      le_trans (hreflect χ ψ hp hχ hmask s hl hr) <| by
      apply mul_le_mul _ hd (mul_nonneg (norm_nonneg _) <| norm_nonneg _) <| by positivity
      gcongr
    _ = _ := by ring

end OAI.SevenEighths.HeckeDyadicReflection

namespace OAI.SevenEighths.HeckeDyadic
open scoped Classical Topology ComplexConjugate
open Complex HeckeFamily HeckeReciprocalGrowth HeckeDeletionBounds HeckeDyadicReflection

theorem radical_norm_ge_one (M : Ideal O) : 1≤𝒩 (radical M) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| radical_ne_zero M

theorem buffered_reflected_line_control (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (s : ℂ), s.re=1-a-6*e → |s.im|≤(3*i+2 : ℕ)*T →
      ‖LFunction (χ j) s‖≤C*((χ j).modulus.absNorm : ℝ)^(a-1/2+6*e)*
        𝒩 (radical (χ j).modulus)^(6*e+2*ε)*
        (3+(3*i+2 : ℕ)*T)^2*(presentationComplexity (χ j) <| (3*i+2 : ℕ)*T)^ε := by
  obtain ⟨Cg,hCg,hreflect⟩ := original_reflected_subpower ε hε
  obtain ⟨Cb,hCb,hrect⟩ := buffered_rectangle_control e ε he he' hε
  refine ⟨Cg*Cb,mul_pos hCg hCb,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j s hs him
  have hwre : (1-conj s).re=a+6*e := by simp; linarith
  have hw := hrect χ hχ T a i hT ha ha' hmax j (1-conj s)
    (by rw [hwre]) (by linarith) <| by rwa [show (1-conj s).im=s.im by simp]
  have hL :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hw.2
  have href := hreflect (χ j) (hχ j) s (by linarith) <| by linarith
  rw [show 1/2-s.re=a-1/2+6*e by rw [hs]; ring] at href
  have hR : 𝒩 (radical (χ j).modulus)^(max (-s.re) 0+2*ε)≤
      𝒩 (radical (χ j).modulus)^(6*e+2*ε) := by
    apply Real.rpow_le_rpow_of_exponent_le <| radical_norm_ge_one _
    have hm : max (-s.re) 0≤6*e := max_le (by linarith) <| by positivity
    linarith
  calc
    _ ≤ Cg*((χ j).modulus.absNorm : ℝ)^(a-1/2+6*e)*
        𝒩 (radical (χ j).modulus)^(6*e+2*ε)*
        (3+(3*i+2 : ℕ)*T)^2*(Cb*(presentationComplexity (χ j) <| (3*i+2 : ℕ)*T)^ε) :=
      le_trans href <| by
      gcongr
    _ = _ := by ring

theorem original_upper_strip (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ χ : Character, χ.residue≠1 → ∀ s : ℂ,
      -(1/10 : ℝ)≤s.re →
      ‖LFunction χ s‖≤C*(χ.modulus.absNorm : ℝ) ^ᵣ (3/5)*
        𝒩 (radical χ.modulus)^(1/10+ε)*(3+|s.im|)^2 := by
  obtain ⟨Cd,hCd,hdel⟩ := factors_any_re_subpower_bound ε hε
  refine ⟨(1+HeckeLogarithmicInput.uniformConstant)*Cd,
    mul_pos (by linarith [HeckeLogarithmicInput.uniformConstant_nonneg]) hCd,?_⟩
  intro χ hχ s hs
  obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
  have hψ := fun h => hχ <| HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask |>.mpr h
  have hg := HeckeLogarithmicInput.regular_right_growth ψ hp hs
  rw [HeckeLogarithmicInput.regular_eq_nonprincipal ψ hψ] at hg
  have hQ' : (ψ.modulus.absNorm : ℝ) ^ᵣ (3/5)≤(χ.modulus.absNorm : ℝ) ^ᵣ (3/5) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) <| by norm_num
  have hd : ‖HeckeFiniteDeletion.factors χ.modulus ψ s‖≤
      Cd*𝒩 (radical χ.modulus)^(1/10+ε) := by
    apply hdel χ.modulus ψ s |>.trans
    apply mul_le_mul_of_nonneg_left _ hCd.le
    apply Real.rpow_le_rpow_of_exponent_le <| radical_norm_ge_one _
    have hm : max (-s.re) 0≤1/10 := max_le (by linarith) <| by norm_num
    linarith
  have hU := HeckeLogarithmicInput.uniformConstant_nonneg
  rw [LFunction_eq_of_mask_entire χ ψ hχ hmask,norm_mul]
  calc
    _ ≤ (1+HeckeLogarithmicInput.uniformConstant)*(χ.modulus.absNorm : ℝ) ^ᵣ (3/5)*(3+|s.im|)^2*
        (Cd*𝒩 (radical χ.modulus)^(1/10+ε)) :=
      le_trans (mul_le_mul hg hd (norm_nonneg _) <| by positivity) <| by
      gcongr
      linarith
    _ = _ := by ring

open scoped ContDiff
open Set

theorem reflected_polynomial_bound (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ Cg Cr : ℝ, 0<Cg ∧ 0<Cr ∧
    ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (D σ freq V C₂ Cn : ℝ) (n : ℕ), 1≤D → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((1-a-6*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x ∈ Icc (1-a-6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      let H := (3*i+2 : ℕ)*T
      let Q := (χ j |>.modulus.absNorm : ℝ)
      let R := 𝒩 (radical (χ j).modulus)
      let Kg := Cg*Q ^ᵣ (3/5)*R^(1/10+ε)*(3+H)^2
      let Kr := Cr*Q^(a-1/2+6*e)*R^(6*e+2*ε)*(3+H)^2*
        presentationComplexity (χ j) H^ε
      ‖polynomial (χ j) false W D σ freq‖≤1/(2*Real.pi)*
        (C₂*D^(1/2-a-6*e)*Kr*Real.pi +
         2*(Cn*D ^ᵣ (3/2)*Kg/(1+V)^n)*|1+a+6*e| +
         Cn*D ^ᵣ (3/2)*HeckeReciprocalBound.bound 2/(1+V)^n*Real.pi) := by
  obtain ⟨Cg,hCg,hglobal⟩ := original_upper_strip ε hε
  obtain ⟨Cr,hCr,hreflect⟩ := buffered_reflected_line_control e ε he he' hε
  refine ⟨Cg,Cr,hCg,hCr,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    D σ freq V C₂ Cn n hD hV hfreq hC₂ hCn hm₂ hmn
  dsimp only
  let H := (3*i+2 : ℕ)*T
  let Q : ℝ := χ j |>.modulus.absNorm
  let R : ℝ := radical (χ j).modulus |>.absNorm
  let Kg := Cg*Q ^ᵣ (3/5)*R^(1/10+ε)*(3+H)^2
  let Kr := Cr*Q^(a-1/2+6*e)*R^(6*e+2*ε)*(3+H)^2*
    presentationComplexity (χ j) H^ε
  have hKg : 0≤Kg := by dsimp [Kg,Q,R]; positivity
  have hKr : 0≤Kr := by dsimp [Kr,Q,R,presentationComplexity,HeckeLogarithmic.complexity]; positivity
  have hlr : 1-a-6*e-σ≤2-σ := by linarith
  have hmem {s : ℂ} (hs : s ∈ (uIcc (1-a-6*e-σ) (2-σ) ×ℂ uIcc (-V) V)) :
      1-a-6*e≤(s+shift σ freq).re ∧ (s+shift σ freq).re≤2 ∧ |(s+shift σ freq).im|≤H := by
    have h := translated_rectangle_mem (a:=1-a-12*e) (e:=e) (σ:=σ) (freq:=freq)
      (by linarith : 1-a-12*e+6*e≤1-a-6*e-σ+σ)
      (by linarith : 2-σ+σ≤2) hlr hV hfreq hs
    constructor
    · linarith [h.1]
    · exact h.2
  have hseries (s : ℂ) (hs : s ∈ (uIcc (1-a-6*e-σ) (2-σ) ×ℂ uIcc (-V) V)) :
      ‖series (χ j) false <| s+shift σ freq‖≤Kg := by
    apply hglobal (χ j) (hχ j) (s+shift σ freq) (by linarith [(hmem hs).1]) |>.trans
    dsimp [Kg,Q,R]
    gcongr
    exact hmem hs |>.2.2
  have hcentral (t : ℝ) (ht : t∈Icc (-V) V) :
      ‖series (χ j) false <| ((1-a-6*e-σ : ℝ) : ℂ)+t*I+shift σ freq‖≤Kr := by
    have him : |t-freq|≤H := abs_sub _ _ |>.trans <| by
      have ht' := abs_le.mpr ht
      linarith
    apply hreflect χ hχ T a i hT ha ha' hmax j
    · simp
    · simpa [shift,sub_eq_add_neg,H] using him
  have hb := polynomial_bound_of_rectangle_split (χ j) (hχ j) false W A B hA hWs hW
    D σ freq (1-a-6*e-σ) (2-σ) V C₂ Cn Kg Kr n hD hlr (by linarith)
    hV hC₂ hCn hKg hKr hm₂ hmn hcentral (fun _ _ h => Bool.false_ne_true h |>.elim) hseries
  grind

end OAI.SevenEighths.HeckeDyadic
