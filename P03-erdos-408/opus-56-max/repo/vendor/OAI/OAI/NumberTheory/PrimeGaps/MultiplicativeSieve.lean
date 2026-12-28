module

public import OAI.NumberTheory.PrimeGaps.AdditiveSieve
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set MeasureTheory

open scoped Classical ComplexConjugate

section
variable {q : ℕ} [NeZero q]

theorem conj_stdAddChar (a : ZMod q) :
    conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm

theorem conj_gaussSum_eq_dft_inverse (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
  apply Finset.sum_congr rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  grind

theorem primitive_gauss_norm_sq {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖^2= q := by
  have h := show gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ) by
      have hf : ZMod.dft χ= fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar := by
        funext k
        exact hχ.fourierTransform_eq_inv_mul_gaussSum k
      have hh := congrFun (ZMod.dft_dft χ) (-1)
      rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
      simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
      rwa [conj_gaussSum_eq_dft_inverse,mul_comm]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

end

noncomputable def characterUnitVector {q } [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)

section
variable {q : ℕ}

section
variable [NeZero q]

theorem conj_character_unit (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ u.val⁻¹ := by
  change star (χ u)=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

theorem inner_characterUnitVector (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  rw [show ∑ χ : DirichletCharacter ℂ q,χ v*χ _ = ∑ χ : DirichletCharacter ℂ q,χ u.val⁻¹ *χ v by grind,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]

theorem character_transform_bound (f : (ZMod q)ˣ→ℂ) :
    ∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2 ≤
      (q.totient:ℝ)* ∑ u : (ZMod q)ˣ,‖f u‖^2 := by
  classical
  have h := norm_sum_smul_sq_le_gram Finset.univ characterUnitVector f
  simp_rw [show ∀ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖ =q.totient by
      intro u
      simp only [inner_characterUnitVector]
      simp_rw [apply_ite norm]
      simp] at h
  rw [←Finset.sum_mul,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h

end

section
variable {N : ℕ}

noncomputable def sequenceCharacterSum (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q)  :=
  ∑ n:Fin N,a n*χ n

noncomputable def modularFourierSum [NeZero q] (a : Fin N→ℂ) (u)  :=
  ∑ n:Fin N,a n*ZMod.stdAddChar ((n :ZMod q)*u)

end

theorem primitive_inverse {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rwa [DirichletCharacter.conductor_inv]

theorem multiply_sum_units [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    ∑ x:ZMod q,χ x*f x =∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro x hx
    rw [MulChar.map_nonunit _ (by
        rintro ⟨u,rfl⟩
        grind),zero_mul]
  simp

section
variable {N : ℕ} [NeZero q] (a : Fin N→ℂ)

theorem primitive_character_gauss_expansion {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ ZMod.stdAddChar*sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    (primitive_inverse hχ) n
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [Finset.mul_sum]
  calc
    _ = ∑ n:Fin N,a n*gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift n) := by
      grind
    _ = _ := by
      simp only [gaussSum,AddChar.mulShift_apply,Finset.mul_sum,modularFourierSum]
      rw [Finset.sum_comm]
      grind
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a u := multiply_sum_units _ _
    _ = _ := by
      grind

theorem primitive_character_energy_le :
    q / q.totient *
        ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2 ≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2 ≤
      (q.totient:ℝ)* ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply Finset.sum_congr rfl
        intro χ hχ
        have hp := (Finset.mem_filter.mp hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        exact Fintype.sum_bijective (fun χ => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by linarith)

end

end

noncomputable def unitFrequency {q } [NeZero q] (u : (ZMod q)ˣ)  := (u.val.val:ℚ)/q

section
variable {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)

theorem unitFrequency_den : (unitFrequency u).den=q := by
  have hc : Nat.Coprime u.val.val q := (ZMod.isUnit_iff_coprime _ _).mp
    (by simp)
  rw [show unitFrequency u=Rat.divInt u.val.val q by
      rw [Rat.divInt_eq_div]
      simp only [unitFrequency,Int.cast_natCast],Rat.den_divInt]
  simp only [ite_eq_right (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]

theorem unitFrequency_bounds :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩

end

noncomputable def fareyFrequency {Q } (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ)  := unitFrequency x.2

theorem modularFourierSum_eq_bvExp {q N } [NeZero q] (a) (u : (ZMod q)ˣ) :
    modularFourierSum (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)) := by
  unfold modularFourierSum
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [←show (n*u.val.val:ℕ)=(n:ZMod q)*u by simp]
  have hh := ZMod.stdAddChar_coe (N:=q) (n*u.val.val:ℕ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring

theorem multiplicative_large_sieve (Q N) (a) :
    ∑ q:Fin Q, (q.val+1:ℕ) / (q.val+1).totient *
      ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2 ≤
      (N + Q ^2* harmonic (Q^2))* ∑ n:Fin N,‖a n‖^2 := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  let s : Finset ℚ := Finset.univ.image (fareyFrequency (Q:=Q))
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun _ _ => primitive_character_energy_le a)
    _ = _ := by
      rw [Finset.sum_image (show Function.Injective (fareyFrequency (Q:=Q)) by
          rintro ⟨q,u⟩ ⟨r,v⟩ he
          have hd := congrArg Rat.den he
          simp only [fareyFrequency,unitFrequency_den] at hd
          have hqr : q=r := by omega
          subst r
          have hv : u=v := by
            apply Units.val_injective
            apply ZMod.val_injective
            exact_mod_cast (div_left_inj' (by positivity)).mp he
          subst v
          rfl).injOn,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro u _
      rw [modularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := show ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 ≤ ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))* ∑ n:Fin N,‖a n‖^2 by
        have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := (by
              intro r hr
              obtain ⟨⟨q,u⟩,_,rfl⟩ := Finset.mem_image.mp hr
              exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
                rw [fareyFrequency,unitFrequency_den]
                omega⟩)
        have h := additive_large_sieve s _ (pow_pos (Nat.pos_of_ne_zero hQ) 2)
          (fun r hr t ht hrt m => rational_frequency_separation
            ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
            (hs r hr).2.2 (hs t ht).2.2 m) N a
        grind

theorem weighted_sum_mul_sq_le {ι } (s) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)* ∑ i∈s,w i*g i^2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  grind

noncomputable def primitiveCharacterMean (Q)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)  :=
  ∑ q:Fin Q, (q.val+1:ℕ) / (q.val+1).totient *
    ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ

section
variable {Q : ℕ} (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)

theorem primitiveCharacterMean_nonneg
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ _ => hf q χ))

theorem primitiveCharacterMean_cauchy (g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ*g q χ) ^2≤
      primitiveCharacterMean Q (fun q χ=>f q χ^2)*
      primitiveCharacterMean Q (fun q χ=>g q χ^2) := by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ := fun x =>
    if x.2.IsPrimitive then (x.1.val+1)/ (x.1.val+1).totient else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x := by
    positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      ∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2 =
        primitiveCharacterMean Q a := by
    rw [Fintype.sum_sigma]
    unfold primitiveCharacterMean
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum,Finset.sum_filter]
    grind
  have h:=weighted_sum_mul_sq_le Finset.univ w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  grind

end

theorem exponential_kernel_offdiagonal_bound {ι } [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N) {i : ι} (hi : i∈s) :
    ∑ j∈s.erase i,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖ ≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←Finset.sum_erase_add _ _ hi] at h
  have hd : ‖∑ n∈Finset.range N,bvExp (n*(θ i-θ i))‖=N := by simp
  linarith

variable {q : ℕ}

theorem residue_frequency_separation [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/ q ≤|(a.val:ℝ)/q- b.val /q-m| := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : a.val/q-b.val/q-m=
      ((a.val-b.val-m*q :ℤ):ℝ)/q := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa  using
    div_le_div_of_nonneg_right (show 1≤|(a.val-b.val-m*q :ℝ)| by exact_mod_cast Int.one_le_abs (show a.val-b.val-m*q≠0 by
        intro he
        have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
        simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
          sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
        grind)) hq.le

theorem modularFourierSum_one {N } [NeZero q] (u) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈Finset.range N,bvExp (n *(u.val /q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [one_mul, ←show (n*u.val:ℕ)=n*u by simp]
  have hh:=ZMod.stdAddChar_coe (N:=q) (n*u.val:ℕ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring

theorem primitive_polya_vinogradov (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N) :
    ‖∑ n:Fin N,χ (n :ZMod q)‖≤Real.sqrt q* harmonic q := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈Finset.range N,bvExp ((n:ℝ)*θ u)‖
  have hu : Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(Finset.univ : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
    simp
  have hnorm : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖*
      ‖∑ n:Fin N,χ n‖≤(q:ℝ)*(harmonic q:ℝ) := by
    calc
      _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := by
        simpa only [norm_mul,sequenceCharacterSum,one_mul] using congrArg norm (primitive_character_gauss_expansion (fun _:Fin N=>1) hχ)
      _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ u:(ZMod q)ˣ,f _ := by
        apply Finset.sum_le_sum
        intro u _
        rw [norm_mul,modularFourierSum_one]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _ = ∑ x∈Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [Finset.sum_image Units.val_injective.injOn]
      _ ≤ ∑ x∈(Finset.univ : Finset (ZMod q)).erase 0,f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := by
          have h:=exponential_kernel_offdiagonal_bound Finset.univ θ (by omega)
            (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (Finset.mem_univ 0)
          simpa only [θ,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,f] using h
  rw [show ‖gaussSum χ⁻¹ ZMod.stdAddChar‖=Real.sqrt q by
      rw [←primitive_gauss_norm_sq (primitive_inverse hχ),Real.sqrt_sq (norm_nonneg _)]] at hnorm
  have hsq : Real.sqrt q ^2=q := by simp
  have hpos : 0<Real.sqrt q := by positivity
  have he : q* harmonic q =Real.sqrt q*(Real.sqrt q* harmonic q) := by
    grind
  nlinarith
