module

public import OAI.NumberTheory.DirichletL.PrimeRows.SelectedAgreement
public import OAI.NumberTheory.DirichletL.Detector.SelectedPrimeIndexed

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)

lemma continuedCompensatedLocal_ramified_bound (hP : P.val∣⟮u.val⟯) (hQ : (4:ℝ)≤P.val.absNorm)
    (x w z : ℂ) (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)‖≤
        385*(P.val.absNorm:ℝ)^max (1-w.re) 0 := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported ⟮p⟯ := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have ha : ‖actualACube η p‖≤1 := by
    have h := actualAPhase_norm_le_one η p
    rw [←actualACube_sq,norm_pow] at h
    nlinarith [norm_nonneg (actualACube η p)]
  rw [continuedCompensatedLocal_ramified η u P hs hP x w z]
  have hb := ramifiedSelected_bound p hp hg.1 hg.2 _ _ _ x w z
    (hspan.symm ▸ hQ) (targetMonoid_norm_le_one η p) ha
    (actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 <| unitPart_coprime u p hp) hx hw hz
    (multiplicity p u.val) <| multiplicity_lt_six u p hp
  simpa only [hspan] using hb

variable (hP : ¬P.val∣⟮u.val⟯) (hQ : (4:ℝ)≤P.val.absNorm) (x w z : ℂ)
  (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
include hQ hx hw hz

include hP in
lemma continuedCompensatedLocal_unramified_bound :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)‖≤961 := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported ⟮p⟯ := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hnot : ¬p∣u.val := by
    intro hd
    apply hP
    rw [Ideal.dvd_iff_le,←hspan,Ideal.span_singleton_le_span_singleton]
    exact hd
  have hu : IsCoprime u.val p := hp.irreducible.coprime_iff_not_dvd.mpr hnot |>.symm
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hV : ‖coordV P.val.absNorm z‖<1 := by
    exact first_region_V_half _ hQ z hz |>.trans_lt <| by norm_num
  have hR : ‖coordR P.val.absNorm (actualAPhase η p) x z‖<1 := by
    apply coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η p) |>.trans_lt
    exact rpow_le_half _ _ hQ (by linarith) |>.trans_lt <| by norm_num
  rw [continuedCompensatedLocal_unramified η u P hs hP x w z hV hR]
  have hb := actualUnramifiedSelected_bound η p u.val hg.1 hg.2 hu (hspan.symm ▸ hQ) x w z hx hw hz
  have he : idealCoeff η P.val=elementCoeff η p := by rw [←hspan,idealCoeff_span η hp.ne_zero]
  have hv : idealRowHom u.val P.val=actualSextic ⟮p⟯ hg.1 (Ideal.Quotient.mk _ u.val) := by
    rw [←hspan,idealRowHom_prime u.val ⟮p⟯ hg.1]
  simpa only [actualUnramifiedSelected,hspan,he,hv] using hb

lemma continuedCompensatedLocal_bound :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)‖≤
        961*(if P.val∣⟮u.val⟯ then (P.val.absNorm:ℝ)^max (1-w.re) 0 else 1) := by
  by_cases hp : P.val∣⟮u.val⟯
  · rw [ite_eq_left hp]
    apply continuedCompensatedLocal_ramified_bound η u P hs hp hQ x w z hx hw hz |>.trans
    gcongr
    norm_num
  · simpa only [ite_eq_right hp,mul_one] using continuedCompensatedLocal_unramified_bound η u P hs hp hQ x w z hx hw hz

end

variable (K : ℕ) (eps a b r B : ℝ) (heps : 0<eps) (ha : 0<a) (hb : 0<b) (hr : (17/50:ℝ)≤r)
  (hB : 0≤B)
include heps ha hb hr hB

theorem continued_selected_slot_bound :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) (T : Finset PrimeIdeal)
      (hT : ∀P∈T,Supported P.val ∧ (4:ℝ)≤P.val.absNorm)
      (Y : ℝ),1≤Y → ∀(W : ℝ→ℂ),Function.support W⊆Set.Icc a b →
      (∀y,‖W y‖≤B) → ∀(x w z : ℂ),(7/8:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r →
      (∑P : T,‖W ((P.val.val.absNorm:ℝ)/Y)*(P.val.val.absNorm:ℂ)^(z-1)*
        continuedCompensatedLocal η u P.val (hT P.val P.property).1 x w z
          (star (idealCoeff η P.val.val)*(P.val.val.absNorm:ℂ)^x) ((P.val.val.absNorm:ℂ)^(-w))‖)
      ≤C*𝒩 (⟮u.val⟯:HeckeIdeal)^eps*Y^r := by
  obtain ⟨C,hC,hmain⟩ := ProbeSelectedPrimeSums.weighted_slot_bound_indexed eps a b r (1/2) B 961
    heps ha hb (by norm_num) hB <| by norm_num
  refine ⟨C,hC,?_⟩
  intro η u T hT Y hY W hWS hWB x w z hx hw hz
  let f : T→HeckeIdeal := fun P=>P.val.val
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    exact Subtype.ext h
  let G : T→ℂ := fun P=>continuedCompensatedLocal η u P.val (hT P.val P.property).1 x w z
    (star (idealCoeff η P.val.val)*(P.val.val.absNorm:ℂ)^x) <| (P.val.val.absNorm:ℂ)^(-w)
  have hg (P : T) (_ : P∈Finset.univ) : ‖G P‖≤
      961*(if f P∣⟮u.val⟯ then 𝒩 (f P) ^ᵣ (1/2) else 1) := by
    apply continuedCompensatedLocal_bound η u P.val (hT P.val P.property).1
      (hT P.val P.property).2 x w z hx hw (by rw [hz];exact hr) |>.trans
    by_cases hp : f P∣⟮u.val⟯
    · simp only [show P.val.val=f P from rfl,ite_eq_left hp]
      apply mul_le_mul_of_nonneg_left _ <| by norm_num
      exact Real.rpow_le_rpow_of_exponent_le (by have := hT P.val P.property |>.2;linarith)
        <| max_le (by linarith) <| by norm_num
    · simp only [show P.val.val=f P from rfl,ite_eq_right hp,le_refl]
  exact hmain f hf ⟮u.val⟯ (Ideal.span_singleton_eq_bot.not.mpr u.property.1)
    Y hY Finset.univ (fun P _=>P.val.property.ne_zero) W hWS hWB G hg z hz

theorem continued_selected_tuple_bound :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) (T : Fin K→Finset PrimeIdeal)
      (hT : ∀i P,P∈T i→Supported P.val ∧ (4:ℝ)≤P.val.absNorm)
      (Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ),
      (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) →
      ∀(x w z : ℂ),(7/8:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r →
      (∑P : (∀i, T i),‖∏i,
        W i ((P i |>.val.val.absNorm:ℝ)/Y i)*(P i |>.val.val.absNorm:ℂ)^(z-1)*
        continuedCompensatedLocal η u (P i).val (hT i (P i).val (P i).property).1 x w z
          (star (idealCoeff η (P i).val.val)*(P i |>.val.val.absNorm:ℂ)^x)
          ((P i |>.val.val.absNorm:ℂ)^(-w))‖)
      ≤C*𝒩 (⟮u.val⟯:HeckeIdeal)^eps*∏i,Y i^r := by
  let d := eps/((K:ℝ)+1)
  obtain ⟨C,hC,hmain⟩ := continued_selected_slot_bound d a b r B (div_pos heps <| by positivity) ha hb hr hB
  refine ⟨C^K,pow_pos hC K,?_⟩
  intro η u T hT Y hY W hWS hWB x w z hx hw hz
  let N := 𝒩 (⟮u.val⟯:HeckeIdeal)
  have hN : 1≤N := by
    dsimp [N]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr u.property.1
  have hpow : (N^d)^K≤N^eps := by
    rw [←Real.rpow_mul_natCast (by linarith : 0≤N)]
    exact Real.rpow_le_rpow_of_exponent_le hN <| by
      dsimp [d]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<(K:ℝ)+1)]
      nlinarith
  let F : ∀i:Fin K,T i→ℂ := fun i P=>
    W i ((P.val.val.absNorm:ℝ)/Y i)*(P.val.val.absNorm:ℂ)^(z-1)*
      continuedCompensatedLocal η u P.val (hT i P.val P.property).1 x w z
        (star (idealCoeff η P.val.val)*(P.val.val.absNorm:ℂ)^x) ((P.val.val.absNorm:ℂ)^(-w))
  change (∑P:(∀i,T i),‖∏i,F i (P i)‖)≤C^K*N^eps*∏i,Y i^r
  simp_rw [norm_prod]
  rw [←Fintype.prod_sum fun i P=>‖F i P‖]
  calc
    _ ≤ ∏i:Fin K, (C*N^d*Y i^r) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _; exact hmain η u (T i) (hT i) (Y i) (hY i) (W i) (hWS i) (hWB i) x w z hx hw hz
    _ = C^K*(N^d)^K*∏i:Fin K,Y i^r := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow <| by positivity)
        <| Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _

end OAI.SevenEighths.ProbeHighRowFamily
