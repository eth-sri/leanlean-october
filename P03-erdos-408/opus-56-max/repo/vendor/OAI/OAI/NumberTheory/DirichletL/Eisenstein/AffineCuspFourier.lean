module

public import OAI.NumberTheory.DirichletL.Reciprocity.RamifiedCuspPhases

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Classical

section

section

open CubicJacobiGlobal

section
variable (q r : Eis)

lemma affineLowerTerm_eq_shifted (z) (v) (hv:0<v) (s)
    (a d) (ha:a≠0) (hq:q≠0) :
    affineLowerTerm q r z v s a d=
      eisEmbedding (symbol r d)*eisEmbedding (symbol d a)*
        (‖eisEmbedding (q*a)‖^2:ℝ) ^(-s) *
          shiftedHeightKernel v s (eisEmbedding d/eisEmbedding (q*a)) z := by
  rw [affineLowerTerm,rowHeight_eq_shiftedHeightKernel z v hv s (q*a) d (mul_ne_zero hq ha)]
  ring

section
variable (v : ℝ) (hv : 0<v) (s : ℂ)
include hv

lemma affineLowerTerm_integrable (hs:1<s.re)
    (a d) (ha:a≠0) (hq:q≠0) :
    Integrable (fun z=>affineLowerTerm q r z v s a d) := by
  simp_rw [affineLowerTerm_eq_shifted q r _ v hv s a d ha hq]
  exact (shiftedHeightKernel_integrable v hv s _ hs).const_mul _

lemma affineLowerTerm_fourier_integral (freq)
    (a d) (ha:a≠0) (hq:q≠0) :
    ∫z:ℂ,affineLowerTerm q r z v s a d*ShortDraftTrace.breveE (-freq*z) =
      v ^(2-s)*sourceFourierKernel s (freq*v) *
        (‖eisEmbedding (q*a)‖^2:ℝ) ^(-s)*
          (eisEmbedding (symbol r d)*eisEmbedding (symbol d a) *
            ShortDraftTrace.breveE (freq*eisEmbedding d/eisEmbedding (q*a))) := by
  simp_rw [affineLowerTerm_eq_shifted q r _ v hv s a d ha hq,mul_assoc]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    traceIntegral_shiftedHeightKernel v hv s (eisEmbedding d/eisEmbedding (q*a)) freq]
  ring_nf

end

end

variable (h h1 q r a k x : Eis) (j n : ℕ) (ha : a≠0) (hprimary : lambda^2∣a-1) (hq : q≠0) (hr : r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n)) (hh : h=q*h1) (hk : 3*k=h1+ramifiedAffineParameter j n*a)
include h1 k j n ha hprimary hq hr hh hk

lemma affineCuspGaussTerm_factor :
    eisEmbedding (symbol r (a+3*x))*eisEmbedding (symbol (a+3*x) a) *
      ShortDraftTrace.breveE (ninthCuspFrequency h*eisEmbedding (a+3*x)/eisEmbedding (q*a))=
    ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q)*
      (eisEmbedding (symbol r a)*eisEmbedding (symbol 3 a)) *
        (eisEmbedding (symbol x a)*residueAdditive (3*k) a x) := by
  rw [ramified_symbol_primary_shift_signed j n r a x hr hprimary,show symbol (a+3*x) a=symbol (3*x) a from symbol_congr ⟨1,by ring⟩,
    symbol_mul_numerator _ _ _ hprimary,map_mul eisEmbedding (symbol 3 a) (symbol x a)]
  have hp:=affineCusp_phase_identity h h1 q a k (ramifiedAffineParameter j n) x ha hq hh hk
  grind

lemma affineLowerIntegral_sum_translate
    (v) (hv:0<v) (s) (hs:1<s.re) :
    ∑'m:Eis,∫z in periodDomain,affineLowerTerm q r z v s a (a+3*(x+a*m))*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      Ideal.absNorm (Ideal.span {q}) *
        ∫z:ℂ,affineLowerTerm q r z v s a (a+3*x)*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  rw [←finite_index_period_unfold q hq _ (trace_mul_integrable (fun z=>affineLowerTerm q r z v s a (a+3*x))
        (affineLowerTerm_integrable q r v hv s hs a _ ha hq) (ninthCuspFrequency h))]
  apply tsum_congr
  intro m
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z=>show affineLowerTerm q r z v s a (a+3*(x+a*m))*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)= affineLowerTerm q r (z+3*eisEmbedding m/eisEmbedding q) v s a (a+3*x)* ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m/eisEmbedding q)) by
      let c1:=eisEmbedding (symbol r (a+3*(x+a*m)))*eisEmbedding (symbol (a+3*(x+a*m)) a)
      let c0:=eisEmbedding (symbol r (a+3*x))*eisEmbedding (symbol (a+3*x) a)
      let B:=ninthCuspFrequency h*eisEmbedding (a+3*x)/eisEmbedding (q*a)
      let Q:=ninthCuspFrequency h*(3*eisEmbedding m/eisEmbedding q)
      have hcoef:=show eisEmbedding (symbol r (a+3*(x+a*m)))*eisEmbedding (symbol (a+3*(x+a*m)) a) * ShortDraftTrace.breveE (ninthCuspFrequency h*eisEmbedding (a+3*(x+a*m))/eisEmbedding (q*a))= eisEmbedding (symbol r (a+3*x))*eisEmbedding (symbol (a+3*x) a) * ShortDraftTrace.breveE (ninthCuspFrequency h*eisEmbedding (a+3*x)/eisEmbedding (q*a)) by
          rw [affineCuspGaussTerm_factor h h1 q r a k _ j n ha hprimary hq hr hh hk,
            affineCuspGaussTerm_factor h h1 q r a k x j n ha hprimary hq hr hh hk, symbol_congr (show a∣x+a*m-x from ⟨m,by ring⟩),
            residueAdditive_three_congr k a (x+a*m) x ha ⟨m,by ring⟩]
      rw [show ninthCuspFrequency h*eisEmbedding (a+3*(x+a*m))/eisEmbedding (q*a)=B+Q by
          dsimp [B,Q]
          simp only [map_add,map_mul,map_ofNat]
          field_simp [eisEmbedding_ne_zero hq,eisEmbedding_ne_zero ha]
          ring,AddChar.map_add_eq_mul] at hcoef
      have heB:ShortDraftTrace.breveE B≠0:=Complex.exp_ne_zero _
      have heQ:ShortDraftTrace.breveE Q≠0:=Complex.exp_ne_zero _
      have hmult:c1*ShortDraftTrace.breveE Q=c0:=by
        grind
      have hsolve:c1=c0*ShortDraftTrace.breveE (-Q):=by
        rw [AddChar.map_neg_eq_inv]
        grind
      change c1*(v/(‖eisEmbedding (q*a)*z+eisEmbedding (a+3*(x+a*m))‖^2+
        ‖eisEmbedding (q*a)‖^2*v^2):ℝ)^s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)=_
      rw [hsolve,show eisEmbedding (q*a)*z+eisEmbedding (a+3*(x+a*m))= eisEmbedding (q*a)*(z+3*eisEmbedding m/eisEmbedding q)+eisEmbedding (a+3*x) by
          simp only [map_add,map_mul,map_ofNat]
          field_simp [eisEmbedding_ne_zero hq]
          ring]
      unfold affineLowerTerm
      rw [show -ninthCuspFrequency h*(z+3*eisEmbedding m/eisEmbedding q)= -Q + -ninthCuspFrequency h*z by ring,AddChar.map_add_eq_mul]
      ring)

end

open CubicJacobiGlobal

lemma affineCusp_norm_factor (q:Eis) (s:ℂ) (a:PrimaryLower) :
    ((‖eisEmbedding (q*a.val)‖^2:ℝ):ℂ)^(-s)=
      ((‖eisEmbedding q‖^2:ℝ):ℂ)^(-s)*((‖eisEmbedding a.val‖^2:ℝ):ℂ)^(-s) := by
  rw [map_mul,norm_mul,mul_pow,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _)]

theorem affineCusp_branch_fourier (h h1 q r:Eis) (j n)
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hh:h=q*h1) (hfreq: 3 ∣h1+ramifiedAffineParameter j n)
    (v) (hv:0<v) (s) (hs:1<s.re)
    (hsum:Summable (fun p:UnitLowerData=>∫z in periodDomain,
      affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))) :
    ∑'p:UnitLowerData,∫z in periodDomain,
      affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      Ideal.absNorm (Ideal.span {q}) * (‖eisEmbedding q‖^2:ℝ) ^(-s)*
        (v ^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
          ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q)*
            unramifiedCubicGaussSeries s (3*r^2*h1) := by
  rw [hsum.tsum_sigma]
  have ha (a:PrimaryLower):
      ∑'d:PrimaryCoprimeDenominator a,∫z in periodDomain,
        affineLowerTerm q r z v s a.val d.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      (Ideal.absNorm (Ideal.span {q}):ℂ)*((‖eisEmbedding q‖^2:ℝ):ℂ)^(-s)*
        ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
          ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q) *
        (((‖eisEmbedding a.val‖^2:ℝ):ℂ)^(-s)*cubicUnitGaussSum (3*r^2*h1) a.val) := by
    obtain ⟨k,hk⟩:=show ∃k:Eis,3*k=h1+ramifiedAffineParameter j n*a.val by
        have hh:=dvd_add hfreq (a.2.mul_left (ramifiedAffineParameter j n))
        obtain ⟨k,hk⟩:=show (3:Eis)∣h1+ramifiedAffineParameter j n*a.val by grind
        grind
    rw [show ∑'d:PrimaryCoprimeDenominator a,∫z in periodDomain, affineLowerTerm q r z v s a.val d.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = (Ideal.absNorm (Ideal.span {q}):ℂ)* ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))* ((‖eisEmbedding (q*a.val)‖^2:ℝ):ℂ)^(-s)*ramifiedAffineGauss h q r a.val by
        let e:=(cubicResidueElementEquiv a.val (primaryLower_ne_zero a)).trans (primaryDenominatorEquiv a)
        have hpair:=e.summable_iff.mpr (hsum.sigma_factor a)
        change Summable (fun p:CubicUnitResidue a.val×Eis=>∫z in periodDomain,
          affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val p.1.val+a.val*p.2))*
            ShortDraftTrace.breveE (-ninthCuspFrequency h*z)) at hpair
        rw [←e.tsum_eq]
        change ∑'p:CubicUnitResidue a.val×Eis,∫z in periodDomain,
          affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val p.1.val+a.val*p.2))*
            ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =_
        rw [hpair.tsum_prod]
        have hinner (x:CubicUnitResidue a.val) :
            ∑'m:Eis,∫z in periodDomain,
              affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val x.val+a.val*m))*
                ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
            (Ideal.absNorm (Ideal.span {q}):ℂ)*
              ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v) *
                ((‖eisEmbedding (q*a.val)‖^2:ℝ):ℂ)^(-s)*
                  (eisEmbedding (symbol r (a.val+3*GaussianShiftedPartition.representative a.val x.val))*
                    eisEmbedding (symbol (a.val+3*GaussianShiftedPartition.representative a.val x.val) a.val) *
                      ShortDraftTrace.breveE (ninthCuspFrequency h*
                        eisEmbedding (a.val+3*GaussianShiftedPartition.representative a.val x.val)/eisEmbedding (q*a.val)))) := by
          rw [affineLowerIntegral_sum_translate h h1 q r a.val k _ j n (primaryLower_ne_zero a)
            (primaryLower_primary a) hq hr hh hk v hv s hs,
            affineLowerTerm_fourier_integral q r v hv s _ a.val _ (primaryLower_ne_zero a) hq]
        simp_rw [hinner]
        unfold ramifiedAffineGauss
        simp_rw [mul_assoc]
        rw [tsum_mul_left,tsum_mul_left,tsum_mul_left,tsum_mul_left], show ramifiedAffineGauss h q r a.val= ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q)* cubicUnitGaussSum (3*r^2*h1) a.val by
          have ha := (primaryLower_ne_zero a)
          have hprimary := (primaryLower_primary a)
          rw [show ramifiedAffineGauss h q r a.val= ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q)* (eisEmbedding (symbol r a.val)*eisEmbedding (symbol 3 a.val))*cubicUnitGaussSum k a.val by
              rw [ramifiedAffineGauss,cubicUnitGaussSum,←tsum_mul_left]
              apply tsum_congr
              intro x
              let t := GaussianShiftedPartition.representative a.val x.val
              rw [ramified_symbol_primary_shift_signed j n r a.val t hr hprimary,show symbol (a.val+3*t) a.val=symbol (3*t) a.val from symbol_congr ⟨1,by ring⟩,
                symbol_mul_numerator _ _ _ hprimary, map_mul eisEmbedding (symbol 3 a.val) (symbol t a.val)]
              have hp := affineCusp_phase_identity h h1 q a.val k _ t ha hq hh hk
              grind]
          have hcop := ramified_character_coprime j n r a.val hr hprimary
          have hp := cubicUnitGaussSum_phase_shift k (r^2) a.val ha hprimary ((primary_coprime_three a.val hprimary).symm.mul_left hcop.pow_left)
          rw [show eisEmbedding (symbol (r^2) a.val)*eisEmbedding (symbol (3*r^2) a.val)= eisEmbedding (symbol r a.val)*eisEmbedding (symbol 3 a.val) by
              rw [←map_mul,←symbol_mul_numerator _ _ a.val hprimary,
                show r^2*(3*r^2)=3*r^4 by ring,symbol_mul_numerator _ _ a.val hprimary,
                symbol_pow_numerator _ _ hprimary 4,pow_succ,symbol_cube_of_isCoprime r a.val hprimary hcop,one_mul,map_mul]
              ring] at hp
          have hg := cubicUnitGaussSum_frequency_congr (k*(9*r^2)) (3*r^2*h1) a.val ha (by
              refine ⟨3*r^2*ramifiedAffineParameter j n,?_⟩
              grind)
          grind,
      affineCusp_norm_factor]
    ring
  simp_rw [ha]
  rw [tsum_mul_left]
  congr 1
  rw [←primaryLowerIdealEquiv.symm.tsum_eq,unramifiedCubicGaussSeries]
  apply tsum_congr
  intro I
  change (‖eisEmbedding (CompletedGauss.primaryGenerator I.val)‖^2:ℝ)^(-s)*
    cubicUnitGaussSum (3*r^2*h1) (CompletedGauss.primaryGenerator I.val)=_
  rw [eisEmbedding_norm_sq_eq_absNorm_span,(CompletedGauss.primaryGenerator_spec I.val I.2).1,
    Complex.ofReal_natCast]

end

section
variable (t : Eisˣ) (j : Fin 3)

lemma onceCusp_q_norm :
    ‖eisEmbedding (onceCuspScale t*omega^j.val)‖^2=3 := by
  simp only [onceCuspScale,map_mul,norm_mul,GaussGeneratorTransport.norm_eisEmbedding_unit,
    one_mul,map_pow,norm_pow,show ‖eisEmbedding omega‖=1 by
        let w:Eisˣ:=(omega_primitive.isUnit (by decide)).unit
        rw [←(omega_primitive.isUnit (by decide)).unit_spec]
        exact GaussGeneratorTransport.norm_eisEmbedding_unit w,one_pow,mul_one,ramifiedEmbedding_traceLambda]
  rw [←ramifiedEmbedding_traceLambda,←norm_pow,←map_pow,ramifiedTraceLambda_square]
  norm_num [map_ofNat]

lemma onceCusp_q_absNorm :
    Ideal.absNorm (Ideal.span {onceCuspScale t*omega^j.val})=3 := by
  have h:=onceCusp_q_norm t j
  rw [eisEmbedding_norm_sq_eq_absNorm_span] at h
  exact_mod_cast h

end

section
variable (q : Eis) (hq : q≠0)
include hq

theorem quotient_weighted_period_unfold
    (ψ: Eis⧸Ideal.span {q} →ℂ) (f) (hf:Integrable f) :
    ∑'n:Eis,ψ (Ideal.Quotient.mk (Ideal.span {q}) n)*
      ∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q) =
      (∑'r:Eis⧸Ideal.span {q},ψ r)* ∫z:ℂ,f z := by
  let : Finite (Eis⧸Ideal.span {q}):=finite_quotient_span hq
  let : Fintype (Eis⧸Ideal.span {q}):=Fintype.ofFinite _
  let I:Eis→ℂ:=fun n=>∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q)
  have hinner (r:Eis⧸Ideal.span {q}):
      ∑'n: Ideal.Quotient.mk (Ideal.span {q}) ⁻¹' {r},
        ψ (Ideal.Quotient.mk (Ideal.span {q}) n.val)*I n.val =ψ r* ∫z:ℂ,f z := by
    have heval (n:(Ideal.Quotient.mk (Ideal.span {q}) ⁻¹' {r})):
        Ideal.Quotient.mk (Ideal.span {q}) n.val=r:=n.2
    simp_rw [heval]
    rw [tsum_mul_left,GaussianFiberEquiv.fiber_tsum q hq r (GaussianShiftedPartition.representative q r)
      (GaussianShiftedPartition.representative_spec q r)]
    congr 1
    let b:=3*eisEmbedding (GaussianShiftedPartition.representative q r)/eisEmbedding q
    have he (n:Eis) (z:ℂ):
        z+3*eisEmbedding (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q=
          z+3*eisEmbedding n +b:=by
      dsimp [b]
      simp only [map_add,map_mul]
      field_simp [eisEmbedding_ne_zero hq]
      ;ring
    change ∑'n:Eis,∫z in periodDomain,f (z+3*eisEmbedding
      (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q) =_
    simp_rw [he]
    rw [←integral_eq_period_integrals (fun z=>f _) (hf.comp_add_right b)]
    exact integral_add_right_eq_self f b
  rw [←((show Summable (fun n=>ψ _*I n) by
      apply (((finite_index_period_integrals_summable q hq f hf).norm).mul_left ‖ψ‖).of_norm_bounded
      intro n
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm ψ _) (norm_nonneg _)).hasSum.tsum_fiberwise (Ideal.Quotient.mk (Ideal.span {q})) ).tsum_eq]
  simp_rw [hinner]
  exact tsum_mul_right

theorem character_weighted_period_unfold
    (ψ:AddChar (Eis⧸Ideal.span {q}) ℂ) (f:ℂ→ℂ) (hf:Integrable f) :
    ∑'n:Eis,ψ (Ideal.Quotient.mk (Ideal.span {q}) n)*
      ∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q) =
      if ψ=1 then (Ideal.absNorm (Ideal.span {q}):ℂ)* ∫z:ℂ,f z else 0 := by
  let : Finite (Eis⧸Ideal.span {q}):=finite_quotient_span hq
  let : Fintype (Eis⧸Ideal.span {q}):=Fintype.ofFinite _
  rw [quotient_weighted_period_unfold q hq ψ f hf,tsum_fintype]
  split_ifs with hψ
  · rw [AddChar.sum_eq_card_of_eq_one hψ]
    congr 1
    change (Fintype.card (Eis⧸Ideal.span {q}):ℂ)= Nat.card (Eis⧸Ideal.span {q})
    simp
  · rw [AddChar.sum_eq_zero_of_ne_one hψ,zero_mul]

end

section

open CubicJacobiGlobal

section
variable (q : Eis) (hq : q≠0) (ell : Eis)

def affinePeriodChar : AddChar (Eis⧸Ideal.span {q}) ℂ :=
  (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates q hq).mulShift
    (Ideal.Quotient.mk (Ideal.span {q}) ell)

lemma affinePeriodChar_mk (x) :
    affinePeriodChar q hq ell (Ideal.Quotient.mk (Ideal.span {q}) x)=
      ShortDraftTrace.breveE (eisEmbedding (ell*x)/(eisEmbedding q*eisLam)) := by
  simp only [affinePeriodChar,AddChar.mulShift_apply,←map_mul,eisTraceModChar,
    IdealGaussCRT.traceModChar_mk]

lemma affinePeriodChar_eq_one :
    affinePeriodChar q hq ell=1 ↔ q∣ell := by
  constructor
  · intro h
    by_contra hd
    exact GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive q hq (by
        intro he
        exact hd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he))) h
  · intro hd
    simp [affinePeriodChar,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)]

end

lemma affineCusp_general_weighted_translate (h q r a ell x m:Eis) (j n)
    (hprimary:lambda^2∣a-1) (hq:q≠0)
    (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hell:3*ell=h+ramifiedAffineParameter j n*q*a)
    (z) (v) (s) :
    affineLowerTerm q r z v s a (a+3*(x+a*m))*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)=
      affinePeriodChar q hq ell (Ideal.Quotient.mk (Ideal.span {q}) m)*
        (affineLowerTerm q r (z+3*eisEmbedding m/eisEmbedding q) v s a (a+3*x)*
          ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m/eisEmbedding q))) := by
  let A:=eisEmbedding (ramifiedAffineParameter j n*(a*m))/eisLam/3
  let delta:=3*eisEmbedding m/eisEmbedding q
  have hchar:eisEmbedding (symbol r (a+3*(x+a*m)))=
      eisEmbedding (symbol r (a+3*x))*ShortDraftTrace.breveE A:=by
    have hd:lambda^2∣a+3*x-1:=primary_add_three a x hprimary
    have h:=ramified_symbol_primary_shift_signed j n r (a+3*x) (a*m) hr hd
    grind
  have hden:symbol (a+3*(x+a*m)) a=symbol (a+3*x) a:=
    symbol_congr ⟨3*m,by ring⟩
  have hrow:eisEmbedding (q*a)*z+eisEmbedding (a+3*(x+a*m))=
      eisEmbedding (q*a)*(z+delta)+eisEmbedding (a+3*x):=by
    dsimp [delta]
    simp only [map_add,map_mul,map_ofNat]
    field_simp [eisEmbedding_ne_zero hq]
    ;ring
  have hell':eisEmbedding ell=(eisEmbedding h+eisEmbedding (ramifiedAffineParameter j n)*eisEmbedding q*eisEmbedding a)/3:=by
    apply (eq_div_iff (by norm_num)).mpr
    have he:=congrArg eisEmbedding hell
    simp only [map_mul,map_add,map_ofNat] at he
    linear_combination he
  have hphase:ShortDraftTrace.breveE A*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)=
      affinePeriodChar q hq ell (Ideal.Quotient.mk (Ideal.span {q}) m)*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+delta)):=by
    rw [affinePeriodChar_mk,←show A+ninthCuspFrequency h*delta=eisEmbedding (ell*m)/(eisEmbedding q*eisLam) by
        dsimp [A,delta,ninthCuspFrequency,cuspFrequency]
        simp only [map_mul]
        rw [hell']
        field_simp [eisEmbedding_ne_zero hq,eisLam_ne_zero]
        ring,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold affineLowerTerm
  grind

end

section
variable (h h1 q r : Eis) (j n : ℕ)

lemma affineDenominator_zero (a)
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hh:h=q*h1) (hbase: 3 ∣h+ramifiedAffineParameter j n*q)
    (hfreq:¬ 3 ∣h1+ramifiedAffineParameter j n)
    (v) (hv:0<v) (s) (hs:1<s.re)
    (hsum:Summable (fun d:PrimaryCoprimeDenominator a=>∫z in periodDomain,
      affineLowerTerm q r z v s a.val d.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))) :
    ∑'d:PrimaryCoprimeDenominator a,∫z in periodDomain,
      affineLowerTerm q r z v s a.val d.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =0 := by
  have hdiv:(3:Eis)∣h+ramifiedAffineParameter j n*q*a.val:=by
    have ht:=dvd_add hbase (a.2.mul_left (ramifiedAffineParameter j n*q))
    grind
  obtain ⟨ell,hell⟩:=hdiv
  have hell':3*ell=h+ramifiedAffineParameter j n*q*a.val:=hell.symm
  let e:=(cubicResidueElementEquiv a.val (primaryLower_ne_zero a)).trans (primaryDenominatorEquiv a)
  have hpair:=e.summable_iff.mpr hsum
  change Summable (fun p:CubicUnitResidue a.val×Eis=>∫z in periodDomain,
    affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val p.1.val+a.val*p.2))*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*z)) at hpair
  rw [←e.tsum_eq]
  change ∑'p:CubicUnitResidue a.val×Eis,∫z in periodDomain,
    affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val p.1.val+a.val*p.2))*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =_
  rw [hpair.tsum_prod]
  have hinner (x:CubicUnitResidue a.val):
      ∑'m:Eis,∫z in periodDomain,
        affineLowerTerm q r z v s a.val (a.val+3*(GaussianShiftedPartition.representative a.val x.val+a.val*m))*
          ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =0:=by
    rw [show ∑'m:Eis,∫z in periodDomain,affineLowerTerm q r z v s a.val (a.val+3*(OAI.GaussianShiftedPartition.representative ↑a ↑x +a.val*m))* ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = if q∣ell then (Ideal.absNorm (Ideal.span {q}):ℂ)* ∫z:ℂ,affineLowerTerm q r z v s a.val (a.val+3* OAI.GaussianShiftedPartition.representative ↑a ↑x)*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) else 0 by
        simp_rw [affineCusp_general_weighted_translate h q r a.val ell (OAI.GaussianShiftedPartition.representative ↑a ↑x) _ j n (primaryLower_primary a) hq hr hell',
          integral_const_mul]
        rw [character_weighted_period_unfold q hq _ _ (trace_mul_integrable (fun z=>affineLowerTerm q r z v s a.val (a.val+3* OAI.GaussianShiftedPartition.representative ↑a ↑x))
              (affineLowerTerm_integrable q r v hv s hs a.val _ (primaryLower_ne_zero a) hq) (ninthCuspFrequency h))]
        simp only [affinePeriodChar_eq_one],ite_eq_right (by
          rintro ⟨b,hb⟩
          apply hfreq
          have hh:=dvd_sub ⟨b,(mul_left_cancel₀ hq (show q*(3*b)=q*(h1+ramifiedAffineParameter j n*a.val) by grind)).symm⟩ (a.2.mul_left (ramifiedAffineParameter j n))
          grind)]
  simp only [hinner,tsum_zero]

theorem affineCusp_branch_fourier_masked
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hh:h=q*h1) (hbase: 3 ∣h+ramifiedAffineParameter j n*q)
    (v) (hv:0<v) (s) (hs:1<s.re)
    (hsum:Summable (fun p:UnitLowerData=>∫z in periodDomain,
      affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))) :
    ∑'p:UnitLowerData,∫z in periodDomain,
      affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      if 3 ∣h1+ramifiedAffineParameter j n then
        Ideal.absNorm (Ideal.span {q}) * (‖eisEmbedding q‖^2:ℝ) ^(-s)*
          (v ^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
            ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding q)*
              unramifiedCubicGaussSeries s (3*r^2*h1) else 0 := by
  split_ifs with hfreq
  · exact affineCusp_branch_fourier h h1 q r j n hq hr hh hfreq v hv s hs hsum
  · rw [hsum.tsum_sigma]
    simp only [affineDenominator_zero h h1 q r j n _ hq hr hh hbase hfreq v hv s hs
      (hsum.sigma_factor _),tsum_zero]

end

theorem diagonal_once_eisenstein_fourier (u t:Eisˣ) (j:Fin 3→ℕ) (h:Eis) (h1:Fin 3→Eis)
    (hr:∀l,(↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=omega^ j l *ramifiedTraceLambda ∨
      ↑u⁻¹ ^2*(onceCuspScale t*omega^l.val)=-(omega^ j l *ramifiedTraceLambda))
    (hh:∀l,h= onceCuspScale t*omega^l.val *h1 l)
    (hbase:∀l,(3:Eis)∣h+ramifiedAffineParameter (j l) 1*(onceCuspScale t*omega^l.val))
    (v) (hv:0<v) (s) (hs:2<s.re) :
    ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*upperSection z v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      ∑l:Fin 3,if 3 ∣h1 l+ramifiedAffineParameter (j l) 1 then
        3 * 3 ^(-s)*(v ^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
          ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (onceCuspScale t*omega^l.val))*
            unramifiedCubicGaussSeries s
              (3*(↑u⁻¹ ^2*(onceCuspScale t*omega^l.val))^2*h1 l) else 0 := by
  have hsum:=show HasSum (fun p:OnceRamifiedData=>∫z in periodDomain, affineLowerTerm (onceCuspScale t*omega^p.1.val) ((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^p.1.val)) z v s p.2.1.val p.2.2.val.val* ShortDraftTrace.breveE (- ninthCuspFrequency h *z)) (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)* integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*upperSection z v hv) s* ShortDraftTrace.breveE (- ninthCuspFrequency h *z)) by
      apply ((diagonalOnceCuspIndex u t).hasSum_iff.mpr
            (hasSum_integral_fixed_left_Eisenstein
              (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix (onceCuspScale t)))
              v hv s (ninthCuspFrequency h) hs)).congr_fun
      intro p
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by dsimp only; rw [mul_assoc,diagonal_once_summand])
  rw [←hsum.tsum_eq,hsum.summable.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro l hl
  simpa only [onceCusp_q_norm,onceCusp_q_absNorm,Nat.cast_ofNat,Complex.ofReal_ofNat] using affineCusp_branch_fourier_masked h (h1 l) (onceCuspScale t*omega^l.val)
        ((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)) (j l) 1 (mul_ne_zero (onceCusp_scale_ne_zero t)
              (pow_ne_zero _ (omega_primitive.isUnit (by decide)).ne_zero))
          (by grind) (hh l) (hbase l) v hv s (by linarith)
            (hsum.summable.prod_factor l)
