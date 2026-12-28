module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceScalarBounds

public section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceScalarReserve

open CenteredMomentEnergyState CenteredMomentNaturalRowSource CenteredMomentEnergyReferenceScalarBounds

theorem ledger_bound (Mcap Bmask bΦ L d saving ε)
    (hM:0≤Mcap)(_hB:0≤Bmask)(hL:0≤L)(hd:0<d)
    (hmain:d*(Bmask+Mcap+2)≤ε)
    (herror:Bmask*d+Mcap*(2*d)-2*saving+5*Mcap/4≤ε):
    ∃C:ℝ,0<C ∧ ∀Z:ℝ,1≤Z → ∀s:NaturalState Z Bmask bΦ,s.width≤Mcap →
      ∀(α:Type*)[Fintype α](w:α→ℝ), ∑i,w i ≤Mcap →
      s.puncture.radical.absNorm ^d*
        (Z^(s.width+d)+
         max 1 (fixedConductorFactor *bΦ*Z^s.width) ^d*
           (1+2*(L*Real.log Z))*Z^(s.width+d)+
         max 1 (fixedConductorFactor *bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
           max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i) ≤C*Z^(s.width+ε) :=by
  let A:ℝ:=max 1 (fixedConductorFactor*bΦ)
  let B:ℝ:=1+2*L/d
  refine ⟨1+A^d*B+A^(2*d),by positivity,?_⟩
  intro Z hZ s hs α inst w hw
  have hz := zero_lt_one.trans_le hZ
  have hlog:0≤Real.log Z:=Real.log_nonneg hZ
  have hr:=radical_power s d hd.le
  have hc:=conductor_power s Mcap d hs hd.le
  have hc₂:=conductor_power s Mcap (2*d) hs (by positivity)
  have hl:=log_interval Z L d hZ hL hd
  have hm:=show max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i ≤Z^(s.width+5*Mcap/4) by
      have hz := zero_lt_one.trans_le s.base_ge_one
      calc
        _≤Z^s.width*Z^(Mcap/4)*Z^Mcap:=by
          apply mul_le_mul (mul_le_mul (by
              rw [s.scale_eq]
              apply max_le (Real.one_le_rpow s.base_ge_one s.width_nonneg)
              apply Real.rpow_le_rpow_of_exponent_le s.base_ge_one
              exact le_add_of_nonneg_right s.character_nonneg)
            (Real.rpow_le_rpow_of_exponent_le s.base_ge_one (by linarith))
            (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hz.le _))
            (by
                have hZ := s.base_ge_one
                rw [←Real.rpow_sum_of_pos (zero_lt_one.trans_le hZ)]
                gcongr)
            (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg hz.le _)) (by positivity)
        _=Z^(s.width+5*Mcap/4):=by rw [←Real.rpow_add hz,←Real.rpow_add hz];ring
  have hdirect:s.puncture.radical.absNorm^d*Z^(s.width+d)≤Z^(s.width+ε):=by
    calc
      _≤_:=mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hz.le _)
      _=Z^(s.width+d*(Bmask+1)):=by rw [←Real.rpow_add hz];ring
      _≤_:=Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith)
  have hreflect:(s.puncture.radical.absNorm:ℝ)^d*
      (max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^d*
        (1+2*(L*Real.log Z))*Z^(s.width+d))≤A^d*B*Z^(s.width+ε):=by
    calc
      _≤Z^(Bmask*d)*(A^d*Z^(Mcap*d)*(B*Z^d)*Z^(s.width+d)):=by
        gcongr
      _=A^d*B*Z^(s.width+d*(Bmask+Mcap+2)):=by
        calc
          _=A^d*B*(Z^(Bmask*d)*Z^(Mcap*d)*Z^d*Z^(s.width+d)):=by ring
          _=_:=by simp only [←Real.rpow_add hz];ring
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
  have herrorTerm:(s.puncture.radical.absNorm:ℝ)^d*
      (max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
        max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i)≤A^(2*d)*Z^(s.width+ε):=by
    calc
      _=(s.puncture.radical.absNorm:ℝ)^d*
        (max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
          (max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i)):=by ring
      _≤Z^(Bmask*d)*(A^(2*d)*Z^(Mcap*(2*d))*Z^(-2*saving)*Z^(s.width+5*Mcap/4)):=by
        gcongr
      _=A^(2*d)*Z^(s.width+(Bmask*d+Mcap*(2*d)-2*saving+5*Mcap/4)):=by
        calc
          _=A^(2*d)*(Z^(Bmask*d)*Z^(Mcap*(2*d))*Z^(-2*saving)*Z^(s.width+5*Mcap/4)):=by ring
          _=_:=by simp only [←Real.rpow_add hz];ring
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
  grind

theorem exists_reference_reserve (rho ε Mcap Bmask bΦ)
    (hrho:0<rho)(hε:0<ε)(hM:0≤Mcap)(hB:0≤Bmask):
    ∃d xi saving L C:ℝ,0<d ∧ 0<xi ∧ 0<saving ∧ 0<C ∧
      xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧
      ∀Z:ℝ,1≤Z → ∀s:NaturalState Z Bmask bΦ,s.width≤Mcap →
      ∀(α:Type*)[Fintype α](w:α→ℝ), ∑i,w i ≤Mcap →
      s.puncture.radical.absNorm ^d*
        (Z^(s.width+d)+
         max 1 (fixedConductorFactor *bΦ*Z^s.width) ^d*
           (1+2*(L*Real.log Z))*Z^(s.width+d)+
         max 1 (fixedConductorFactor *bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
           max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i) ≤C*Z^(s.width+ε) :=by
  let d:=ε/(4*(Bmask+Mcap+2))
  let xi:=rho/100
  let saving:=2*Mcap+Bmask*d+2*Mcap*d+1
  let L:=Mcap+Bmask+xi+1
  have hd:0<d:=by positivity
  have hsave:0<saving:=by positivity
  have hL:0≤L:=by positivity
  have herror:Bmask*d+Mcap*(2*d)-2*saving+5*Mcap/4≤ε:=by
    linarith
  obtain ⟨C,hC,hledger⟩:=ledger_bound Mcap Bmask bΦ L d saving ε hM hB hL hd (by
      dsimp only [d]
      field_simp
      nlinarith) herror
  exact ⟨d,xi,saving,L,C,hd,by positivity,hsave,hC,le_rfl,by linarith,hledger⟩
