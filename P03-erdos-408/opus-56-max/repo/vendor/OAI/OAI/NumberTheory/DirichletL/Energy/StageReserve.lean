module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceScalarReserve

public section

namespace OAI.SevenEighths.CenteredMomentEnergyStageReserve

open CenteredMomentEnergyState CenteredMomentNaturalRowSource CenteredMomentEnergyReferenceScalarReserve

theorem exists_separated_reference_reserve (rho ε Mcap Bmask bΦ)
    (hrho:0<rho)(hε:0<ε)(hM:0≤Mcap)(hB:0≤Bmask):
    ∃d xi saving L C:ℝ,0<d ∧ 0<xi ∧ 0<saving ∧ 0<C ∧
      xi≤rho/100 ∧ Mcap+Bmask+xi≤L ∧
      ∀e:ℝ,0≤e → ∀Z:ℝ,1≤Z → ∀s:NaturalState Z Bmask bΦ,s.width≤Mcap →
      ∀(α:Type*)[Fintype α](w:α→ℝ), ∑i,w i ≤Mcap →
      s.puncture.radical.absNorm ^d*(
        Z^(s.width+e)+
        max 1 (fixedConductorFactor *bΦ*Z^s.width) ^d*
          (1+2*(L*Real.log Z))*Z^(s.width+e)+
        max 1 (fixedConductorFactor *bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
          max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i)≤
        C*Z^(s.width+e+ε) :=by
  obtain ⟨d,xi,saving,L,C,hd,hxi,hs,hC,hxr,hL,hledger⟩:=
    exists_reference_reserve rho ε Mcap Bmask bΦ hrho hε hM hB
  refine ⟨d,xi,saving,L,C,hd,hxi,hs,hC,hxr,hL,?_⟩
  intro e he Z hZ s hwidth α _ w hw
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hze:1≤Z^e:=Real.one_le_rpow hZ he
  have hp:Z^(s.width+e)≤Z^e*Z^(s.width+d):=by
    rw [←Real.rpow_add hz]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  let A:ℝ:= max 1 (fixedConductorFactor*bΦ*Z^s.width) ^d*(1+2*(L*Real.log Z))
  let B:ℝ:= max 1 (fixedConductorFactor*bΦ*Z^s.width) ^(2*d)*Z^(-2*saving)*
          max 1 s.radial.scale*Z^(s.width/4)* ∏i,Z^ w i
  have hLp:0≤L:=by linarith
  have hlog:0≤Real.log Z:=Real.log_nonneg hZ
  have hB0:0≤B:=by positivity
  have hrad:0≤(s.puncture.radical.absNorm:ℝ)^d:=by positivity
  have hh':=(mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hp (show 0≤A by
          positivity))) (show B≤Z^e*B by nlinarith)) hrad)
  have hend:=mul_le_mul_of_nonneg_left (hledger Z hZ s hwidth α w hw)
    (Real.rpow_nonneg hz.le e)
  calc
    _≤Z^e*((s.puncture.radical.absNorm:ℝ)^d*(Z^(s.width+d)+A*Z^(s.width+d)+B)):=by
      grind
    _≤_:=by
      exact hend
    _=_:=by
      rw [mul_left_comm,←Real.rpow_add hz]
      congr 2
      ring
