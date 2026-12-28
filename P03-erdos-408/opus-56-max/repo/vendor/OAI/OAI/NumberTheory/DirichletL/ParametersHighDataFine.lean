module

public import OAI.NumberTheory.DirichletL.ParametersHighData

public section

namespace OAI.SevenEighths.Parameters

theorem exists_high_data_fine (Δ)(hΔ:0<Δ)(mesh:ℝ→ℝ)
    (hmesh:∀t:ℝ,0<t→0<mesh t):
    ∃D:HighData Δ,∀j,D.ell j≤mesh D.t/200 :=by
  obtain ⟨t,ht,htΔ,ht1,_,_,hgeo,hdtop,ht3,hω,hωΔ,hhigh,hallow⟩ := show ∃ t : ℝ,0<t ∧ t<Δ/4 ∧ t≤1/100000000 ∧ (0:ℝ)<1/200 ∧ (1/200:ℝ)<1/100 ∧ (13/16:ℝ)+t+2*t≤7/8 ∧ (7/8:ℝ)≤37/42 ∧ t≤3/16 ∧ 0<Δ-t/4 ∧ Δ-t/4<Δ ∧ (3/16+Δ-t+t/8+t/8 : ℝ)≤3/16+(Δ-t/4) ∧ ∀N : ℕ,∃allowance : ℝ,0<allowance ∧ ∀ε e eps : ℝ,0≤ε → ε≤allowance → 0≤e → e≤allowance → 0≤eps → eps≤allowance → 159*ε+t+t+7*t≤1/32 ∧ 13/16 *(159*ε+t+t+7*t)+2*t+ 3/2 *(2*t)+ (26*e+(N+8)*eps+t+t/6)+(t+t+t)+t≤49/440640 by
      let t := min (Δ/8) (1/100000000)
      have ht : 0<t := by positivity
      have htΔ : t≤Δ/8 := min_le_left _ _
      have ht1 : t≤1/100000000 := min_le_right _ _
      refine ⟨t,ht,by linarith,ht1,by norm_num,by norm_num,by linarith,
        by norm_num,by linarith,by linarith,by linarith,by linarith,?_⟩
      intro N
      let allowance := t/(N+2000)
      have ha0 : allowance≤t/2000 := div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
      have hap : allowance*(N+2000)=t := by grind
      refine ⟨allowance,div_pos ht (by positivity),?_⟩
      intro ε e eps hε hεa he hea heps hepsa
      have het : 2000*e≤t := by linarith
      have hepsN : ((N:ℝ)+2000)*eps≤t := by
        nlinarith
      grind
  obtain ⟨N,hN,ell,rmin,hr,hell,hsum,hbounds,_⟩ :=
    exists_physical_slot_lengths (1/200) (7/8) (min t (mesh t)) t (by norm_num) (by norm_num)
      (lt_min ht (hmesh t ht)) ht
  obtain ⟨allowance,ha,hbud⟩ := hallow N
  let small := min allowance (t/(N+2000))
  have hsa : small≤allowance := min_le_left _ _
  have hst : small≤t/(N+2000) := min_le_right _ _
  have hst0 : small≤t/2000 := hst.trans
    (div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith))
  let ellMin := 7/8 *rmin
  obtain ⟨ε,e,κ,cost,τ₀,hε,hε1,hεgap,hεa,he,he1,heell,hea,hκ,hκ1,hcost,
    hdet,hphase,_,_,_,_,_⟩ :=
    exists_detector_scales t rmin t (1/200) t ellMin small 0
      ht.le hr ht (by norm_num) ht (by positivity) (lt_min ha (div_pos ht (by positivity))) (by norm_num)
  let eps := small/2
  have heps : 0<eps := by positivity
  have hepss : eps≤small := by grind
  have heps1 : eps≤1 := by grind
  have hbud' := hbud ε e eps hε.le (hεa.trans hsa) he.le (hea.trans hsa)
    heps.le (hepss.trans hsa)
  have heN : (N+2000)*eps≤t := by
    have h := (le_div_iff₀ (by positivity)).mp (hepss.trans hst)
    grind
  let sigma := min (t/2) (ellMin/4)
  have hst2 : sigma≤t/2 := min_le_left _ _
  have hsell : sigma≤ellMin/4 := min_le_right _ _
  refine ⟨{
    t:=t,N:=N,ell:=ell,rmin:=rmin,ε:=ε,e:=e,κ:=κ,cost:=cost,eps:=eps,sigma:=sigma
    t_pos:=ht,t_delta:=htΔ,t_small:=ht1,slots_pos:=hN,slots_injective:=hell,slots_sum:=hsum
    slots_bounds:=fun j=>⟨(hbounds j).1,(hbounds j).2.1,(hbounds j).2.2.2⟩
    rmin_pos:=hr,epsilon_pos:=hε,epsilon_small:=hε1,epsilon_gap:=hεgap
    e_pos:=he,e_small:=he1,kappa_pos:=hκ,kappa_small:=hκ1,cost_pos:=hcost
    eps_pos:=heps,eps_small:=heps1,sigma_pos:=(by positivity),detector_budget:=by grind
    phase_budget:=hphase,count_budget:=hbud'.1,central_budget:=hbud'.2
    geometric_budget:=by grind
    principal_budget:=by grind
    window_budget:=by grind
    floor_budget:=by grind
    high_saving:=by grind
    height_choice:=?_ },?_⟩
  · intro J hJ
    let τ := min (1/200 *cost/16) (min (1/800) (t/(4*(J+7))))
    have htau : 0<τ := by positivity
    have hτc : τ≤ 1/200 *cost/16 := min_le_left _ _
    have hτJ : τ*(4*(J+7))≤t := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hprodeps := mul_le_mul_of_nonneg_left heps1 htau.le
    refine ⟨τ,htau,by grind,by grind,
      by grind,by grind,
      by grind⟩
  · intro j
    calc
      _≤_:=(hbounds j).2.2.1
      _≤_:=mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _=_:=by ring
