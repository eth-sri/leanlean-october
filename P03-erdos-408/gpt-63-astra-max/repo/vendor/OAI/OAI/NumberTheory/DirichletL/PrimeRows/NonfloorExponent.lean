module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open Filter HeckeFamily HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorWitnessRows
open HeckeDetectorClassBudget

lemma eventually_all_rpow_ge {P : ℝ→Prop} (hP : ∀ᶠU in atTop,P U)
    (dmin : ℝ) (hdmin : 0<dmin) :
    ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → P (Z^d) := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1 hP
  filter_upwards [(tendsto_rpow_atTop hdmin |>.eventually <| eventually_ge_atTop A),eventually_ge_atTop (1:ℝ)] with Z hZ hZ1
  intro d hd
  exact hA _ <| hZ.trans <| Real.rpow_le_rpow_of_exponent_le hZ1 hd

lemma source_count_frequency_eventually (n : ℕ) (dmax τ h : ℝ)
    (hdmax : 0<dmax) (hτ : 0<τ) (hh : τ<h) :
    ∀ᶠZ : ℝ in atTop,∀d : ℝ,d≤dmax → ∀i : ℕ,i≤n →
      2*Real.pi*(Z^d)^(τ/(2*dmax))+(3*i:ℕ)*Z^τ≤Z^h := by
  have hC := HeckeDyadic.constant_absorbed_eventually
    (2*Real.pi+3*(n:ℝ)) (h-τ) <| by linarith
  filter_upwards [hC,eventually_ge_atTop (1:ℝ)] with Z hC hZ
  intro d hd i hi
  have hZp := zero_lt_one.trans_le hZ
  have hp : (Z^d)^(τ/(2*dmax))≤Z^τ := by
    rw [←Real.rpow_mul hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ <| by
      have h1 := mul_le_mul_of_nonneg_right hd <| show 0≤τ/(2*dmax) by positivity
      have h2 : dmax*(τ/(2*dmax))=τ/2 := by field_simp
      rw [h2] at h1
      linarith
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  exact le_trans
    (by push_cast; nlinarith [Real.pi_pos,Real.rpow_pos_of_pos hZp τ])
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hC <| Real.rpow_nonneg hZp.le _) <| by rw [←Real.rpow_add hZp];simp

lemma source_fiberConstant_bound (C K Z heightCost momentCost : ℝ)
    (hC : 0≤C) (hZ : 1≤Z) (hh : 0≤heightCost) :
    fiberConstant (C*Z^momentCost) (Z^heightCost) K ≤
      384*max 1 K*C*Z^(heightCost+momentCost) := by
  have hp := Real.one_le_rpow hZ hh
  have hZp := zero_lt_one.trans_le hZ
  unfold fiberConstant
  calc
    _ ≤ 192*(2*Z^heightCost)*(C*Z^momentCost)*max 1 K := by gcongr;linarith
    _ = _ := by rw [Real.rpow_add hZp];ring

lemma source_dyadic_cost_eventually (dmin dmax loss : ℝ)
    (hdmin : 0<dmin) (hdmax : 0<dmax) (hl : 0<loss) :
    ∃K : ℝ,0≤K ∧ ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → d≤dmax →
      (dyadicLength <| Z^d:ℝ)^2≤K*Z^loss := by
  obtain ⟨K,hK,hbound⟩ := dyadic_cost_eventually (loss/dmax) <| by positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_all_rpow_ge hbound dmin hdmin,eventually_ge_atTop (1:ℝ)] with Z hb hZ
  intro d hd hd'
  apply hb d hd |>.trans
  apply mul_le_mul_of_nonneg_left _ hK
  rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le]
  apply Real.rpow_le_rpow_of_exponent_le hZ
  simpa only [mul_div_cancel₀ _ hdmax.ne'] using (mul_le_mul_of_nonneg_right hd' <| show 0≤loss/dmax by positivity)

lemma source_count_prefactor_eventually {Label : Type*} [Fintype Label]
    (N : ℕ) (dmin dmax logCost heightCost momentCost binWidth K₀ : ℝ)
    (hdmin : 0<dmin) (hdmax : 0<dmax) (hl : 0<logCost)
    (hh : 0≤heightCost) (_hb : 0<binWidth) :
    ∃K : ℝ,0<K ∧ ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → d≤dmax →
      ∀(C a ε tstar T allowance : ℝ) (i : ℕ),0≤C → a≤1 →
      ∀{M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Slot : Type*}
        (B : Batch M H Label Slot (Z^d) a ε tstar T allowance i),
      B.slots.card≤N → B.binWidth=binWidth →
      (Fintype.card Label:ℝ)*(dyadicLength <| Z^d:ℝ)^2*
        fiberConstant (C*Z^momentCost) (Z^heightCost) K₀*(Fintype.card B.Bin:ℝ) ≤
      K*C*Z^(logCost+heightCost+momentCost) := by
  obtain ⟨L,hL,hbound⟩ := source_dyadic_cost_eventually dmin dmax logCost hdmin hdmax hl
  let A : ℝ := (alphabetBound binWidth : ℕ)^N
  let K := (Fintype.card Label:ℝ)*L*(384*max 1 K₀)*A
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with Z hbound hZ
  intro d hd hd' C a ε tstar T allowance i hC ha M H Slot B hslots hbin
  have hbin' : (Fintype.card B.Bin:ℝ)≤A := by
    have h1 := bin_card_le B.slots ((2*a-1)/2) B.binWidth (by linarith) B.binWidth_pos
    rw [hbin] at h1
    change (Fintype.card <| HeckeDetectorFiberPartition.BinLabel B.slots ((2*a-1)/2) B.binWidth:ℝ)≤A
    rw [hbin]
    dsimp only [A]
    exact_mod_cast h1.trans <| Nat.pow_le_pow_right (by unfold alphabetBound;omega) hslots
  have hf := source_fiberConstant_bound C K₀ Z heightCost momentCost hC hZ hh
  have hf0 : 0≤fiberConstant (C*Z^momentCost) (Z^heightCost) K₀ := by unfold fiberConstant; positivity
  calc
    _ ≤ (Fintype.card Label:ℝ)*(L*Z^logCost)*
        (384*max 1 K₀*C*Z^(heightCost+momentCost))*A := by
      gcongr
      exact hbound d hd hd'
    _ = K*C*Z^(logCost+heightCost+momentCost) := by
      simp only [Real.rpow_add <| zero_lt_one.trans_le hZ]
      ring
  gcongr;linarith

open scoped ContDiff

def adaptiveRowExponent (δ q Δ ε εm slotMesh ν : ℝ) : ℝ :=
  if δ≤5/6 then Endpoint.balancedRowCount δ (1/2-q/δ)+Δ/4+159*ε+εm+slotMesh+7*ν
  else 1-δ+78*ε+εm

lemma adaptive_mixed_saving (N : ℕ) (a q Δ ε εm slotMesh ν ζ μ v d e eps loss mesh overhead saving : ℝ)
    (ha : 1/2<a) (ha' : a≤1) (hq : 0≤q) (hq' : q≤(2*a-1)/2)
    (hΔ : 0≤Δ) (hΔ' : Δ≤1/8) (hε : 0≤ε) (hεm : 0≤εm)
    (hslot : 0≤slotMesh) (hν : 0≤ν)
    (hcount : 159*ε+εm+slotMesh+7*ν≤1/32)
    (hζ : 0≤ζ) (hζ' : ζ≤3/16) (hv : v≤13/16+ζ)
    (hμ : 0≤μ) (hdv : d-v≤μ) (he : 0≤e) (heps : 0≤eps)
    (hbudget : 13/16*(159*ε+εm+slotMesh+7*ν)+2*ζ+3/2*μ+
      (26*e+(N+8)*eps+loss+mesh/6)+overhead+saving≤49/440640) :
    mixedSourceExponent a v d (adaptiveRowExponent (2*a-1) q Δ ε εm slotMesh ν) q+
      ProbeCentralExponent.realLoss N v e eps loss mesh+overhead≤3/16+Δ-saving := by
  have hδ : 0<2*a-1 := by linarith
  have hx := div_nonneg hq hδ.le
  have hl : 0≤159*ε+εm+slotMesh+7*ν := by positivity
  have haeq : (1+(2*a-1))/2=a := by ring
  have hr := ProbeCentralExponent.realLoss_bound N v e eps loss mesh (by linarith) he heps
  by_cases hd : 2*a-1≤5/6
  · have hb := balanced_mixed_saving (2*a-1) (q/(2*a-1)) Δ (159*ε+εm+slotMesh+7*ν)
      ζ μ v d (ProbeCentralExponent.realLoss N v e eps loss mesh+overhead) saving
      hδ.le hd hx (div_le_iff₀ hδ |>.mpr <| by linarith) hΔ hΔ' hl hcount hζ hv hμ hdv <| by linarith
    rw [haeq,mul_div_cancel₀ q hδ.ne'] at hb
    simpa only [adaptiveRowExponent,ite_eq_left hd,add_assoc] using hb
  · have hh := high_mixed_margin (2*a-1) q Δ (78*ε+εm) ζ μ v d
      (le_of_lt <| lt_of_not_ge hd) (by linarith) hq' (by positivity) (by linarith)
      hζ hv hμ hdv
    rw [haeq] at hh
    simp only [adaptiveRowExponent,ite_eq_right hd]
    simp only [add_assoc] at hh ⊢
    linarith

lemma central_class_exponent_identity (N : ℕ) (a v d R q e eps loss mesh overhead : ℝ) :
    25/48*a-181/300+105/8*e+
      (overhead+d*R+v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6)=
    mixedSourceExponent a v d R q+ProbeCentralExponent.realLoss N v e eps loss mesh+overhead := by
  unfold mixedSourceExponent ProbeCentralExponent.sourceExponent ProbeCentralExponent.realLoss
  ring

end OAI.SevenEighths.ProbeHighRowFamily
