module

public import OAI.NumberTheory.DirichletL.Moments.CommonHeightEnvelope
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialSource
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialCost
public import OAI.NumberTheory.DirichletL.Moments.RadialPointwiseUniform

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentCommonLiveFrozen

open CenteredMomentCommonRadialSource CenteredMomentCommonRadialData CenteredMomentCommonRadialCost CenteredMomentRadialEligibleEnergy CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CanonicalQuadraticSieve CenteredMomentCommonRadialPointwise CenteredMomentCommonRawScale CenteredMomentCommonRawCost CenteredMomentSourceLiveColumn CenteredMomentHeckeColumnWindow CenteredMomentRestrictedSourceNormalization CenteredMomentSecondLiveEnergy

local notation "O" => ActualEisensteinCubic.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma source_mask_energy (keep) (Q) (C L)
    (c f:Ideal O→ℂ) (W) (K):
    CenteredMomentRestrictedSource.sourceRestrictedEnergy keep Q
      (fun I=>if IsCoprime C I ∧ L∣I then c I else 0) f W K =
    CenteredMomentRestrictedSource.sourceRestrictedEnergy keep Q
      (fun I=>if IsCoprime C I then c I else 0)
      (fun I=>(if L∣I then 1 else 0)*f I) W K := by
  unfold CenteredMomentRestrictedSource.sourceRestrictedEnergy
  grind

theorem actual_common_source_pointwise (lo hi:ι→ℝ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      ∀(r:Radial) (C:Ideal O) (hC:Supported C) (R seed L:Ideal O),seed∣C → Squarefree L →
      ∀E Z:ℝ,0≤E → 1<Z → (Ideal.absNorm C:ℝ)≤Z^B → (Ideal.absNorm L:ℝ)≤Z^B →
      (∀b:actualAllocations s.pools C,frozenCoefficient b.val C R s.ν s.W s.P≠0 → ∀a∈(commonData s C R b).toSource.active L,
        childEnergy (commonData s C R b) r L a≤E) →
      sourceEnergy s r C hC R seed L≤C0*Z^δ*(profileCost s*E)/
        ((Ideal.absNorm C:ℝ)*Ideal.absNorm L) := by
  obtain ⟨C₁,hC₁,hchild⟩:=show ∃C:ℝ,0<C ∧ ∀(J:Finset ι) (s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data J),(∀i:J,s.lo i=lo i) → (∀i:J,s.hi i=hi i) → ∀(r:Radial) (D:Ideal O),Squarefree D → ∀E Z:ℝ,0≤E → 1<Z → (Ideal.absNorm D:ℝ)≤Z^B → (∀a∈s.toSource.active D,childEnergy s r D a≤E) → energy s r D≤C*Z^(δ/2)*(s.profileFactor*E)/(Ideal.absNorm D:ℝ) by
      let ε:ℝ:= δ/2 /(2*(B+1))
      have hε:0<ε:=by positivity
      obtain ⟨C,hC,hbound⟩:=show ∃C:ℝ,0<C ∧ ∀J:Finset ι,OAI.SevenEighths.CenteredMomentRadialPointwiseUniform.Bound J C ε by
          have he (J:Finset ι):∃C:ℝ,0<C ∧ OAI.SevenEighths.CenteredMomentRadialPointwiseUniform.Bound J C ε:=
            by
                have hι : Fintype.card (↥J)≤ Fintype.card ι := (by simpa using Finset.card_le_univ J)
                obtain ⟨C₁,hC₁,henergy⟩:=show ∃C:ℝ,0<C ∧ ∀(s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data (↥J)) (r:Radial),∀D:Ideal O,Squarefree D → ∀E:ℝ,0≤E → (∀a∈s.toSource.active D,childEnergy s r D a≤E) → energy s r D≤C*(Ideal.absNorm D:ℝ)^ε*s.profileFactor*E* ∑a∈s.toSource.active D,1/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P by
                    obtain ⟨C,hC,hbound⟩:=show ∃C:ℝ,0<C ∧ ∀s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data (↥J),∀D:Ideal O,Squarefree D → ∀E:ℝ,0≤E → (∀a∈s.toSource.active D,s.childEnergy D a≤E) → s.energy D≤C*(Ideal.absNorm D:ℝ)^ε*s.profileFactor*E* ∑a∈s.toSource.active D,1/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P by
                        obtain ⟨C,hC,hbound⟩:=show ∃ C : ℝ,0 < C ∧ ∀ (η : OAI.SevenEighths.HeckeFamily.Character) (m A : O) (t : ℝ) (S : ↥J → Finset (Ideal O)),(∀ i,∀ I∈S i,Prime I) → ∀ (β : ↥J → Ideal O → ℂ) (M P : ↥J → ℝ),(∀ i,0 ≤ M i) → (∀ i,0 < P i) → (∀ i,∀ I∈S i,‖β i I‖ ≤ M i) → ∀ (D : Ideal O),Squarefree D → ∀ (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ), Function.support W₁ ⊆ Set.Iic b₁ → Function.support W₂ ⊆ Set.Iic b₂ → 0 < X₁ → 0 < X₂ → 0 < Y₁ → 0 < Y₂ → X₁*X₂=T → Y₁*Y₂=T → ∀ (rows : Finset O) (ω : O → ℝ),(∀ z∈rows,0 ≤ ω z) → ∑ z∈rows,ω z*‖(Real.sqrt (T*∏ i,P i):ℂ)⁻¹* OAI.SevenEighths.CenteredMomentDivisorRowEnergy.maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤ C*(Ideal.absNorm D:ℝ)^ε* ∑ a ∈ OAI.SevenEighths.CenteredMomentActiveAllocation.activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂, 2*(max 1 b₁*max 1 b₂) *(∏ i∈OAI.SevenEighths.CenteredMomentDivisorRaw.frozenIndices D a,M i)^2/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a P * ∑ z∈rows,ω z* (‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2+ ‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow η m A z t S β P D a W₁ W₂ Y₁ Y₂‖^2) by
                            obtain ⟨C,hC,hbase⟩ := show ∃ C : ℝ,0 < C ∧ ∀ (η : OAI.SevenEighths.HeckeFamily.Character) (m A : O) (t : ℝ) (S : ↥J → Finset (Ideal O)) (β : ↥J → Ideal O → ℂ) (D : Ideal O),Squarefree D → ∀ (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ), Function.support W₁ ⊆ Set.Iic b₁ → Function.support W₂ ⊆ Set.Iic b₂ → 0 < X₁ → 0 < X₂ → 0 < Y₁ → 0 < Y₂ → ∀ (rows : Finset O) (ω : O → ℝ),(∀ z ∈ rows,0 ≤ ω z) → ∑ z ∈ rows,ω z*‖OAI.SevenEighths.CenteredMomentDivisorRowEnergy.maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤ C*(Ideal.absNorm D:ℝ)^ε* ∑ a ∈ OAI.SevenEighths.CenteredMomentActiveAllocation.activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂, ∑ z ∈ rows,ω z*‖OAI.SevenEighths.CenteredMomentDivisorRows.allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 by
                                obtain ⟨C,hC,hbase⟩:=OAI.SevenEighths.CenteredMomentDivisorRowEnergy.actual_allocated_energy (ι:=(↥J)) (Fintype.card ι) hι ε hε
                                refine ⟨C,hC,?_⟩
                                intro η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂ rows ω hω
                                apply (hbase η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂ rows ω hω).trans_eq
                                congr 1
                                symm
                                apply Finset.sum_subset (Finset.subset_univ _)
                                intro a ha hn
                                simp only [OAI.SevenEighths.CenteredMomentActiveAllocation.inactive_zero η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂ a hn,norm_zero,zero_pow (by norm_num:2≠0),mul_zero,Finset.sum_const_zero]
                            refine ⟨C,hC,?_⟩
                            intro η m A t S hS β M P hM hP hβ D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ T
                              hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ hX hY rows ω hω
                            have htotal : 0 < T*∏ i,P i := mul_pos (by nlinarith) (Finset.prod_pos (fun i _ => hP i))
                            have hh := hbase η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂
                              hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ rows (fun z => ω z/(T*∏ i,P i))
                              (fun z hz => div_nonneg (hω z hz) htotal.le)
                            have he (z : O) (x : ℂ) : ω z/(T*∏ i,P i) *‖x‖^2 =
                                ω z*‖(Real.sqrt (T*∏ i,P i):ℂ)⁻¹*x‖^2 := by
                              rw [OAI.SevenEighths.CenteredMomentDivisorRawEnergy.normalized_norm_sq _ htotal]
                              ring
                            simp_rw [he] at hh
                            apply hh.trans
                            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                            apply Finset.sum_le_sum
                            intro a ha
                            rw [Finset.mul_sum]
                            apply Finset.sum_le_sum
                            intro z hz
                            have hb := mul_le_mul_of_nonneg_left
                              (show ‖(Real.sqrt (T*∏ i,P i):ℂ)⁻¹* OAI.SevenEighths.CenteredMomentDivisorRows.allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤ 2*(max 1 b₁*max 1 b₂) *(∏ i∈OAI.SevenEighths.CenteredMomentDivisorRaw.frozenIndices D a,M i)^2/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a P * (‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2+ ‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow η m A z t S β P D a W₁ W₂ Y₁ Y₂‖^2) by
                                  have hT : 0 < T := by nlinarith
                                  have hN (j : Fin 2) : (0:ℝ) < Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a j) := by
                                    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                                      (OAI.SevenEighths.CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a (Sum.inr j)))
                                  have hx : X₁/Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a 0) *(X₂/Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a 1))=
                                      T/OAI.SevenEighths.CenteredMomentDivisorRaw.selectedNorm D a := by rw [div_mul_div_comm,hX]; rfl
                                  have hy : Y₁/Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a 0) *(Y₂/Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a 1))=
                                      T/OAI.SevenEighths.CenteredMomentDivisorRaw.selectedNorm D a := by grind
                                  have hr := OAI.SevenEighths.CenteredMomentDivisorRawEnergy.allocated_raw_energy η m A z t S hS β M P hM hP hβ D a W₁ W₂
                                    b₁ b₂ X₁ X₂ Y₁ Y₂ T hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ hT
                                  have hF : 0 < OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a P := mul_pos (OAI.SevenEighths.CenteredMomentDivisorRaw.selectedNorm_pos D a)
                                    (Finset.prod_pos (fun i _ => hP i))
                                  apply hr.trans
                                  convert mul_le_mul_of_nonneg_left (OAI.SevenEighths.CenteredMomentRetainedEnergy.centered_to_retained_uniform_energy η m A z W₁ W₂
                                        (fun i : OAI.SevenEighths.CenteredMomentDivisorRaw.liveIndices D a => S i) (fun i => β i)
                                        (fun i => P i) (fun i => hP i) b₁ b₂ t _ _ _ _ _
                                        (div_pos hX₁ (hN 0)) (div_pos hX₂ (hN 1)) (div_pos hY₁ (hN 0)) (div_pos hY₂ (hN 1))
                                        hx hy hW₁ hW₂) (div_nonneg (sq_nonneg (∏ i∈OAI.SevenEighths.CenteredMomentDivisorRaw.frozenIndices D a,M i)) hF.le) using 1 <;> simp only [OAI.SevenEighths.CenteredMomentDivisorRawEnergy.residualCenteredRow,OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow]
                                  ring) (hω z hz)
                            grind
                        refine ⟨C,hC,?_⟩
                        intro s D hD E hE hchild
                        have hh:=hbound s.η s.m s.A s.t s.slots s.prime s.coefficient s.M s.P
                          (fun i=>zero_le_one.trans (s.M_ge_one i)) s.P_pos s.coefficient_bound D hD s.W₁ s.W₂
                          s.b₁ s.b₂ s.X₁ s.X₂ s.Y₁ s.Y₂ _ s.support₁ s.support₂
                          s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos rfl s.same_product s.rows s.weight s.weight_nonneg
                        apply hh.trans
                        calc
                          _≤C* Ideal.absNorm D ^ε*∑a∈s.toSource.active D,
                              s.profileFactor/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P *E:=by
                            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                            apply Finset.sum_le_sum
                            intro a ha
                            apply mul_le_mul _ (hchild a ha) (s.child_nonneg D a) _
                            · apply div_le_div_of_nonneg_right _ (s.reduction_pos D a).le
                              apply mul_le_mul_of_nonneg_left _ (by positivity)
                              exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _=>zero_le_one.trans (s.M_ge_one i))) (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
                                    (fun i _=>zero_le_one.trans (s.M_ge_one i)) (fun i _ _=>s.M_ge_one i)) 2
                            · exact div_nonneg s.profile_nonneg (s.reduction_pos D a).le
                          _=_:=by
                            simp only [div_eq_mul_inv,one_mul,Finset.mul_sum]
                            apply Finset.sum_congr rfl
                            intro a ha
                            ring
                    refine ⟨C,hC,?_⟩
                    intro s r D hD E hE hchild
                    apply Real.tsum_le_of_sum_le (fun z=>mul_nonneg (r.weight_nonneg z) (sq_nonneg _))
                    intro S
                    exact hbound _ D hD E hE
                      (fun a ha=>(show (finiteData s r S).childEnergy D a≤childEnergy s r D a from sum_le_hasSum S (fun z _=>mul_nonneg (r.weight_nonneg z)
                          (add_nonneg (sq_nonneg _) (sq_nonneg _))) (show Summable (fun z:O=>r.weight z* (‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.X₁ s.X₂‖^2+ ‖OAI.SevenEighths.CenteredMomentDivisorRetained.allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.Y₁ s.Y₂‖^2)) by
                              convert (OAI.SevenEighths.CenteredMomentPositiveSummability.allocated_positive_summable s.η s.m s.A s.t s.W₁ s.W₂ s.b₁ s.b₂ s.X₁ s.X₂
                                    s.support₁ s.support₂ s.X₁_pos s.X₂_pos s.slots s.coefficient s.P D a
                                    r.keep r.profile r.scale r.scale_pos).add (OAI.SevenEighths.CenteredMomentPositiveSummability.allocated_positive_summable s.η s.m s.A s.t s.W₁ s.W₂ s.b₁ s.b₂ s.Y₁ s.Y₂
                                    s.support₁ s.support₂ s.Y₁_pos s.Y₂_pos s.slots s.coefficient s.P D a
                                    r.keep r.profile r.scale r.scale_pos) using 1
                              funext z
                              unfold Radial.weight
                              grind).hasSum).trans (hchild a ha))
                obtain ⟨C₂,hC₂,hcard⟩:=CenteredMomentDivisorEnergy.allocation_card_small_power (ι:= ↥J ⊕Fin 2) (Fintype.card ι +2) (by omega) ε hε
                refine ⟨C₁*C₂,by positivity,?_⟩
                intro s r D hD E Z hE hZ hc
                have hn:0<(Ideal.absNorm D:ℝ):=by
                  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero)
                have hp:0≤(Ideal.absNorm D:ℝ)^ε:=Real.rpow_nonneg hn.le _
                apply (henergy s r D hD E hE hc).trans
                calc
                  _≤_:=
                    mul_le_mul_of_nonneg_left (by
                        calc
                          _≤_:=
                            Finset.sum_le_sum (fun a ha=>show 1/OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P≤Z^ s.toSource.allowance Z /(Ideal.absNorm D:ℝ) by
                                have hh:=s.toSource.active_pair_weight s.toSource D hD a a ha ha Z hZ
                                rw [show OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P*OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P=
                                  OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P ^2 by ring,Real.sqrt_sq (s.reduction_pos D a).le] at hh
                                grind)
                          _=((s.toSource.active D).card:ℝ)*(Z^ s.toSource.allowance Z /(Ideal.absNorm D:ℝ)):=by simp
                          _≤_:=mul_le_mul_of_nonneg_right (by
                              apply (show ((s.toSource.active D).card:ℝ)≤Fintype.card (OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D Finset.univ) by
                                exact_mod_cast Finset.card_le_univ _).trans
                              apply hcard D hD.ne_zero Finset.univ
                              simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
                              omega) (div_nonneg (Real.rpow_nonneg (by linarith) _) hn.le)) (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hp) s.profile_nonneg) hE)
                  _=_:=by
                    have he:(Ideal.absNorm D:ℝ)^ε*(Ideal.absNorm D:ℝ)^ε=(Ideal.absNorm D:ℝ)^(2*ε):=by
                      rw [←Real.rpow_add hn];ring
                    grind
          choose C hC hb using he
          let D:ℝ:=1+∑J:Finset ι,C J
          have hs:0≤∑J:Finset ι,C J:=Finset.sum_nonneg (fun J _=>(hC J).le)
          refine ⟨D,by positivity,?_⟩
          intro J s r I hI E Z hE hZ hc
          have hd:C J≤D:=by
            linarith [Finset.single_le_sum (fun J _=>(hC J).le) (Finset.mem_univ J)]
          apply (hb J s r I hI E Z hE hZ hc).trans
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg s.profile_nonneg hE)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
          gcongr
      let A:ℝ:=Real.exp (∑i,OAI.SevenEighths.CenteredMomentSlotRatios.logWindow (lo i) (hi i))
      refine ⟨C*A,by positivity,?_⟩
      intro J s hlo hhi r D hD E Z hE hZ hN hc
      have hz := zero_lt_one.trans hZ
      apply (hbound J s r D hD E Z hE hZ hc).trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg s.profile_nonneg hE)
      calc
        _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left (show Ideal.absNorm D ^(2*ε)≤Z^(δ/2) by
            apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by positivity)).trans
            rw [←Real.rpow_mul hz.le]
            apply Real.rpow_le_rpow_of_exponent_le hZ.le
            have he:ε*(2*(B+1))= δ/2 :=by grind
            nlinarith) hC.le) (show Z^ s.toSource.allowance Z ≤A by
            dsimp [A]
            rw [←OAI.SevenEighths.CenteredMomentUniformDivisorShell.numerical_allowance Z _ hZ]
            exact Real.rpow_le_rpow_of_exponent_le hZ.le (OAI.SevenEighths.CenteredMomentUniformDivisorShell.subset_allowance J s.toSource lo hi hlo hhi Z hZ))
          (Real.rpow_nonneg hz.le _) (by positivity)
        _=_:=by ring
  obtain ⟨C₂,hC₂,hcount⟩:=show ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι) (C:Ideal O),C≠0 → ∀Z:ℝ,1<Z → (Ideal.absNorm C:ℝ)≤Z^B → ((actualAllocations s.pools C).card:ℝ)^2≤C0*Z^(δ/2) by
      obtain ⟨C0,hC0,hbound⟩:=show ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι) (C D:Ideal O),C≠0 → D≠0 → ∀Z:ℝ,1<Z → (Ideal.absNorm C:ℝ)≤Z^B → (Ideal.absNorm D:ℝ)≤Z^B → Real.sqrt ((actualAllocations s.pools C).card:ℝ)*Real.sqrt ((actualAllocations s.pools D).card:ℝ) * (((actualAllocations s.pools C).card:ℝ)*((actualAllocations s.pools D).card:ℝ))≤C0*Z^(δ/2) by
          let ε:ℝ:= δ/2 /(4*(B+1))
          have hε:0<ε:=by positivity
          obtain ⟨D0,hD0,hcard⟩:=OAI.SevenEighths.CenteredMomentAllocationCost.actualAllocations_uniform_small_power (Fintype.card (ι⊕Fin 2)) ε hε
          refine ⟨(D0+1)^4,by positivity,?_⟩
          intro s C D hC hD Z hZ hNC hND
          have hz := zero_lt_one.trans hZ
          have bound (I:Ideal O) (hI:I≠0) (hn: Ideal.absNorm I ≤Z^B):
              (actualAllocations s.pools I).card +1≤(D0+1)*Z^(B*ε):=by
            have hi:1≤Ideal.absNorm I:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
            nlinarith [mul_le_mul_of_nonneg_left (by
                apply (Real.rpow_le_rpow (by positivity) hn hε.le).trans_eq
                rw [←Real.rpow_mul hz.le]) hD0.le, hcard (le_refl (Fintype.card (ι⊕Fin 2))) s.pools I hI, Real.one_le_rpow hZ.le (mul_nonneg hB hε.le)]
          have hc:=bound C hC hNC
          have hd:=bound D hD hND
          have hSc:Real.sqrt ((actualAllocations s.pools C).card)≤(D0+1)*Z^(B*ε):=
            (sqrt_nat_le_add_one _).trans hc
          have hSd:Real.sqrt ((actualAllocations s.pools D).card:ℝ)≤(D0+1)*Z^(B*ε):=
            (sqrt_nat_le_add_one _).trans hd
          have hcc:((actualAllocations s.pools C).card:ℝ)≤(D0+1)*Z^(B*ε):=by linarith
          have hdd:((actualAllocations s.pools D).card:ℝ)≤(D0+1)*Z^(B*ε):=by linarith
          calc
            _≤ (D0+1)*Z^(B*ε) *((D0+1)*Z^(B*ε)) *
                ((D0+1)*Z^(B*ε) *((D0+1)*Z^(B*ε))):=by gcongr
            _=(D0+1)^4*Z^(4*B*ε):=by
              rw [show (D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε)) *
                ((D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε)))=(D0+1)^4*(Z^(B*ε))^4 by ring]
              rw [←Real.rpow_mul_natCast hz.le]
              congr 2
              ring
            _≤_:=by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.rpow_le_rpow_of_exponent_le hZ.le
              have he:ε*(4*(B+1))= δ/2 :=by grind
              nlinarith
      refine ⟨C0,hC0,?_⟩
      intro s C hC Z hZ hn
      have hh:=hbound s C C hC hC Z hZ hn hn
      rw [show Real.sqrt ((actualAllocations s.pools C).card)* Real.sqrt ((actualAllocations s.pools C).card)= (actualAllocations s.pools C).card by simp] at hh
      by_cases hz:(actualAllocations s.pools C).card=0
      · rw [hz,Nat.cast_zero,zero_pow (by decide)]
        positivity
      · have hc:(1:ℝ)≤(actualAllocations s.pools C).card:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        nlinarith
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro s hlo hhi r C hC R seed L hseed hL E Z hE hZ hNC hNL hc
  have hnL:0<(Ideal.absNorm L:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hL.ne_zero)
  have hprof:=s.toData.profile_nonneg
  have heach (b:actualAllocations s.pools C) (hlive:frozenCoefficient b.val C R s.ν s.W s.P≠0):
      energy (commonData s C R b) r L≤C₁*Z^(δ/2)*(s.toData.profileFactor*E)/(Ideal.absNorm L:ℝ):=by
    apply (hchild (liveIndices b.val) (commonData s C R b)
          (fun i=>hlo i.val) (fun i=>hhi i.val) r L hL E Z hE hZ hNL (hc b hlive)).trans
    apply div_le_div_of_nonneg_right _ hnL.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (common_profile_le s C R b) hE
  apply (show sourceEnergy s r C hC R seed L≤commonCost s C* ((actualAllocations s.pools C).card *(C₁*Z^(δ/2)*(s.toData.profileFactor*E)/ Ideal.absNorm L)) by
      apply (show sourceEnergy s r C hC R seed L≤((actualAllocations s.pools C).card:ℝ)* ∑B:actualAllocations s.pools C, ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P * energy (commonData s C R B) r L by
          have hh:=normalized_restricted_child_energy s.pools s.pools_ne
            (fun i I hI=>s.prime i I hI) C R seed hC hseed s.ν s.W s.P s.W₁ s.W₂
            s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 (s.X₁*s.X₂) (mul_pos s.X₁_pos s.X₂_pos)
            s.P_pos (fun I=>(if L∣I then 1 else 0)*heightCoeff s.η s.t I)
            r.keep r.profile r.scale r.scale_pos r.nonneg
          simp_rw [live_divisor_energy] at hh
          dsimp only [sourceEnergy]
          rw [source_mask_energy]
          apply hh.trans_eq
          apply congrArg (fun x:ℝ=> (actualAllocations s.pools C).card *x)
          apply Finset.sum_congr rfl
          intro B hB
          exact congrArg (fun x=> ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P *x)
            (by
                rw [CenteredMomentCanonicalRetainedSource.liveBox_original_pools]
                have hcov₁:=OAI.SevenEighths.CenteredMomentSourceRectangle.plainCoverage_residualPool (s.pools (Sum.inr 0)) s.W₁ 1 _
                  (alloc_ne s C B (Sum.inr 0)) s.X₁ s.Y₁ s.coverage₁
                have hcov₂:=OAI.SevenEighths.CenteredMomentSourceRectangle.plainCoverage_residualPool (s.pools (Sum.inr 1)) s.W₂ 1 _
                  (alloc_ne s C B (Sum.inr 1)) s.X₂ s.Y₂ s.coverage₂
                simp only [one_mul] at hcov₁ hcov₂
                refine Eq.trans ?_ (CenteredMomentRadialSourceDictionary.actual_source_energy (commonData s C R B) r
                      (OAI.SevenEighths.CenteredMomentFirstSectors.residualPool (B.val (Sum.inr 0)) (alloc_ne s C B _) (s.pools (Sum.inr 0)))
                      (OAI.SevenEighths.CenteredMomentFirstSectors.residualPool (B.val (Sum.inr 1)) (alloc_ne s C B _) (s.pools (Sum.inr 1)))
                      (R*C) L (B.val (Sum.inr 0)) (B.val (Sum.inr 1)) s.X₁ s.X₂ s.Y₁ s.Y₂
                      rfl rfl rfl rfl rfl rfl hcov₁ hcov₂)
                apply congrArg₂ (fun x y => x / y)
                · simp only [OAI.SevenEighths.CenteredMomentAmplificationLiveMask.maskedLiveProfile,commonData,one_mul,Input.pools,Sum.elim_inl]
                · dsimp only [remainingRaw,plainNorm,commonData]
                  ring)).trans
      unfold commonCost
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _≤∑b:actualAllocations s.pools C,
            (∏i,s.M i)^2* max 1 s.upper ^Fintype.card ι /(C.absNorm:ℝ) *
              (C₁*Z^(δ/2)*(s.toData.profileFactor*E)/(L.absNorm:ℝ)):=by
          apply Finset.sum_le_sum
          intro b hb
          by_cases hzero:frozenCoefficient b.val C R s.ν s.W s.P=0
          · simp only [hzero,norm_zero,zero_pow (by decide:2≠0),zero_div,zero_mul]
            positivity
          · have hcost:=frozen_normalized_cost (ι:=ι) b.val (alloc_ne s C b) C R hC.1
              (Finset.mem_filter.mp b.property).2 s.ν s.W s.P s.M s.P_pos s.ν_bound
              s.W_bound s.M_ge_one s.lower s.upper s.lower_pos s.slot_support
            exact mul_le_mul hcost (heach b hzero)
              (tsum_nonneg (fun z=>mul_nonneg (r.weight_nonneg z) (sq_nonneg _))) (by positivity)
        _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul];ring).trans
  calc
    _= (actualAllocations s.pools C).card ^2*
        (C₁*Z^(δ/2)*(profileCost s*E)/(Ideal.absNorm C *Ideal.absNorm L)):=by
      unfold commonCost profileCost
      ring
    _≤_:=
      mul_le_mul_of_nonneg_right (hcount s C hC.1 Z hZ hNC) (div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (profileCost_nonneg s) hE)) (mul_nonneg (show 0<(Ideal.absNorm C:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)).le hnL.le))
    _=_:=by
      have hp:Z^(δ/2)*Z^(δ/2)=Z^δ:=by rw [←Real.rpow_add (zero_lt_one.trans hZ)];simp
      grind
