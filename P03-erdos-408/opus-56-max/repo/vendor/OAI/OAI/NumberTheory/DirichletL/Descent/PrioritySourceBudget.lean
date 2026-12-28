module

public import OAI.NumberTheory.DirichletL.Descent.PriorityCellBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels InverseSecondSourceBlocks

local notation "O"=>ActualEisensteinCubic.O

def priorityCellScalar (Z Y L X ell Ractive j t eta eps epsmass B:ℝ) (ray) (d) :=
  Real.exp (6*L)*‖ Y *ray*((scales d 1*scales d 2*Z^ secondCellColumnExponent Z X d :ℝ):ℂ)⁻¹‖ *
    Z^((secondCount ell Ractive j t (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)*(1+epsmass))*
    Z^(2*(max 0 (secondCellColumnExponent Z X d)+
      (secondFormalLabel B (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta))+eps)

theorem source_cell_joint_bound {ι:Type*} [DecidableEq ι]
    (p:ι→O) (hp:∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    {Jo Jn:ℕ} (source:Finset (MarkedSecondSource ι Jo Jn)) (hk:∀x∈source,x.second.frequency≠0)
    (b X) (hgeom:∀x∈source,primeProductNorm p x.second.sourceCommon*
      primeProductNorm p x.second.overlap≤b*X) (d) (hd:d∈keys p source):
    scales d 0*scales d 2≤b*X := by
  obtain ⟨x,hx⟩:=(mem_keys_iff p source d).mp hd
  exact (mul_le_mul (by simpa [outerNorms,scales] using (le_div_iff₀ (dyadScale_pos _)).mp (cell_ratios p hp source hk d x hx 0).1) (by simpa [outerNorms,scales] using (le_div_iff₀ (dyadScale_pos _)).mp (cell_ratios p hp source hk d x hx 2).1) (dyadScale_pos _).le (primeProductNorm_pos p hp _).le).trans
    (hgeom x (cell_subset p source d hx))

theorem priority_source_scalar_budget (caps:Fin 4→ℝ) (hcaps:∀i,0≤caps i) :
    ∃ Cbin:ℝ,0≤Cbin ∧ ∀ {ι:Type*} [DecidableEq ι]
    (p:ι→O) (_hp:∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    {Jo Jn:ℕ} (source:Finset (MarkedSecondSource ι Jo Jn))
    (Z M r ell V delta A B Ractive j t eta tau pi eps epsmass b C:ℝ)
    (ray:ℂ), 2≤Z → 0≤C → 1≤b → b≤Z^(6*eta) →
    (∀x∈source,x.second.frequency≠0) →
    (∀x∈source,∀i,outerNorms p x i≤Z^ caps i) →
    (∀x∈source,primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*Z^(r-A-B-t)) →
    (∀d∈keys p source,epsmass*(secondCount ell Ractive j t (secondCellExponent Z d 0)
      (secondCellExponent Z d 1)+11*eta/2)≤pi) →
    C*Z^ firstKappa M r ell V delta A B Ractive *Real.exp ((9/2:ℝ)*(eta*Real.log Z))*
      ∑d∈keys p source,priorityCellScalar Z (Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau))
        (eta*Real.log Z) (Z^(r-A-B-t)) ell Ractive j t eta eps epsmass B ray d ≤
    C*‖ray‖*(1+Cbin*Real.log Z)^4*Z^(r+3*ell+V+48*eta+tau+pi+eps) := by
  refine ⟨capConstant caps,by
      unfold capConstant
      exact div_nonneg (Finset.sum_nonneg (fun i _ => hcaps i)) (Real.log_pos (by norm_num)).le,?_⟩
  intro ι _ p hp _ Jo Jn source Z M r ell V delta A B Ractive j t eta tau pi eps epsmass b C
    ray hZ hC hb hthreshold hk hnorm hgeom hmass
  rw [Finset.mul_sum]
  calc
    _≤_:=by
      apply Finset.sum_le_sum
      intro d hd
      convert priority_cell_physical_budget Z (by linarith) d M r ell V delta A B Ractive j t eta tau pi eps epsmass b C
            ray hC hb (source_cell_joint_bound p hp source hk b _ hgeom d hd) hthreshold (hmass d hd) using 1 ; dsimp only [priorityCellScalar] ; ring
    _= (keys p source).card *(C*‖ray‖*Z^(r+3*ell+V+48*eta+tau+pi+eps)):=by simp
    _≤ (1+capConstant caps*Real.log Z)^4*(C*‖ray‖*Z^(r+3*ell+V+48*eta+tau+pi+eps)):=
      mul_le_mul_of_nonneg_right (by
          have h:=by
              simpa [capBox,Fintype.card_piFinset] using Finset.card_le_card (show keys p source ⊆ capBox caps Z by
                  intro d hd
                  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
                  apply Fintype.mem_piFinset.mpr
                  intro i
                  apply Finset.mem_range.mpr
                  apply Nat.lt_succ_of_le
                  exact Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num)
                    (lt_of_lt_of_le zero_lt_one (outerNorms_ge_one p hp x (hk x hx) i)) (hnorm x hx i)))
          apply (show ((keys p source).card:ℝ)≤∏i:Fin 4,((dyadIndex (Z^ caps i):ℝ)+1) by exact_mod_cast h).trans
          calc
            _≤_:=
              Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun i _=>cap_bin_bound caps hcaps Z hZ i)
            _= _:=by simp) (by positivity)
    _= _:=by ring
