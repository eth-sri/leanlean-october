module

public import OAI.NumberTheory.DirichletL.Moments.SecondBlockHarmonicMass
public import OAI.NumberTheory.DirichletL.Moments.CommonRadicalHarmonicMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondBlockRadicalHarmonicMass

open CenteredMomentCanonicalFirst CenteredMomentSecondRetainedAggregate CenteredMomentSecondBlockAggregate CenteredMomentSecondBlockCount CenteredMomentSecondActiveCount CenteredMomentActiveSource CenteredMomentRankinRadical

open CenteredMomentSecondBlockHarmonicMass (ActiveSubsets ActiveBlocks activeSubsetLabel activeSubsetLabel_injective activeSubsetLabel_mem)

local notation "O" => ActualEisensteinCubic.O

section
variable (C D : Ideal O)

def radicalWeight :=1/(Ideal.absNorm (commonRadical C D):ℝ)

lemma radicalWeight_nonneg:0≤radicalWeight C D:=by
  unfold radicalWeight
  positivity

end

lemma active_blocks_sum_eq (S) (β) (K R H) :
    ∑q : ActiveBlocks S β K R H,radicalWeight q.1.1.val.1 q.1.1.val.2 =
      ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        Fintype.card (SourceBlocks p.val.1 p.val.2 U K R H) *radicalWeight p.val.1 p.val.2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact Fintype.sum_sigma _

theorem actual_active_radical_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z → ∀seed:Ideal O,Squarefree seed → seed≠0 →
      ∀(S:Finset (Ideal O))(β:Ideal O→ℂ),
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → I.absNorm ≤Z^B) →
      ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
        radicalWeight p.val.1 p.val.2 ≤C*Z^δ/ seed.absNorm := by
  obtain ⟨C,hC,hb⟩:=show ∃C : ℝ,0<C ∧ ∀Z : ℝ,2≤Z → ∀s : Ideal O,Squarefree s → s≠0 → ∀S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label,(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → (∀v∈S,(v.1.1.absNorm:ℝ)≤Z^B ∧ (v.1.2.absNorm:ℝ)≤Z^B) → ∑v∈S,1/(Ideal.absNorm (commonRadical v.1.1 v.1.2):ℝ) ≤C*Z^δ/(s.absNorm:ℝ) by
      let e : ℝ := δ/(6*(B+1))
      obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀Z : ℝ,1≤Z → ∀s : Ideal O,Squarefree s → s≠0 → ∀S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label,(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → (∀v∈S,(v.1.1.absNorm:ℝ)≤Z^B ∧ (v.1.2.absNorm:ℝ)≤Z^B) → ∑v∈S,OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.weight v ≤C*Z^(3*B*e)*(1+Real.log Z)/(s.absNorm:ℝ) by
          have he : 0<e := (by positivity)
          obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀s : Ideal O,Squarefree s → s≠0 → ∀S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label,(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → ∀Y T : ℝ,0<T → T≤Y → (∀v∈S,(v.1.1.absNorm:ℝ)≤Y ∧ (v.1.2.absNorm:ℝ)≤Y) → (∀v∈S,T≤(Ideal.absNorm (commonRadical v.1.1 v.1.2):ℝ) ∧ (Ideal.absNorm (commonRadical v.1.1 v.1.2):ℝ)<2*T) → ∑v∈S,OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.weight v ≤C*Y^(3*e)/(s.absNorm:ℝ) by
              obtain ⟨C,hC,hcount⟩ := OAI.SevenEighths.CenteredMomentRankinLabels.partitioned_common_pair_count e e he he
              refine ⟨C*2^(1+e),by positivity,?_⟩
              intro s hs hs0 S hS Y T hT hTY hN hshell
              have hY := hT.trans_le hTY
              have hsn : 0<s.absNorm := by
                exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)
              calc
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro v hv
                  exact one_div_le_one_div_of_le hT (hshell v hv).1
                _ = _ := by simp [div_eq_mul_inv]
                _ ≤ _ :=
                  div_le_div_of_nonneg_right (hcount s hs hs0 S (fun v hv=>⟨(hS v hv).1,(hS v hv).2.1⟩)
                        (fun v hv=>(hS v hv).2.2.1) (fun v hv=>⟨(hS v hv).2.2.2.1,(hS v hv).2.2.2.2.1⟩)
                        (fun v hv=>(hS v hv).2.2.2.2.2) Y Y (2*T) hY hY (by positivity) hN
                        (fun v hv=>(hshell v hv).2.le)) hT.le
                _ = C*Y^e*Y^e/s.absNorm *((2*T)^(1+e)/T) := by ring
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (show (2*T)^(1+e)/T≤2^(1+e)*Y^e by
                      rw [Real.mul_rpow (by norm_num) hT.le,
                        Real.rpow_add hT,Real.rpow_one]
                      calc
                        _ = 2^(1+e)*T^e := by field_simp
                        _ ≤ 2^(1+e)*Y^e := by gcongr) (by positivity)
                _ = C*2^(1+e) *Y^(3*e)/s.absNorm := by
                  rw [show 3*e=e+e+e by ring,Real.rpow_add hY,Real.rpow_add hY]
                  ring
          let K : ℝ := 3+B/Real.log 2
          refine ⟨C*K,by positivity,?_⟩
          intro Z hZ s hs hs0 S hS hN
          have hsn : 0<s.absNorm := by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)
          have hb (n : ℤ) (hn : n∈OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.keys S) :
              ∑v∈OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.shell S n,OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.weight v ≤C*(Z^B)^(3*e)/s.absNorm := by
            obtain ⟨v,hv,hkey⟩ := Finset.mem_image.mp hn
            exact hbound s hs hs0 _ (fun w hw=>hS w (Finset.mem_filter.mp hw).1)
              _ _ (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale_pos _) (by exact hkey ▸ (OAI.SevenEighths.CenteredMomentCommonHarmonicMass.norm_scale_bounds _ (OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.radical_ne_zero v) (Z^B) ((OAI.SevenEighths.CenteredMomentCommonHarmonicMass.commonRadical_norm_le _ _ (hS v hv).1 (hS v hv).2.1).trans
                        ((min_le_left _ _).trans (hN v hv).1))).2)
              (fun w hw=>hN w (Finset.mem_filter.mp hw).1)
              (fun w hw=>(OAI.SevenEighths.CenteredMomentWholeDivisorShell.normKey_eq_iff _ (OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.radical_ne_zero w) n).mp (Finset.mem_filter.mp hw).2)
          rw [OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.sum_shells]
          calc
            _ ≤ _ := Finset.sum_le_sum hb
            _ = (OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.keys S).card *(C*(Z^B)^(3*e)/s.absNorm) := by simp
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass.keys_card_log B Z hB hZ S (fun v hv=>⟨(hS v hv).1,(hS v hv).2.1⟩) hN) (by positivity)
            _ = C*K *Z^(3*B*e)*(1+Real.log Z)/s.absNorm := by
              rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le,show B*(3*e)=3*B*e by ring]
              ring
      obtain ⟨D,hD,hlog⟩ := OAI.SevenEighths.CenteredMomentCommonHarmonicMass.log_square_subpower (δ/2) (by positivity)
      refine ⟨C*D,mul_pos hC hD,?_⟩
      intro Z hZ s hs hs0 S hS hN
      have hZ1 : 1≤Z := by linarith
      have hl : 1+Real.log Z≤D*Z^(δ/2) := by
        have hn := Real.log_nonneg hZ1
        exact (show 1+Real.log Z≤(1+Real.log Z)^2 by nlinarith).trans (hlog Z hZ1)
      calc
        _ ≤ _ := hbound Z hZ1 s hs hs0 S hS hN
        _ ≤ C*Z^(3*B*e)*(D*Z^(δ/2))/(s.absNorm:ℝ) := by gcongr
        _ = C*D *Z^(3*B*e+δ/2)/(s.absNorm:ℝ) := by rw [Real.rpow_add (by linarith)]; ring
        _ ≤ _ := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hZ1 (by
                have hh : e*(6*(B+1))=δ := by grind
                nlinarith)) (mul_pos hC hD).le) (show 0<(s.absNorm:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)).le
  refine ⟨C,hC,?_⟩
  intro Z hZ seed hs hs0 S β hm hn
  apply (show ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2), radicalWeight p.val.1 p.val.2 ≤ ∑v∈partitionLabels S β (Z ^ B),radicalWeight v.1.1 v.1.2 by
      have he : ∑q : ActiveSubsets S β,radicalWeight q.1.val.1 q.1.val.2 =
          ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
            radicalWeight p.val.1 p.val.2 := Fintype.sum_sigma _
      rw [←he]
      let f := activeSubsetLabel S β
      calc
        _ = ∑v∈Finset.univ.image f,radicalWeight v.1.1 v.1.2 := by
          rw [Finset.sum_image]
          · rfl
          · exact (activeSubsetLabel_injective S β).injOn
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (by intro v hv;obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hv
              exact activeSubsetLabel_mem S β (Z ^ B) hn q)
          (fun v _ _=>radicalWeight_nonneg _ _)).trans
  apply hb Z hZ seed hs hs0 _
  · intro v hv
    obtain ⟨hp,hU⟩:=(mem_partitionLabels S β (Z^B) v).mp hv
    have hh:=active_common_data S β seed hs hm (Z^B) v.1 hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hU⟩
  · intro v hv
    exact commonLabel_norm_bounds S β (Z^B) hn _ _
      (Finset.mem_filter.mp ((mem_partitionLabels S β (Z^B) v).mp hv).1).1

theorem actual_block_radical_mass (B L Cr ε : ℝ) (hB : 0≤B) (hL : 0≤L)
    (hCr : 0<Cr) (hε : 0<ε) :
    ∃C,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀seed,Squarefree seed → seed≠0 →
      ∀ S β,
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → I.absNorm ≤Z^B) →
      ∀K R H,0<K → R≤Cr*Z^L → H≤Z^B →
      ∑q : ActiveBlocks S β K R H,radicalWeight q.1.1.val.1 q.1.1.val.2 ≤
        C*Z^ε/ seed.absNorm := by
  obtain ⟨C₁,hC₁,hmass⟩:=actual_active_radical_mass B (ε/2) hB (by positivity)
  obtain ⟨C₂,hC₂,hblocks⟩:=sourceBlocks_subpower B L Cr (ε/2) hB hL hCr (by positivity)
  refine ⟨C₂*C₁,mul_pos hC₂ hC₁,?_⟩
  filter_upwards [hblocks,Filter.eventually_ge_atTop 2] with Z hb hZ
  intro seed hs hs0 S β hm hn K R H hK hR hH
  rw [active_blocks_sum_eq]
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro U hU
      have hsupp:=commonLabels_supported (activeSource S β) _ _ p.property
      exact mul_le_mul_of_nonneg_right
        (hb _ _ hsupp.1 hsupp.2 U K R H hK hR hH) (radicalWeight_nonneg _ _)
    _ = C₂*Z^(ε/2) * ∑p : ActiveLabel S β,
        ∑U : Finset (CommonIndex p.val.1 p.val.2),radicalWeight p.val.1 p.val.2 := by
      simp only [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hmass Z hZ seed hs hs0 S β hm hn) (by positivity)
    _ = C₂*C₁ *Z^ε/seed.absNorm := by
      calc
        _ = C₂*C₁ *(Z^(ε/2)*Z^(ε/2))/seed.absNorm := by ring
        _ = _ := by rw [←Real.rpow_add (by linarith),add_halves]
