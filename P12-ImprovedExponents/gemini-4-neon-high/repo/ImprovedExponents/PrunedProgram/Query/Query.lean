module

public import ThreeSumApsp.Programs.Sec4.Theorem30.Program
public import ImprovedExponents.PrunedProgram.Pre.Defs
public import ImprovedExponents.PrunedProgram.Query.QuerySum

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

theorem queryAtP_of_base58 {lim : Limits} {P R : Program} (hP : P = base58 ++ R) :
    QueryAtSpecP lim P := by
  subst hP
  intro p t hmL aX aY b0 X Y U μ I J ht hlim hX hY hds d hd
  have h40 := has40_base58 R
  have S := specs40 h40 hlim.std
  have hCore : QueryCoreSpecP lim (base58 ++ R) :=
    queryCoreP_spec (h40 13 (by omega)) ⟨S.nineFirst, S.nineNext, S.scatter, S.horner, S.lookup⟩
  refine ⟨queryAtBody, at_base58 rfl R, ?_⟩
  have hw := hlim.std.space_le; have hsp := hlim.space
  have dir := hds.shared.dirCells
  unfold tQueryAt
  have hreads : Ends lim (base58 ++ R) d queryAtReads ⟨frame [(I : ℤ), (J : ℤ), (b0 : ℤ)], μ⟩ 90
      (· = ⟨frame (queryAtRead p t b0 I J), μ⟩) := by
    have hdir : b0 + 31 < lim.space ∧ p.aBAND b0 + p.N ≤ lim.space := by obtain ⟨⟩ := areas p t b0; omega
    have cellT : μ ((b0 : ℤ) + 31).toNat = (t : ℕ) :=
      (congrArg μ (toNat_natCast_add_natCast b0 31)).trans hds.cellT
    have bandI := hds.shared.band I I.isLt; have bandJ := hds.shared.band J J.isLt
    light_set (p.L : ℕ) using dir.levels; light_set (p.m : ℕ) using dir.inner
    light_set (t : ℕ) using cellT; light_set (p.Lo : ℕ) using dir.outer
    light_set (p.K0 : ℕ) using dir.blocks; light_set (p.nB : ℕ) using dir.bands
    light_set (p.T : ℕ) using dir.leaves; light_set (p.aBAND b0 : ℕ) using dir.band
    light_set (p.aBLOCK b0 : ℕ) using dir.block; light_set (p.aDIG3 b0 : ℕ) using dir.digits
    light_set (aWD p b0 : ℕ) using dir.sharedEnd
    light_set ((I : ℕ) / (p.K0 * p.N0) : ℕ) using bandI; light_set ((J : ℕ) / (p.K0 * p.N0) : ℕ) using bandJ
    rfl
  light_piece hreads with _ rfl
  light_piece (queryAtAreas_spec hlim I J) with _ rfl
  have hout : Ends lim (base58 ++ R) d queryAtOut ⟨frame (queryAtLocals p t b0 I J), μ⟩
      (tOutDigits p.L + 40) fun σ' => ∃ (r : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame (queryAtLocals p t b0 I J ++ [r]), μ'⟩ ∧
        SegN μ' (aWD p b0) (digitsO (outStrOfPos (stdLayout hmL) I J)) ∧
        SameOutside μ μ' (aWD p b0) p.L := by
    have hgI : (I : ℕ) / p.N0 % p.K0 < p.K0 := Nat.mod_lt _ (K0_pos hmL)
    have hgJ : (J : ℕ) / p.N0 % p.K0 < p.K0 := Nat.mod_lt _ (K0_pos hmL)
    have hidx : (I : ℕ) / p.N0 % p.K0 * p.K0 + (J : ℕ) / p.N0 % p.K0 < p.KK := Nat.mul_add_lt_mul hgI hgJ
    have hmaskI := Nat.mul_add_le_mul hidx (le_refl p.L)
    have hrowI := Nat.mul_add_le_mul I.isLt (le_refl p.Lo)
    have hrowJ := Nat.mul_add_le_mul J.isLt (le_refl p.Lo)
    have hLo : p.L - p.m = p.Lo := rfl
    have hpre : OutDigitsPre lim μ (outArgs p b0 I J) := by
      obtain ⟨⟩ := areas p t b0
      refine {
        std := hlim.std, m_le := hmL, gI_lt := hgI, gJ_lt := hgJ,
        index_lt := tableIndex_lt p.L p.m (⟨_, hgI⟩, ⟨_, hgJ⟩),
        segMask := segN_of_segB (hds.shared.mask _ hidx), segI := hds.shared.dig3 I I.isLt,
        segJ := hds.shared.dig3 J J.isLt, lenI := length_digitList .., lenJ := length_digitList ..,
        ltI := fun _ => lt_of_mem_digitList (by norm_num), ltJ := fun _ => lt_of_mem_digitList (by norm_num),
        spaceMasks := (by change p.aMASK b0 + p.KK * p.L < lim.space; omega),
        apartMask := ?_, apartI := ?_, apartJ := ?_, spaceI := ?_, spaceJ := ?_, spaceDest := ?_ }
      all_goals simp only [outArgs, OutDigitsArgs.base]; omega
    have blockI := hds.shared.block I I.isLt; have blockJ := hds.shared.block J J.isLt
    have hbound : b0 + 31 < lim.space ∧ p.aBLOCK b0 + p.N ≤ lim.space ∧
        p.aDIG3 b0 + p.N * p.Lo ≤ lim.space := by obtain ⟨⟩ := areas p t b0; omega
    have hprodI : ((p.aDIG3 b0 + I * p.Lo : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : p.aDIG3 b0 + I * p.Lo ≤ lim.space)
    have hprodJ : ((p.aDIG3 b0 + J * p.Lo : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : p.aDIG3 b0 + J * p.Lo ≤ lim.space)
    have hI0 : (0 : ℤ) ≤ (I : ℤ) * p.Lo := by positivity
    have hJ0 : (0 : ℤ) ≤ (J : ℤ) * p.Lo := by positivity
    push_cast at hprodI hprodJ
    light_call (S.outDigits _ μ hpre) using queryAtLocals, queryAtRead, outArgs, blockI, blockJ,
      dir.mask with r μ' h
    exact ⟨r, μ', rfl, by rw [digitsO_outStrOfPos]; exact h.1, h.2⟩
  light_piece hout with _ ⟨r, μ₁, rfl, hwd, same₁⟩
  have same₁' : SameOutside μ μ₁ (aWD p b0) (3 * p.L + p.m) := same₁.mono le_rfl (by omega)
  have hds₁ := hds.of_same same₁'
  have hcore : Ends lim (base58 ++ R) d queryAtCore ⟨frame (queryAtLocals p t b0 I J ++ [r]), μ₁⟩
      (tQueryCore p.L p.m t + 60) fun σ' =>
        σ'.loc 0 = (X * Y) I J ∧ SameOutside2 μ₁ σ'.mem (aSS p b0) p.m (aBOX p b0) p.L := by
    have hU : 0 ≤ U := (abs_nonneg _).trans (hX I ⟨0, Nat.pow_pos (by norm_num)⟩)
    have hβ : (I : ℕ) / (p.K0 * p.N0) < p.nB := bandOf_lt_numBands hmL p.N I I.isLt
    have hβ' : (J : ℕ) / (p.K0 * p.N0) < p.nB := bandOf_lt_numBands hmL p.N J J.isLt
    have hlen := length_dsTries_le p t hmL X Y
    have hrowA := Nat.mul_add_le_mul hβ (le_refl p.T)
    have hrowB := Nat.mul_add_le_mul hβ' (le_refl p.T)
    have hT : 10 ^ p.L = p.T := rfl
    have hpre : QueryCorePreP lim μ₁ (coreArgs p t hmL b0 X Y I J) := by
      obtain ⟨⟩ := areas p t b0
      refine {
        std := hlim.std, t_le := ht, card := card_innerSetO_outStrOfPos (stdLayout hmL) I J,
        segA := hds₁.shared.encA _ hβ, segB := hds₁.shared.encB _ hβ', segT := hds₁.trie,
        segDigits := hwd, walk := coreArgs_walk I J ht, sums := coreArgs_sums I J ht hlim hU hX hY,
        prod := abs_enc_mul_le hlim hU hX hY _ _, pow := hlim.pow_le,
        ss_wd := ?_, box_wd := ?_, ss_box := ?_, ss_aA := ?_, ss_aB := ?_, box_aA := ?_, box_aB := ?_,
        ss_tr := ?_, box_tr := ?_, aA_lt := ?_, aB_lt := ?_, tr_lt := ?_, wd_lt := ?_, ss_lt := ?_, box_lt := ?_ }
      all_goals simp only [coreArgs]; omega
    have hvalue := coreArgs_value (hmL := hmL) (b0 := b0) (X := X) (Y := Y) I J ht
    have dir₁ := hds₁.shared.dirCells; have htile := tileOf_lt I J hmL
    have cellRoot : μ₁ (aROOTS p b0 + tileOf p I J) = ((dsTries p t hmL X Y).root (tileOf p I J) : ℕ) :=
      hds₁.roots.read (by rw [length_dsTries_roots]; exact htile)
    have hdir : b0 + 31 < lim.space ∧ aROOTS p b0 + p.nB * p.nB < lim.space := by
      obtain ⟨⟩ := areas p t b0; omega
    have hmeets := hCore _ μ₁ hpre _ (by omega)
    have hencA := hpre.aA_lt; have hencB := hpre.aB_lt
    simp only [coreArgs, tileOf] at hmeets hvalue hencA hencB htile cellRoot
    unfold queryAtLocals queryAtRead
    generalize 10 ^ p.L = leaves at hencA hencB
    generalize (I : ℕ) / (p.K0 * p.N0) = β at *; generalize (J : ℕ) / (p.K0 * p.N0) = β' at *
    generalize (dsTries p t hmL X Y).root (β * p.nB + β') = root at *
    have hencA' : ((p.aENCA b0 + β * p.T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    have hencB' : ((p.aENCB b0 + β' * p.T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    have hroot' : ((aROOTS p b0 + (β * p.nB + β') : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
    have hrow0 : (0 : ℤ) ≤ (β : ℤ) * p.T := by positivity
    have hcol0 : (0 : ℤ) ≤ (β' : ℤ) * p.T := by positivity
    have hband0 : (0 : ℤ) ≤ (β : ℤ) * p.nB := by positivity
    have haddr : ((aROOTS p b0 : ℤ) + ((β : ℤ) * p.nB + β')).toNat = aROOTS p b0 + (β * p.nB + β') := by
      exact_mod_cast Int.toNat_natCast _
    push_cast at hencA' hencB' hroot'
    light_call hmeets using dir₁.encA, dir₁.encB, haddr, cellRoot with r' μ' h
    exact ⟨by simp only [setLocal, List.cons_append, frame, List.getD_cons_zero]; rw [h.1, hvalue], h.2⟩
  light_piece hcore with ⟨_, μ₂⟩ ⟨hr, same₂⟩
  have same₂' : SameOutside μ μ₂ (aWD p b0) (3 * p.L + p.m) := by
    obtain ⟨⟩ := areas p t b0; exact same₁'.then same₂ fun b hb => ⟨hb, by omega, by omega⟩
  exact ⟨hr, hds.of_same same₂', same₂'⟩

end Light.Sec4
