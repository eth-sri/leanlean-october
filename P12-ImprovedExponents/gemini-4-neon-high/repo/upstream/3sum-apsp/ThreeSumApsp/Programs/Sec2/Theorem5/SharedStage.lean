module

public import ThreeSumApsp.Programs.Sec2.Theorem5.CellDependencies
public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.AllBands

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

namespace Shared
abbrev Levels : ℕ := 0
abbrev Inner : ℕ := 1
abbrev Rows : ℕ := 2
abbrev Cols : ℕ := 3
abbrev AdrX : ℕ := 4
abbrev AdrY : ℕ := 5
abbrev Base : ℕ := 6
abbrev AdrP3 : ℕ := 7
abbrev AdrP4 : ℕ := 8
abbrev AdrP7 : ℕ := 9
abbrev AdrP10 : ℕ := 10
abbrev AdrPas : ℕ := 11
abbrev AdrPhi : ℕ := 12
abbrev AdrPsi : ℕ := 13
abbrev AdrMask : ℕ := 14
abbrev AdrBand : ℕ := 15
abbrev AdrBlock : ℕ := 16
abbrev AdrDig3 : ℕ := 17
abbrev AdrDig4 : ℕ := 18
abbrev AdrEncA : ℕ := 19
abbrev AdrEncB : ℕ := 20
abbrev AdrArr : ℕ := 21
abbrev AdrZs : ℕ := 22
abbrev AdrEnd : ℕ := 23
abbrev Outer : ℕ := 24
abbrev BlockRows : ℕ := 25
abbrev Subsets : ℕ := 26
abbrev Root : ℕ := 27
abbrev Table : ℕ := 28
abbrev Bands : ℕ := 29
abbrev Leaves : ℕ := 30
abbrev Strings : ℕ := 31
abbrev Void : ℕ := 32
end Shared

open Shared

def storeLocals : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | i, x :: xs => .store (v Base +' k i) (v x) ;; storeLocals (i + 1) xs

theorem storeLocals_spec {d : ℕ} (hw : (lim.space : ℤ) ≤ lim.word) {base : ℕ} (loc : ℕ → ℤ)
    (hbase : loc Base = base) (xs : List ℕ) :
    ∀ (i : ℕ) (μ : ℕ → ℤ), base + i + xs.length ≤ lim.space →
      Ends lim P d (storeLocals i xs) ⟨loc, μ⟩ (5 * xs.length) fun σ' =>
        Seg σ'.mem (base + i) (xs.map loc) ∧ SameOutside μ σ'.mem (base + i) xs.length := by
  induction xs with
  | nil => exact fun _ _ _ => Ends.skip ⟨Seg.nil, SameOutside.refl⟩
  | cons x xs ih =>
    intro i μ hsp; rw [List.length_cons] at hsp ⊢
    have haddr : ((v Base +' k i).val ⟨loc, μ⟩).toNat = base + i := by simp [hbase]
    refine Ends.storeThen ?_ (by light_side [hbase]); rw [haddr]
    exact (ih (i + 1) _ (by omega)).mono (by simp; omega) fun _ ⟨hs, hf⟩ =>
      ⟨seg_cons.2 ⟨by rw [hf (base + i) (Or.inl (by omega)), Function.update_self]; rfl, by rw [Nat.add_assoc]; exact hs⟩,
       fun b hb => by rw [hf b (by omega), Function.update_of_ne (by omega)]⟩

def sharedA : Stmt :=
  .set AdrP3 (v Base +' k 32) ;; .set AdrP4 (v AdrP3 +' (v Levels +' k 1)) ;;
  .set AdrP7 (v AdrP4 +' (v Levels +' k 1)) ;; .set AdrP10 (v AdrP7 +' (v Levels +' k 1)) ;;
  .set AdrPas (v AdrP10 +' (v Levels +' k 1)) ;; .set AdrPhi (v AdrPas +' (v Levels +' k 2)) ;;
  .set AdrPsi (v AdrPhi +' k 70) ;; .set AdrMask (v AdrPsi +' k 70) ;;
  .call pPow [k 3, v Levels, v AdrP3] Void ;; .call pPow [k 4, v Levels, v AdrP4] Void ;;
  .call pPow [k 7, v Levels, v AdrP7] Void ;; .call pPow [k 10, v Levels, v AdrP10] Void ;;
  .set Outer (v Levels -' v Inner) ;; .set BlockRows (M (v AdrP3 +' v Outer)) ;;
  .set Leaves (M (v AdrP10 +' v Levels)) ;; .set Strings (M (v AdrP7 +' v Levels)) ;; .skip

def sharedB : Stmt :=
  .call pBinom [v Levels, v Inner, v AdrPas] Subsets ;; .call pSqrt [v Subsets] Root ;;
  .set Table (v Root *' v Root) ;; .call pCoef [v AdrPhi] Void ;;
  .call pSubsets [v Levels, v Inner, v Table, v AdrMask] Void ;;
  .set AdrBand (v AdrMask +' v Table *' v Levels) ;; .set AdrBlock (v AdrBand +' v Rows) ;;
  .set AdrDig3 (v AdrBlock +' v Rows) ;; .call pCounters [v Rows, v Root, v BlockRows, v AdrBand] Void ;;
  .call pDigits [v Rows, k 3, v Outer, v AdrDig3] Void ;; .set AdrDig4 (v AdrDig3 +' v Rows *' v Outer) ;;
  .call pDigits [v Cols, k 4, v Inner, v AdrDig4] Void ;; .set AdrEncA (v AdrDig4 +' v Cols *' v Inner) ;; .skip

def sharedBands : Stmt :=
  .ite (v Rows =' k 0) (.set Bands (k 0)) (.set Bands (M (v AdrBand +' (v Rows -' k 1)) +' k 1))

def sharedTimeA (c : ℕ) (p : Par) : ℕ := 4 * (c * (p.L + 1)) + 81

def sharedTimeB (c : ℕ) (p : Par) : ℕ :=
  c * (p.L + 1) ^ 2 + c * (Nat.sqrt p.K + 1) + c + c * ((p.KK + 1) * (p.L + 1)) + c * (p.N + 1) +
    c * ((p.N + 1) * (p.Lo + 1)) + c * ((p.D + 1) * (p.m + 1)) + 65

def sharedLoc0 (p : Par) (aX aY b0 : ℕ) : List ℤ :=
  [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def sharedLocA (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0, p.aP3 b0, p.aP4 b0, p.aP7 b0, p.aP10 b0, p.aPAS b0, p.aPHI b0, p.aPSI b0, p.aMASK b0, 0, 0] ++
  [(0 : ℤ), 0, 0, 0, 0, 0, 0, p.Lo, p.N0, 0, 0, 0, 0, p.T, p.S7, r]

def sharedLocB (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0, p.aP3 b0, p.aP4 b0, p.aP7 b0, p.aP10 b0, p.aPAS b0, p.aPHI b0, p.aPSI b0, p.aMASK b0, p.aBAND b0, p.aBLOCK b0] ++
  [(p.aDIG3 b0 : ℤ), p.aDIG4 b0, p.aENCA b0, 0, 0, 0, 0, p.Lo, p.N0, p.K, p.K0, p.KK, 0, p.T, p.S7, r]

structure SharedA (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends PowTables p b0 μ' where
  same : SameOutside μ μ' (p.aP3 b0) (p.aPAS b0 - p.aP3 b0)

structure SharedB (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends RowTables p b0 μ' where
  same : SameOutside μ μ' (p.aPAS b0) (p.aENCA b0 - p.aPAS b0)

structure SharedCallees (lim : Limits) (P : Program) (c : ℕ) : Prop where
  pow : PowSpec lim P c
  binom : BinomSpec lim P c
  sqrt : SqrtSpec lim P c
  coef : CoefSpec lim P c
  subsets : SubsetsSpec lim P c
  counters : CountersSpec lim P c
  digits : DigitsSpec lim P c

theorem Par.ten_T_le {p : Par} (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) : 10 * (p.T : ℤ) ≤ lim.word := by
  rw [pow_succ, Nat.mul_comm] at h10; exact_mod_cast h10

theorem sharedA_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d sharedA ⟨frame (sharedLoc0 p aX aY b0), μ⟩ (sharedTimeA c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocA p aX aY b0 r)) ∧ SharedA p b0 μ σ'.mem := by
  have hw := std.space_le; have h100 := std.const_le; have hplaces := p.places b0
  have hsizes := p.sizes hmL; have hTw := Par.ten_T_le h10
  have powT : ∀ (b dst : ℕ) (μ' : ℕ → ℤ), 1 ≤ b → b ≤ 10 → 1 ≤ dst → dst + (p.L + 1) ≤ lim.space →
      ∀ d', d' ≤ lim.depth → Meets lim P pPow d' [b, p.L, dst] μ' (c * (p.L + 1)) fun _ μ'' =>
        Seg μ'' dst (powList b (p.L + 1)) ∧ SameOutside μ' μ'' dst (p.L + 1) :=
    fun b dst μ' hb1 hb10 hd1 hdl => C.pow b p.L dst μ' hd1 hdl hb1 (le_trans (by exact_mod_cast Nat.pow_le_pow_left hb10 _) h10)
  unfold sharedA sharedTimeA sharedLoc0
  light_set (p.aP3 b0 : ℕ); light_set (p.aP4 b0 : ℕ); light_set (p.aP7 b0 : ℕ); light_set (p.aP10 b0 : ℕ)
  light_set (p.aPAS b0 : ℕ); light_set (p.aPHI b0 : ℕ); light_set (p.aPSI b0 : ℕ); light_set (p.aMASK b0 : ℕ)
  light_call (powT 3 (p.aP3 b0) μ (by omega) (by omega) (by omega) (by omega)) with rP3 μP3 ⟨sP3, fP3⟩
  light_call (powT 4 (p.aP4 b0) μP3 (by omega) (by omega) (by omega) (by omega)) with rP4 μP4 ⟨sP4, fP4⟩
  light_call (powT 7 (p.aP7 b0) μP4 (by omega) (by omega) (by omega) (by omega)) with rP7 μP7 ⟨sP7, fP7⟩
  light_call (powT 10 (p.aP10 b0) μP7 (by omega) (by omega) (by omega) (by omega)) with rP10 μP10 ⟨sP10, fP10⟩
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  have hA : SharedA p b0 μ μP10 :=
    ⟨⟨sP3.keep (by light_keep [lp]), sP4.keep (by light_keep [lp]), sP7.keep (by light_keep [lp]), sP10⟩,
     fun x hx => by rw [fP10 x (by omega), fP7 x (by omega), fP4 x (by omega), fP3 x (by omega)]⟩
  have read : ∀ {b a i : ℕ}, Seg μP10 a (powList b (p.L + 1)) → i ≤ p.L → μP10 (a + i) = (b ^ i : ℕ) :=
    fun h hi => by rw [h.get (by rw [length_powList]; omega), getElem_powList]
  have hN0 : μP10 (p.aP3 b0 + p.Lo) = (p.N0 : ℕ) := read hA.p3 (by omega)
  have hT : μP10 (p.aP10 b0 + p.L) = (p.T : ℕ) := read hA.p10 le_rfl
  have hS7 : μP10 (p.aP7 b0 + p.L) = (p.S7 : ℕ) := read hA.p7 le_rfl
  light_set (p.Lo : ℕ); light_set (p.N0 : ℕ) using hN0; light_set (p.T : ℕ) using hT; light_set (p.S7 : ℕ) using hS7
  exact ⟨⟨rP10, rfl⟩, hA⟩

theorem sharedB_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) (r0 : ℤ) :
    Ends lim P d sharedB ⟨frame (sharedLocA p aX aY b0 r0), μ⟩ (sharedTimeB c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocB p aX aY b0 r)) ∧ SharedB p b0 μ σ'.mem := by
  have hw := std.space_le; have h100 := std.const_le; have hplaces := p.places b0
  have hsizes := p.sizes hmL; have eKK : p.KK = p.K0 * p.K0 := rfl; have hTw := Par.ten_T_le h10
  unfold sharedB sharedTimeB sharedLocA
  light_call (C.binom p.L p.m (p.aPAS b0) μ (by omega) hmL
    (le_trans (by exact_mod_cast p.two_pow_le_T) (by omega : (p.T : ℤ) ≤ lim.word))) with r μPas ⟨hr, fPas⟩
  obtain rfl : r = (p.K : ℕ) := hr
  light_call (C.sqrt p.K μPas (by push_cast; omega)) with r μPas' ⟨hr, hμ⟩
  obtain rfl : r = (p.K0 : ℕ) := hr; obtain rfl : μPas = μPas' := hμ.symm
  light_set (p.KK : ℕ)
  light_call (C.coef (p.aPHI b0) μPas (by omega)) with rPhi μPhi ⟨sphi, spsi, fPhi⟩
  light_call (C.subsets p.L p.m p.KK (p.aMASK b0) μPhi (by omega) hmL p.KK_le_K (by push_cast; omega)) with rMask μMask ⟨smask, fMask⟩
  light_set (p.aBAND b0 : ℕ); light_set (p.aBLOCK b0 : ℕ); light_set (p.aDIG3 b0 : ℕ)
  light_call (C.counters p.N p.K0 p.N0 (p.aBAND b0) μMask (by omega) (by omega) (by omega) (by push_cast; omega)) with rBand μBand ⟨sband, fBand⟩
  light_call (C.digits p.N 3 p.Lo (p.aDIG3 b0) μBand (by omega) (by norm_num) (by push_cast; omega) (by omega)) with rDig3 μDig3 ⟨sdig3, fDig3⟩
  light_set (p.aDIG4 b0 : ℕ)
  light_call (C.digits p.D 4 p.m (p.aDIG4 b0) μDig3 (by omega) (by norm_num) (by push_cast; omega) (by omega)) with rDig4 μDig4 ⟨sdig4, fDig4⟩
  light_set (p.aENCA b0 : ℕ)
  have lphi := Spec.length_phiFlat; have lpsi := Spec.length_psiFlat
  have lowDig3 : ∀ x < p.aDIG4 b0, μDig4 x = μDig3 x := fun x hx => fDig4 x (Or.inl hx)
  have lowBand : ∀ x < p.aDIG3 b0, μDig4 x = μBand x := fun x hx => by rw [lowDig3 x (by omega), fDig3 x (Or.inl hx)]
  have lowMask : ∀ x < p.aBAND b0, μDig4 x = μMask x := fun x hx => by rw [lowBand x (by omega), fBand x (Or.inl hx)]
  have lowPhi : ∀ x < p.aMASK b0, μDig4 x = μPhi x := fun x hx => by rw [lowMask x (by omega), fMask x (Or.inl hx)]
  exact ⟨⟨rDig4, rfl⟩, ⟨⟨sphi.congr fun _ _ => lowPhi _ (by omega), spsi.congr fun _ _ => lowPhi _ (by omega),
    fun s hs => (smask s hs).congr fun i hi => lowMask _ (by rw [List.length_map, Spec.length_unrank] at hi; have := Nat.mul_add_lt_mul hs hi; omega),
    fun I hI => (lowBand _ (by omega)).trans (sband I hI).1,
    fun I hI => (lowBand _ (by omega)).trans (sband I hI).2,
    fun I hI => (sdig3 I hI).congr fun i hi => lowDig3 _ (by have hi' : i < p.Lo := (by simpa [ThreeSumApsp.digitList] using hi); have := Nat.mul_add_lt_mul hI hi'; omega),
    fun x hx => by have h := sdig4 x hx; rwa [Nat.mod_eq_of_lt (show x < 4 ^ p.m from hx)] at h⟩,
    fun x hx => by dsimp only; rw [fDig4 x (by omega), fDig3 x (by omega), fBand x (by omega), fMask x (by omega), fPhi x (by omega), fPas x (by omega)]⟩⟩

theorem SharedTables.bandTables {p : Par} {b0 : ℕ} {μ : ℕ → ℤ} (h : SharedTables p b0 μ) :
    BandTables p μ (p.aMASK b0) (p.aDIG3 b0) (p.aDIG4 b0) (p.aENCA b0) := by
  have := p.places b0; exact ⟨h.mask, h.dig3, h.dig4, by omega, by omega, by omega⟩

@[simp] def Par.bandsArgs (p : Par) (b0 tab enc : ℕ) : BandsArgs :=
  ⟨p.aMASK b0, p.aDIG3 b0, p.aDIG4 b0, p.aARR b0, p.aZS b0, tab, p.aP7 b0, p.aP10 b0, enc⟩

theorem SharedTables.bandsPre {p : Par} {b0 tab enc : ℕ} {μ : ℕ → ℤ} {coefs : List ℤ} {V : ℤ}
    (h : SharedTables p b0 μ) (hsp : p.sharedEnd b0 ≤ lim.space) (hV0 : 0 ≤ V)
    (hVB : 7 ^ (p.L + 1) * V ≤ lim.word) (coef : Seg μ tab coefs) (coef_le : tab + 70 ≤ enc)
    (le_enc : p.aENCA b0 ≤ enc) (enc_le : enc + p.nB * p.T ≤ p.aARR b0) :
    BandsPre lim p μ (p.bandsArgs b0 tab enc) coefs V := by
  have := p.places b0
  exact ⟨h.bandTables.mono le_enc, coef, coef_le, h.p7, by show p.aP7 b0 + (p.L + 1) ≤ enc; omega,
    h.p10, by show p.aP10 b0 + (p.L + 1) ≤ enc; omega, enc_le, by show p.aARR b0 + p.S7 ≤ p.aZS b0; omega,
    by show p.aZS b0 + p.S7 ≤ lim.space; omega, hV0, hVB⟩

theorem sharedBands_spec (std : Std lim) {d : ℕ} {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    (hsp : p.sharedEnd b0 ≤ lim.space) (μ : ℕ → ℤ) (r0 : ℤ) (tb : SharedTables p b0 μ) :
    Ends lim P d sharedBands ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ 13 fun σ' =>
      σ' = ⟨frame (setLocal (sharedLocB p aX aY b0 r0) Bands (p.nB : ℕ)), μ⟩ := by
  have hw := std.space_le; have h100 := std.const_le; have := p.places b0
  have hb : 0 < p.K0 * p.N0 := Nat.mul_pos (K0_pos hmL) (N0_pos _ _)
  have e : p.nB = (p.N + p.K0 * p.N0 - 1) / (p.K0 * p.N0) := rfl
  unfold sharedBands sharedLocB
  refine Ends.iteLast (fun hN => ?_) (fun hN => ?_)
  · have hN0 : p.N = 0 := by simpa using hN
    have hnB0 : p.nB = 0 := by rw [e, hN0, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
    exact Ends.setTo (p.nB : ℕ) rfl (by simp [hnB0]; omega)
  · have hNpos : 0 < p.N := Nat.pos_of_ne_zero (by simpa using hN)
    have hlast := tb.band (p.N - 1) (by omega)
    have haddr : ((p.aBAND b0 : ℤ) + ((p.N : ℤ) - 1)).toNat = p.aBAND b0 + (p.N - 1) := by omega
    have hle : (p.N - 1) / (p.K0 * p.N0) ≤ p.N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hnB : p.nB = (p.N - 1) / (p.K0 * p.N0) + 1 := by rw [e, ← Nat.add_div_right _ hb]; congr 1; omega
    generalize (p.N - 1) / (p.K0 * p.N0) = q at hlast hle hnB
    exact Ends.setTo (p.nB : ℕ) rfl (by light_side [haddr, hlast, hnB])

theorem SharedTables.of_parts {p : Par} {b0 : ℕ} {μ μA μB : ℕ → ℤ} (hA : SharedA p b0 μ μA)
    (hB : SharedB p b0 μA μB) : SharedTables p b0 μB := by
  have := p.places b0; have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  exact { hB.toRowTables with
    p3 := hA.p3.keep (by light_keep [hB.same, lp]), p4 := hA.p4.keep (by light_keep [hB.same, lp]),
    p7 := hA.p7.keep (by light_keep [hB.same, lp]), p10 := hA.p10.keep (by light_keep [hB.same, lp]) }

end Light.Sec2
