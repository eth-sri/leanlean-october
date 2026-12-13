module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.BandArrayFacts

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

def bandLevel : Stmt :=
  .ite (M (v 19 +' v 26) =' k 0)
    (.set 23 (v 23 *' k 7 +' M (v 24)) ;; .set 24 (v 24 +' k 1))
    (.set 23 (v 23 *' k 7 +' k 3 +' M (v 25)) ;; .set 25 (v 25 +' k 1))

def bandCell : Stmt :=
  .set 23 (k 0) ;; .set 24 (v 13 +' v 21 *' (v 0 -' v 1)) ;; .set 25 (v 14 +' v 22 *' v 1) ;;
  .for 26 (v 0) bandLevel ;; .store (v 15 +' v 23) (M (v 9 +' v 21 *' v 10 +' v 22 *' v 11))

def bandRow : Stmt :=
  .set 21 (v 18 *' v 5 +' v 20) ;; .ite (v 21 <' v 2) (.for 22 (v 3) bandCell) .skip

def bandRows : Stmt :=
  .set 19 (v 12 +' (v 16 *' v 4 +' v 17) *' v 0) ;; .for 20 (v 5) bandRow

def bandBlock : Stmt :=
  .ite (v 8 =' k 0) (.set 18 (v 7 *' v 4 +' v 16)) (.set 18 (v 7 *' v 4 +' v 17)) ;; bandRows

def bandArrayBody : Stmt :=
  pass 16 (v 6) (v 15) (k 0) ;; .for 16 (v 4) (.for 17 (v 4) bandBlock)

def cBandArray : ℕ := 120

private structure BlockTmp where (h blk mrow : ℤ)
private structure RowTmp where (r row : ℤ)
private structure CellTmp where (k code outer inner lev : ℤ)
private structure InnerTmp where (block : BlockTmp) (row : RowTmp) (cell : CellTmp)

private abbrev bLoc (A : BandArgs) (g : ℤ) (H : BlockTmp) (R : RowTmp) (c : CellTmp) : List ℤ :=
  [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side, A.aA, A.sI, A.sK, A.mask,
    A.dig3, A.dig4, A.arr, g, H.h, H.blk, H.mrow, R.r, R.row, c.k, c.code, c.outer, c.inner, c.lev]

private abbrev bCodeTmp (k : ℤ) (bs : List Bool) (o i : List ℕ) (d3 d4 l : ℕ) (lev : ℤ) : CellTmp :=
  ⟨k, (codeUpTo bs o i l : ℕ), (d3 + (bs.take l).count false : ℕ), (d4 + (bs.take l).count true : ℕ), lev⟩

variable {lim : Limits} {P : Program} {d : ℕ} {A : BandArgs} {μ₀ μ : ℕ → ℤ} {T : List ℤ}

private structure CodeCtx (lim : Limits) (μ : ℕ → ℤ) (L mrow d3 d4 : ℕ) (bs : List Bool) (o i : List ℕ) : Prop where
  std : Std lim
  length : bs.length = L
  outer : bs.count false = o.length
  inner : bs.count true = i.length
  outer_lt : ∀ x ∈ o, x < 3
  inner_lt : ∀ x ∈ i, x < 4
  segB : SegB μ mrow bs
  segO : SegN μ d3 o
  segI : SegN μ d4 i
  spaceB : mrow + L ≤ lim.space
  spaceO : d3 + o.length ≤ lim.space
  spaceI : d4 + i.length ≤ lim.space
  space7 : 7 ^ L ≤ lim.space

private theorem bandCodeLoop_spec {mrow d3 d4 : ℕ} {bs : List Bool} {o i : List ℕ} {g h blk k lev₀ : ℤ}
    {R : RowTmp} {T' : ℕ} {Q : State → Prop} (ctx : CodeCtx lim μ A.p.L mrow d3 d4 bs o i)
    (done : ∀ c : CellTmp, c.k = k → c.code = (codeUpTo bs o i A.p.L : ℕ) → Q ⟨frame (bLoc A g ⟨h, blk, mrow⟩ R c), μ⟩)
    (hT : 28 * A.p.L + 6 ≤ T') :
    Ends lim P d (.for 26 (v 0) bandLevel) ⟨frame (bLoc A g ⟨h, blk, mrow⟩ R ⟨k, 0, d3, d4, lev₀⟩), μ⟩ T' Q := by
  light_facts ctx ctx.std
  refine Ends.for (fun l σ => σ = ⟨frame (bLoc A g ⟨h, blk, mrow⟩ R (bCodeTmp k bs o i d3 d4 l l)), μ⟩) A.p.L
    bandLevel.blockCost (by simp [update_frame_setLocal, bLoc, codeUpTo, ThreeSumApsp.ofDigitList])
    (fun l _ hl _ hσ => by
      subst hσ
      have hlen : l < bs.length := ctx.length ▸ hl
      have hbit := ctx.segB.get hlen
      have hcode := codeUpTo_succ (o := o) (i := i) hlen
      have hlt := codeUpTo_lt ctx.outer_lt ctx.inner_lt (show l + 1 ≤ bs.length from hlen)
      have hpow : 7 ^ (l + 1) ≤ 7 ^ A.p.L := Nat.pow_le_pow_right (by omega) hl
      have hfalse := List.count_take_succ_getD bs false hlen false
      have htrue := List.count_take_succ_getD bs true hlen false
      unfold bandLevel; cases hb : bs.getD l false
      · have hroom := List.count_take_lt hlen false hb
        have hcell := ctx.segO.read (ctx.outer ▸ hroom)
        rw [hb] at hbit hcode hfalse htrue
        simp only [Bool.false_eq_true, if_false, if_true] at hbit hcode hfalse htrue
        rw [hcode] at hlt; generalize o.getD ((bs.take l).count false) 0 = digit at hcell hcode hlt
        refine Ends.iteLast (fun _ => ?_) (fun hc => absurd (by simp [hbit]) hc)
        light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
        light_set (d3 + (bs.take (l + 1)).count false : ℕ) using hfalse
        exact ⟨by simp, by simp [update_frame_setLocal, bLoc, htrue]⟩
      · have hroom := List.count_take_lt hlen false hb
        have hcell := ctx.segI.read (ctx.inner ▸ hroom)
        rw [hb] at hbit hcode hfalse htrue
        simp only [if_true, reduceCtorEq, if_false, List.getD_map_of_lt (3 + ·) (ctx.inner ▸ hroom) 0 0] at hbit hcode hfalse htrue
        rw [hcode] at hlt; generalize i.getD ((bs.take l).count true) 0 = digit at hcell hcode hlt
        refine Ends.iteLast (fun hc => absurd hc (by simp [hbit])) (fun _ => ?_)
        light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
        light_set (d4 + (bs.take (l + 1)).count true : ℕ) using htrue
        exact ⟨by simp, by simp [update_frame_setLocal, bLoc, hfalse]⟩)
    (fun _ _ hσ => hσ ▸ done _ rfl rfl) (fun _ _ _ _ hσ => hσ ▸ by light_side)
    (by omega) (by simp [bandLevel]; omega)

private structure BandCtx (lim : Limits) (A : BandArgs) (μ₀ : ℕ → ℤ) (T : List ℤ) : Prop where
  std : Std lim
  hmL : A.p.m ≤ A.p.L
  space : A.arr + A.p.S7 ≤ lim.space
  aA_le : A.aA + A.p.N * A.p.D ≤ A.arr
  tabs : BandTables A.p μ₀ A.mask A.dig3 A.dig4 A.arr
  β_lt : A.β < A.p.nB
  idx : ∀ row < A.p.N, ∀ k < A.p.D, row * A.sI + k * A.sK < A.p.N * A.p.D
  T_len : T.length = A.p.S7
  entry : ∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D,
    T.getD (A.code g h r k) 0 = if A.rowNo g h r < A.p.N then μ₀ (A.aA + (A.rowNo g h r * A.sI + k * A.sK)) else 0
  zero : ∀ c : ℕ, (∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D, c ≠ A.code g h r k) → T.getD c 0 = 0

private def Covered (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r k : ℕ) : Prop :=
  μ (A.arr + A.code g h r k) = T.getD (A.code g h r k) 0

private def CoveredRow (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r : ℕ) : Prop :=
  A.rowNo g h r < A.p.N → ∀ k < A.p.D, Covered A T μ g h r k

private theorem BandCtx.places (C : BandCtx lim A μ₀ T) :
    (lim.space : ℤ) ≤ lim.word ∧ 100 ≤ lim.word ∧ A.p.m ≤ A.p.L ∧ A.arr + A.p.S7 ≤ lim.space ∧
      A.aA + A.p.N * A.p.D ≤ A.arr ∧ A.mask + A.p.KK * A.p.L ≤ A.arr ∧
      A.dig3 + A.p.N * A.p.Lo ≤ A.arr ∧ A.dig4 + A.p.D * A.p.m ≤ A.arr ∧
      A.p.N ≤ A.p.N * A.p.D ∧ A.p.L.choose A.p.m ≤ A.p.S7 ∧ A.p.K0 ≤ A.p.S7 ∧ A.p.N0 ≤ A.p.S7 ∧ A.p.L < A.p.S7 :=
  ⟨C.std.space_le, C.std.const_le, C.hmL, C.space, C.aA_le, C.tabs.mask_le, C.tabs.dig3_le,
    C.tabs.dig4_le, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)), A.p.sizes_le_S7⟩

private theorem coverLoop {X : Type} {arr n rounds b cnt T' : ℕ} {hi : Expr} {body : Stmt}
    (shape : ℤ → X → List ℤ) (fact : ℕ → (ℕ → ℤ) → Prop)
    (keep : ∀ j μ' μ'', fact j μ' → OverwrittenWith T arr n μ' μ'' → fact j μ'')
    (round : ∀ j < rounds, ∀ x μ', OverwrittenWith T arr n μ μ' →
      Ends lim P d body ⟨frame (shape j x), μ'⟩ b fun σ' => ∃ x' μ'',
        σ' = ⟨frame (shape j x'), μ''⟩ ∧ OverwrittenWith T arr n μ' μ'' ∧ fact j μ'')
    (z₀ : ℤ) (x₀ : X)
    (hset : ∀ z x z', setLocal (shape z x) cnt z' = shape z' x := by intros; rfl)
    (hat : ∀ z x, frame (shape z x) cnt = z := by intros; rfl)
    (hbound : ∀ z x μ', hi.Gives lim ⟨frame (shape z x), μ'⟩ rounds := by intros; light_side)
    (hrounds : (rounds : ℤ) ≤ lim.word := by omega)
    (hT : rounds * (hi.cost + b + 7) + hi.cost + 5 ≤ T' := by light_time) :
    Ends lim P d (.for cnt hi body) ⟨frame (shape z₀ x₀), μ⟩ T' fun σ' => ∃ x μ',
      σ' = ⟨frame (shape rounds x), μ'⟩ ∧ OverwrittenWith T arr n μ μ' ∧ ∀ j < rounds, fact j μ' := by
  refine Ends.forShape (fun j x μ' => ⟨frame (shape j x), μ'⟩)
    (fun j μ' => OverwrittenWith T arr n μ μ' ∧ ∀ j' < j, fact j' μ') rounds b x₀
    ⟨.refl, fun _ hj' => absurd hj' (by omega)⟩ (fun j x μ' hj ⟨hext, hcov⟩ =>
      (round j hj x μ' hext).mono le_rfl fun _ ⟨x', μ'', hσ, hext', hnew⟩ =>
        ⟨x', μ'', hσ, hext.trans hext', fun j' hj' =>
          (Nat.lt_succ_iff_lt_or_eq.1 hj').elim (fun h => keep j' _ _ (hcov j' h) hext') (fun h => h ▸ hnew)⟩)
    (fun x μ' h => ⟨x, μ', rfl, h⟩)
    (by simp only [update_frame_setLocal, hset, Nat.cast_zero]) (fun _ _ _ _ _ => hbound _ _ _)
    (fun _ _ _ => hat _ _) (fun _ _ _ => by simp only [update_frame_setLocal, hset, Nat.cast_add, Nat.cast_one]) hrounds hT

private def tBandCell (p : Par) : ℕ := 28 * p.L + 36
private def tBandCol (p : Par) : ℕ := p.D * (tBandCell p + 8) + 6
private def tBandRow (p : Par) : ℕ := tBandCol p + 10
private def tBandRows (p : Par) : ℕ := p.N0 * (tBandRow p + 8) + 6
private def tBandBlock (p : Par) : ℕ := tBandRows p + 20
private def tBandH (p : Par) : ℕ := p.K0 * (tBandBlock p + 8) + 6
private def tBandG (p : Par) : ℕ := p.K0 * (tBandH p + 8) + 6

private theorem bandColLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    {g h r : ℕ} (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (c : CellTmp) :
    Ends lim P d (.for 22 (v 3) bandCell) ⟨frame (bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ ⟨r, (A.rowNo g h r : ℕ)⟩ c), μ⟩
      (tBandCol A.p) fun σ' => ∃ (c' : CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ ⟨r, (A.rowNo g h r : ℕ)⟩ c'), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ k < A.p.D, Covered A T μ' g h r k := by
  have hplaces := C.places; have hD : A.p.D ≤ A.p.N * A.p.D := Nat.le_mul_of_pos_left _ (by omega)
  refine (coverLoop (b := tBandCell A.p) (rounds := A.p.D)
    (shape := fun z (c : CellTmp) => bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ ⟨r, (A.rowNo g h r : ℕ)⟩ { c with k := z })
    (fact := fun k μ' => Covered A T μ' g h r k) (keep := fun _ _ _ hc hext => hext.keep (BandArgs.code_lt ..) hc)
    (round := fun k hk c' μ' hext => ?_) c.k c (hT := by simp [tBandCol]; ring_nf; omega)).mono le_rfl
    fun _ ⟨_, μ', hσ, hfacts⟩ => ⟨_, μ', hσ, hfacts⟩
  have same' := same.trans hext.1
  have hdig3 := Nat.mul_add_le_mul hrow (le_refl A.p.Lo); have hdig4 := Nat.mul_add_le_mul hk (le_refl A.p.m)
  have hidx := C.idx _ hrow k hk; have hcode := A.code_lt g h r k
  have hval : μ' (A.aA + (A.rowNo g h r * A.sI + k * A.sK)) = T.getD (A.code g h r k) 0 := by
    rw [C.entry g hg h hh r hr k hk, if_pos hrow]; exact same' _ (Or.inl (by omega))
  obtain ⟨hKK, hchoose⟩ := subsetIndex_lt A.p hg hh
  have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
  have hLo : A.p.Lo = A.p.L - A.p.m := rfl; have hS7 : A.p.S7 = 7 ^ A.p.L := rfl
  have hmaskRow : A.maskRow g h = A.mask + (g * A.p.K0 + h) * A.p.L := rfl
  have hdigits := C.tabs.hdig3 _ hrow; rw [A.rowNo_mod g h hr] at hdigits
  have ctx : CodeCtx lim μ' A.p.L (A.maskRow g h) (A.dig3 + A.rowNo g h r * A.p.Lo) (A.dig4 + k * A.p.m)
      (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) (ThreeSumApsp.digitList 3 (A.p.L - A.p.m) r) (ThreeSumApsp.digitList 4 A.p.m k) :=
    ⟨C.std, Spec.length_unrank .., by rw [Spec.count_false_unrank hchoose, ThreeSumApsp.length_digitList],
     by rw [Spec.count_unrank hchoose, ThreeSumApsp.length_digitList],
     fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega), fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega),
     (C.tabs.hmask _ hKK).keep, hdigits.keep, (C.tabs.hdig4 k hk).keep, by omega,
     by rw [ThreeSumApsp.length_digitList]; omega, by rw [ThreeSumApsp.length_digitList]; omega, by omega⟩
  generalize A.rowNo g h r = row at *
  have houter : (row : ℤ) * ((A.p.L : ℤ) - A.p.m) = ((row * A.p.Lo : ℕ) : ℤ) := by
    rw [Nat.cast_mul, show A.p.Lo = A.p.L - A.p.m from rfl, Nat.cast_sub C.hmL]
  have haddr : ((A.aA : ℤ) + row * A.sI + k * A.sK).toNat = A.aA + (row * A.sI + k * A.sK) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast, Nat.add_assoc]
  unfold bandCell tBandCell
  light_set 0; light_set (A.dig3 + row * A.p.Lo : ℕ) using houter; light_set (A.dig4 + k * A.p.m : ℕ)
  refine Ends.next _ (bandCodeLoop_spec ctx ?_ le_rfl)
  rintro ⟨_, _, outer, inner, lev⟩ rfl rfl
  rw [show codeUpTo _ _ _ A.p.L = A.code g h r k from codeUpTo_unrank ..]
  light_store (A.arr + A.code g h r k) (T.getD (A.code g h r k) 0) using haddr, hval
  exact ⟨⟨k, (A.code g h r k : ℕ), outer, inner, lev⟩, _, rfl, .write (BandArgs.code_lt ..), Function.update_self ..⟩

private theorem bandRowLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    {g h : ℕ} (hg : g < A.p.K0) (hh : h < A.p.K0) (R : RowTmp) (c : CellTmp) :
    Ends lim P d (.for 20 (v 5) bandRow) ⟨frame (bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ R c), μ⟩
      (tBandRows A.p) fun σ' => ∃ (x : RowTmp × CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ x.1 x.2), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  refine (coverLoop (b := tBandRow A.p) (rounds := A.p.N0)
    (shape := fun z (x : RowTmp × CellTmp) => bLoc A g ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩ { x.1 with r := z } x.2)
    (fact := fun r μ' => CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext hrow k hk => hext.keep (BandArgs.code_lt ..) (hc hrow k hk))
    (round := fun r hr x μ' hext => ?_) R.r (R, c) (hT := by simp [tBandRows]; ring_nf; omega)).mono le_rfl
    fun _ ⟨x, μ', hσ, hfacts⟩ => ⟨(_, x.2), μ', hσ, hfacts⟩
  have hsmall := BandArgs.rowNo_lt C.β_lt hg hh hr; have hrowNo : A.rowNo g h r = A.blockNo g h * A.p.N0 + r := rfl
  unfold bandRow tBandRow; light_set (A.rowNo g h r : ℕ) using hrowNo
  refine Ends.iteLast (fun hc => (bandColLoop_spec C (same.trans hext.1) hg hh hr (by simp at hc; omega) x.2).mono (by simp)
      fun _ ⟨c', μ'', hσ, hext', hcov⟩ => ⟨(⟨r, (A.rowNo g h r : ℕ)⟩, c'), μ'', hσ, hext', fun _ => hcov⟩)
    (fun hc => Ends.skip ⟨(⟨r, (A.rowNo g h r : ℕ)⟩, x.2), μ', rfl, .refl, fun hrow => absurd hrow (by simp at hc; omega)⟩)

private theorem bandArray_spec (C : BandCtx lim A μ₀ T) :
    Ends lim P d bandArrayBody ⟨frame [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side,
        A.aA, A.sI, A.sK, A.mask, A.dig3, A.dig4, A.arr], μ₀⟩ (cBandArray * bandArrayShape A.p) fun σ' =>
      Seg σ'.mem A.arr T ∧ SameOutside μ₀ σ'.mem A.arr A.p.S7 := by
  have hplaces := C.places
  have htime : A.p.S7 * 13 + 6 + tBandG A.p ≤ cBandArray * bandArrayShape A.p := by
    have hD : 1 ≤ A.p.D := Nat.pow_pos (by omega); have hN0 : 1 ≤ A.p.N0 := N0_pos _ _
    have hK0 : A.p.K0 ≤ A.p.K0 * A.p.K0 := Nat.le_mul_self _
    have hKK : A.p.K0 * A.p.K0 ≤ A.p.K0 * A.p.K0 * A.p.N0 := Nat.le_mul_of_pos_right _ hN0
    have hrows : A.p.K0 * A.p.K0 * A.p.N0 ≤ A.p.K0 * A.p.K0 * A.p.N0 * A.p.D := Nat.le_mul_of_pos_right _ hD
    have : tBandG A.p = 28 * (A.p.K0 * A.p.K0 * A.p.N0 * A.p.D * A.p.L) + 44 * (A.p.K0 * A.p.K0 * A.p.N0 * A.p.D) +
        24 * (A.p.K0 * A.p.K0 * A.p.N0) + 34 * (A.p.K0 * A.p.K0) + 14 * A.p.K0 + 6 := by
      unfold tBandG tBandH tBandBlock tBandRows tBandRow tBandCol tBandCell; ring
    have : cBandArray * bandArrayShape A.p = 120 * A.p.S7 + 120 * (A.p.K0 * A.p.K0 * A.p.N0 * A.p.D * A.p.L) +
        120 * (A.p.K0 * A.p.K0 * A.p.N0 * A.p.D) + 120 * A.p.L + 120 := by
      unfold cBandArray bandArrayShape Par.KK; ring
    omega
  have hcleared : SameOutside μ₀ (wrote μ₀ A.arr (fun _ => 0) A.p.S7) A.arr A.p.S7 := sameOutside_wrote le_rfl
  refine Ends.next (A.p.S7 * 13 + 6) (Ends.pass (c := 16) (x := 6) (y := 15) (dst := A.arr) (n := A.p.S7) (fun _ => 0)
    (fun _ _ => ⟨by light_side, rfl⟩) ?_ C.std.space_le C.space rfl rfl (hT := by simp)) (by omega)
  rw [update_frame_setLocal, ← frame_append_zeros _ 10]
  refine (coverLoop (b := tBandH A.p) (rounds := A.p.K0)
    (shape := fun z (x : InnerTmp) => bLoc A z x.block x.row x.cell)
    (fact := fun g μ' => ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext h hh r hr hrow k hk => hext.keep (BandArgs.code_lt ..) (hc h hh r hr hrow k hk))
    (round := fun g hg x μ₁ hext₁ =>
      (coverLoop (b := tBandBlock A.p) (rounds := A.p.K0)
        (shape := fun z (x : InnerTmp) => bLoc A g { x.block with h := z } x.row x.cell)
        (fact := fun h μ' => ∀ r < A.p.N0, CoveredRow A T μ' g h r)
        (keep := fun _ _ _ hc hext r hr hrow k hk => hext.keep (BandArgs.code_lt ..) (hc r hr hrow k hk))
        (round := fun h hh x μ₂ hext₂ => by
          have hsmall := BandArgs.rowNo_lt C.β_lt hg hh (N0_pos A.p.L A.p.m)
          have hrows : ∀ {T'}, tBandRows A.p + 10 ≤ T' →
              Ends lim P d bandRows ⟨frame (bLoc A g ⟨h, (A.blockNo g h : ℕ), x.block.mrow⟩ x.row x.cell), μ₂⟩ T'
                fun σ' => ∃ (x' : InnerTmp) (μ' : ℕ → ℤ), σ' = ⟨frame (bLoc A g { x'.block with h := h } x'.row x'.cell), μ'⟩ ∧
                  OverwrittenWith T A.arr A.p.S7 μ₂ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := fun hT' => by
            obtain ⟨hKK, _⟩ := subsetIndex_lt A.p hg hh; have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
            have hprod : (((g * A.p.K0 + h) * A.p.L : ℕ) : ℤ) = ((g : ℤ) * A.p.K0 + h) * A.p.L := by push_cast; rfl
            light_set (A.maskRow g h : ℕ) using BandArgs.maskRow
            exact (bandRowLoop_spec C ((hcleared.trans hext₁.1).trans hext₂.1) hg hh x.row x.cell).mono (by simp; omega)
              fun _ ⟨y, μ', hσ, hfacts⟩ => ⟨⟨⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩, y.1, y.2⟩, μ', hσ, hfacts⟩
          unfold bandBlock tBandBlock
          refine Ends.iteThen
            (fun hc => Ends.setToThen _ (hrows (by simp)) (by have hs : A.side = 0 := (by simpa using hc); simp [abs_le, BandArgs.blockNo, hs] at hsmall ⊢; omega))
            (fun hc => Ends.setToThen _ (hrows (by simp)) (by have hs : ¬ A.side = 0 := (by simpa using hc); simp [abs_le, BandArgs.blockNo, hs] at hsmall ⊢; omega)))
        x.block.h x (hT := by simp [tBandH]; ring_nf; omega)).mono le_rfl
        fun _ ⟨x', μ', hσ, hfacts⟩ => ⟨⟨_, x'.row, x'.cell⟩, μ', hσ, hfacts⟩)
    A.p.S7 ⟨⟨0, 0, 0⟩, ⟨0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩ (hT := le_rfl)).mono (by unfold tBandG at htime; simp; ring_nf at htime ⊢; omega) ?_
  rintro ⟨_, μ'⟩ ⟨_, _, hσ, hext, hcov⟩; dsimp only at hσ hext hcov ⊢; cases hσ
  refine ⟨fun c hc => ?_, hcleared.trans hext.1⟩
  have hc7 : c < A.p.S7 := C.T_len ▸ hc; rw [← List.getD_eq_getElem T 0 hc]
  have hzero : T.getD c 0 = 0 → μ' (A.arr + c) = T.getD c 0 := fun h0 => (hext.2 c hc7).elim (fun h => by rw [h, wrote_done hc7, h0]) id
  by_cases hx : ∃ g < A.p.K0, ∃ h < A.p.K0, ∃ r < A.p.N0, ∃ k < A.p.D, c = A.code g h r k
  · obtain ⟨g, hg, h, hh, r, hr, k, hk, rfl⟩ := hx
    by_cases hrow : A.rowNo g h r < A.p.N
    · exact hcov g hg h hh r hr hrow k hk
    · exact hzero (by rw [C.entry g hg h hh r hr k hk, if_neg hrow])
  · exact hzero (C.zero c fun g hg h hh r hr k hk hce => hx ⟨g, hg, h, hh, r, hr, k, hk, hce⟩)

theorem bandArrayL_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayLSpec lim P cBandArray := fun p hmL β aX mask dig3 dig4 arr μ X hsp hX hXle htab hβ _ _ =>
  ⟨bandArrayBody, hP, bandArray_spec (A := ⟨p, β, 0, aX, p.D, 1, mask, dig3, dig4, arr⟩)
    ⟨std, hmL, hsp, hXle, htab, hβ,
     fun _ hrow _ hk => by dsimp only at hrow hk ⊢; have := Nat.mul_add_le_mul hrow (le_refl p.D); omega,
     Spec.length_arrL _,
     fun g hg h hh r hr k hk => (Spec.bandArrayL_at hmL X β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans (by
       change padRows X (BandArgs.rowNo ⟨p, β, 0, aX, p.D, 1, mask, dig3, dig4, arr⟩ g h r) ⟨k, hk⟩ = _
       generalize BandArgs.rowNo ⟨p, β, 0, aX, p.D, 1, mask, dig3, dig4, arr⟩ g h r = row; unfold padRows
       split_ifs with hrow
       · rw [← hX ⟨_, hrow⟩ ⟨k, hk⟩]; dsimp only [Par.D]; congr 1; omega
       · rfl),
     fun c hc => Spec.bandArrayL_eq_zero hmL X β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2⟩⟩

theorem bandArrayR_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayRSpec lim P cBandArray := fun p hmL β aY mask dig3 dig4 arr μ Y hsp hY hYle htab hβ _ _ =>
  ⟨bandArrayBody, hP, bandArray_spec (A := ⟨p, β, 1, aY, 1, p.N, mask, dig3, dig4, arr⟩)
    ⟨std, hmL, hsp, by rwa [Nat.mul_comm], htab, hβ,
     fun _ hrow _ hk => by dsimp only at hrow hk ⊢; have := Nat.mul_add_le_mul hk (le_refl p.N); rw [Nat.mul_comm p.N p.D]; omega,
     Spec.length_arrR _,
     fun g hg h hh r hr k hk => (Spec.bandArrayR_at hmL Y β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans (by
       change padCols Y ⟨k, hk⟩ (BandArgs.rowNo ⟨p, β, 1, aY, 1, p.N, mask, dig3, dig4, arr⟩ g h r) = _
       generalize BandArgs.rowNo ⟨p, β, 1, aY, 1, p.N, mask, dig3, dig4, arr⟩ g h r = row; unfold padCols
       split_ifs with hrow
       · rw [← hY ⟨k, hk⟩ ⟨_, hrow⟩]; dsimp only; congr 1; omega
       · rfl),
     fun c hc => Spec.bandArrayR_eq_zero hmL Y β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2⟩⟩

end Light.Sec2
