module

public import ThreeSumApsp.Programs.Sec4.Theorem30.Directory
public import ThreeSumApsp.Programs.Sec4.Theorem30.RoutineFacts
public import ThreeSumApsp.Spec.Sec4.Theorem30.PartialSums

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

def queryAtReads : Stmt :=
  .set 3 (M (v 2 +' k Dir.levels)) ;; .set 4 (M (v 2 +' k Dir.inner)) ;;
  .set 5 (M (v 2 +' k Dir.switch)) ;; .set 6 (M (v 2 +' k Dir.outer)) ;;
  .set 7 (M (v 2 +' k Dir.blocks)) ;; .set 8 (M (v 2 +' k Dir.bands)) ;;
  .set 9 (M (v 2 +' k Dir.leaves)) ;; .set 10 (M (v 2 +' k Dir.band)) ;;
  .set 11 (M (v 2 +' k Dir.block)) ;; .set 12 (M (v 2 +' k Dir.digits)) ;;
  .set 13 (M (v 2 +' k Dir.sharedEnd)) ;; .set 14 (M (v 10 +' v 0)) ;; .set 15 (M (v 10 +' v 1))

def queryAtAreas : Stmt :=
  .set 16 (v 13 +' v 3 +' v 3) ;; .set 17 (v 16 +' v 3) ;;
  .set 18 (v 17 +' v 4 +' k 1) ;; .set 19 (v 18 +' v 8 *' v 8)

def queryAtOut : Stmt :=
  .call Proc.outDigits [M (v 11 +' v 0), M (v 11 +' v 1), v 12 +' v 0 *' v 6, v 12 +' v 1 *' v 6,
    M (v 2 +' k Dir.mask), v 7, v 3, v 13] 20

def queryAtCore : Stmt :=
  .call Proc.queryCore [M (v 2 +' k Dir.encA) +' v 14 *' v 9, M (v 2 +' k Dir.encB) +' v 15 *' v 9,
    v 19, M (v 18 +' (v 14 *' v 8 +' v 15)), v 13, v 17, v 16, v 3, v 4, v 5] 0

def queryAtBody : Stmt := queryAtReads ;; queryAtAreas ;; queryAtOut ;; queryAtCore

def queryAtRead (p : Sec2.Par) (t b0 I J : ℕ) : List ℤ :=
  [I, J, b0, p.L, p.m, t, p.Lo, p.K0, p.nB, p.T, p.aBAND b0, p.aBLOCK b0, p.aDIG3 b0, aWD p b0,
    (I / (p.K0 * p.N0) : ℕ), (J / (p.K0 * p.N0) : ℕ)]

def queryAtLocals (p : Sec2.Par) (t b0 I J : ℕ) : List ℤ :=
  queryAtRead p t b0 I J ++ [(aBOX p b0 : ℤ), aSS p b0, aROOTS p b0, aTR p b0]

section Proof
variable {lim : Limits} {P : Program} {d : ℕ} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L}
  {aX aY b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {U : ℤ} {μ : ℕ → ℤ}

theorem queryAtAreas_spec (hlim : Lim30 lim p t b0 U) (I J : ℕ) :
    Ends lim P d queryAtAreas ⟨frame (queryAtRead p t b0 I J), μ⟩ 50
      (· = ⟨frame (queryAtLocals p t b0 I J), μ⟩) := by
  light_facts hlim hlim.std; obtain ⟨⟩ := areas p t b0; unfold queryAtLocals queryAtRead
  have htr : ((aROOTS p b0 + p.nB * p.nB : ℕ) : ℤ) = aTR p b0 := by exact_mod_cast (by omega : aROOTS p b0 + p.nB * p.nB = aTR p b0)
  have hsq0 : (0 : ℤ) ≤ (p.nB : ℤ) * p.nB := by positivity
  push_cast at htr
  light_set (aBOX p b0 : ℕ); light_set (aSS p b0 : ℕ); light_set (aROOTS p b0 : ℕ); light_set (aTR p b0 : ℕ); rfl

theorem segN_of_segB {μ : ℕ → ℤ} {a : ℕ} {l : List Bool} (h : Sec2.SegB μ a l) :
    SegN μ a (l.map fun b => if b then 1 else 0) := by
  unfold Sec2.SegB at h; unfold SegN; rw [List.map_map]; convert h using 2; funext b; cases b <;> simp

def outArgs (p : Sec2.Par) (b0 I J : ℕ) : OutDigitsArgs :=
  ⟨I / p.N0 % p.K0, J / p.N0 % p.K0, p.aDIG3 b0 + I * p.Lo, p.aDIG3 b0 + J * p.Lo, p.aMASK b0, p.K0,
    p.L, aWD p b0, p.m, digitList 3 p.Lo (I % p.N0), digitList 3 p.Lo (J % p.N0)⟩

def tileOf (p : Sec2.Par) (I J : ℕ) : ℕ := I / (p.K0 * p.N0) * p.nB + J / (p.K0 * p.N0)

def coreArgs (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (I J : ℕ) : QueryCoreArgs :=
  ⟨p.L, p.m, t, encRow p hmL X (I / (p.K0 * p.N0)), encCol p hmL Y (J / (p.K0 * p.N0)),
    outStrOfPos (stdLayout hmL) I J, p.aENCA b0 + I / (p.K0 * p.N0) * p.T, p.aENCB b0 + J / (p.K0 * p.N0) * p.T,
    aTR p b0, (dsTries p t hmL X Y).root (tileOf p I J), aWD p b0, aSS p b0, aBOX p b0, (dsTries p t hmL X Y).cells⟩

theorem abs_enc_mul_le (hlim : Lim30 lim p t b0 U) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (β β' : ℕ) (τ : Leaf p.L) :
    |encRow p hmL X β τ * encCol p hmL Y β' τ| ≤ lim.word := by
  obtain ⟨hrow, hcol⟩ := abs_enc_le hmL X Y U hU hX hY β β'; rw [abs_mul]
  exact ((mul_le_mul (hrow τ) (hcol τ) (abs_nonneg _) ((abs_nonneg _).trans (hrow τ))).trans
    (le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ (by norm_num)))).trans hlim.value

section Tile
variable (I J : Fin p.N)

theorem tileOf_lt (hmL : p.m ≤ p.L) : tileOf p I J < p.nB * p.nB :=
  Nat.mul_add_lt_mul (bandOf_lt_numBands hmL p.N I I.isLt) (bandOf_lt_numBands hmL p.N J J.isLt)

theorem getElem?_tileOf :
    (tileList p.nB (encRow p hmL X) (encCol p hmL Y))[tileOf p I J]? =
      some ⟨arrT (coreArgs p t hmL b0 X Y I J).encA, arrT (coreArgs p t hmL b0 X Y I J).encB⟩ :=
  getElem?_tileList p.nB _ _ (bandOf_lt_numBands hmL p.N I I.isLt) (bandOf_lt_numBands hmL p.N J J.isLt)

variable (ht : t ≤ p.m)
include ht

theorem coreArgs_walk (l : List ℕ) (hl : l ∈ boxesOf p.m t (digitsO (coreArgs p t hmL b0 X Y I J).η)) :
    WalkOK (coreArgs p t hmL b0 X Y I J).T (coreArgs p t hmL b0 X Y I J).root l :=
  walkOK_allTries ht (getElem?_tileOf (t := t) (b0 := b0) I J) (card_innerSetO_outStrOfPos (stdLayout hmL) I J) hl

theorem coreArgs_sums (hlim : Lim30 lim p t b0 U) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (j : ℕ) :
    |((coreArgs p t hmL b0 X Y I J).terms.take j).sum| ≤ lim.word := by
  obtain ⟨hrow, hcol⟩ := abs_enc_le hmL X Y U hU hX hY ((I : ℕ) / (p.K0 * p.N0)) ((J : ℕ) / (p.K0 * p.N0))
  have hcard := card_innerSetO_outStrOfPos (stdLayout hmL) I J
  have hterms := queryTerms_allTries ht (getElem?_tileOf (t := t) (hmL := hmL) (b0 := b0) (X := X) (Y := Y) I J) hcard
  rw [QueryCoreArgs.terms]
  exact (congrArg (fun l => |(l.take j).sum|) hterms).trans_le ((abs_query_partial_sum_le hrow hcol ht hcard j).trans hlim.value)

theorem coreArgs_value :
    trieQuery p.m t (arrT (coreArgs p t hmL b0 X Y I J).encA) (arrT (coreArgs p t hmL b0 X Y I J).encB)
      (coreArgs p t hmL b0 X Y I J).T (coreArgs p t hmL b0 X Y I J).root (digitsO (coreArgs p t hmL b0 X Y I J).η) = (X * Y) I J :=
  (trieQuery_allTries ht _ _ (getElem?_tileOf I J) (card_innerSetO_outStrOfPos (stdLayout hmL) I J)).trans
    (Theorem30.correct t ht (stdLayout hmL) X Y I J)

end Tile
end Proof
end Light.Sec4
