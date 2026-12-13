/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec2.Tiling
public import ThreeSumApsp.Spec.Sec2.Theorem5.Arrays
public import ThreeSumApsp.Spec.Sec2.Theorem5.Subsets
public import ThreeSumApsp.Util.Counting
public import ThreeSumApsp.Util.Index
public import ThreeSumApsp.Util.Weave

@[expose] public section

namespace ThreeSumApsp.Spec

theorem tableIndex_lt (L m : ℕ) (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (gh.1 : ℕ) * K0 L m + gh.2 < L.choose m :=
  (Nat.mul_add_lt_mul gh.1.isLt gh.2.isLt).trans_le (Nat.sqrt_le _)

def stdLayout {L m : ℕ} (hmL : m ≤ L) : Layout L m where
  hmL := hmL
  rowIdx := (codeEquiv 3 (L - m)).symm
  colIdx := (codeEquiv 3 (L - m)).symm
  innerIdx := (strEquiv pairEquiv m).symm
  table gh := maskSet L (unrank L m (gh.1 * K0 L m + gh.2))
  table_card gh := card_maskSet_unrank (tableIndex_lt L m gh)
  table_injective gh gh' h := by
    obtain ⟨hg, hh⟩ := Nat.mul_add_inj_of_lt gh.2.isLt gh'.2.isLt
      (eq_of_maskSet_unrank_eq (tableIndex_lt L m gh) (tableIndex_lt L m gh') h)
    exact Prod.ext (Fin.ext hg) (Fin.ext hh)

private theorem codeOuter_rowIdx {L m : ℕ} (hmL : m ≤ L) (k : Fin (N0 L m)) :
    codeOuter ((stdLayout hmL).rowIdx k) = k :=
  congrArg Fin.val ((codeEquiv 3 (L - m)).apply_symm_apply k)

private theorem codeInner_innerIdx {L m : ℕ} (hmL : m ≤ L) (k : Fin (D m)) :
    codeInner ((stdLayout hmL).innerIdx k) = k :=
  congrArg Fin.val ((strEquiv pairEquiv m).apply_symm_apply k)

theorem ofFn_glue {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    List.ofFn (glue Q hQ inner outer)
      = weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner) := by
  refine List.ext_getElem (by simp [length_maskOf]) fun n hn hweave => ?_
  replace hn : n < L := by simpa using hn
  have hcnt : ((maskOf Q).take n).count true = (Q.filter fun x : Fin L => (x : ℕ) < n).card ∧
      ((maskOf Q).take n).count false = (Qᶜ.filter fun x : Fin L => (x : ℕ) < n).card := by
    constructor <;> rw [maskOf, List.count_take_ofFn] <;> congr 1 <;> ext x <;> simp [and_comm]
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 hweave, getD_weaveList,
    if_pos (by rwa [length_maskOf]), hcnt.1, hcnt.2, getD_maskOf Q hn]
  by_cases hmem : (⟨n, hn⟩ : Fin L) ∈ Q
  · obtain ⟨k, hk⟩ := exists_innerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Q hQ k
    rw [show ((Q.orderEmbOfFin hQ k : Fin L) : ℕ) = n from congrArg Fin.val hk] at hcount
    rw [← hk, glue_innerLevel, hk, hcount]; simp [hmem]
  · obtain ⟨k, hk⟩ := exists_outerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Qᶜ (card_compl_of_card_eq Q hQ) k
    rw [show ((Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ) k : Fin L) : ℕ) = n from
      congrArg Fin.val hk] at hcount
    rw [← hk, glue_outerLevel, hk, hcount]; simp [hmem]

theorem code_glue (b : ℕ) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    code b (glue Q hQ inner outer)
      = ofDigitList b (weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner)) := by
  rw [code_eq_ofDigitList, ofFn_glue]

def outDigits (m : ℕ) (mask : List Bool) (rI rJ : List ℕ) : List ℕ :=
  weaveList mask (List.zipWith (fun x y => 3 * x + y) rI rJ) (List.replicate m 9)

@[simp] theorem length_outDigits {m : ℕ} {mask : List Bool} {rI rJ : List ℕ} :
    (outDigits m mask rI rJ).length = mask.length := length_weaveList ..

theorem getD_outDigits_of_true {m ℓ : ℕ} {mask : List Bool} {rI rJ : List ℕ}
    (hm : mask.count true = m) (hℓ : ℓ < mask.length) (hb : mask.getD ℓ false = true) :
    (outDigits m mask rI rJ).getD ℓ 0 = 9 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_pos hb,
    List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

theorem getD_outDigits_of_false {m ℓ : ℕ} {mask : List Bool} {rI rJ : List ℕ}
    (hI : rI.length = mask.count false) (hJ : rJ.length = mask.count false)
    (hℓ : ℓ < mask.length) (hb : mask.getD ℓ false = false) :
    (outDigits m mask rI rJ).getD ℓ 0
      = 3 * rI.getD ((mask.take ℓ).count false) 0 + rJ.getD ((mask.take ℓ).count false) 0 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_neg (by rw [hb]; exact Bool.false_ne_true),
    List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem lt_of_mem_outDigits {m : ℕ} {mask : List Bool} {rI rJ : List ℕ}
    (hI : ∀ x ∈ rI, x < 3) (hJ : ∀ y ∈ rJ, y < 3) :
    ∀ d ∈ outDigits m mask rI rJ, d < 10 := by
  refine lt_of_mem_weaveList (by norm_num) (fun d hd => ?_) fun d hd => by
    rw [List.eq_of_mem_replicate hd]; norm_num
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [List.length_zipWith, lt_min_iff] at hi
  have := hI _ (List.getElem_mem hi.1); have := hJ _ (List.getElem_mem hi.2)
  rw [List.getElem_zipWith]; omega

theorem codeO_outStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r c : OuterStr L m) :
    codeO (outStrOf Q hQ r c)
      = ofDigitList 10 (outDigits m (maskOf Q) (List.ofFn fun k => (r k : ℕ))
          (List.ofFn fun k => (c k : ℕ))) := by
  rw [outStrOf, codeO, codeStr, map_glue Q hQ (fun z => ((outEquiv z : Fin 10) : ℕ)),
    code_glue, outDigits, ← List.ofFn_const]
  simp only [outEquiv_apply, outIdx]
  congr 2; exact List.ext_getElem (by simp) fun n _ _ => by simp

def maskNo (L m I J : ℕ) : ℕ := I / N0 L m % K0 L m * K0 L m + J / N0 L m % K0 L m

def outDigitsOfPos (L m I J : ℕ) : List ℕ :=
  outDigits m (unrank L m (maskNo L m I J)) (digitList 3 (L - m) (I % N0 L m))
    (digitList 3 (L - m) (J % N0 L m))

def outCodeOfPos (L m I J : ℕ) : ℕ := ofDigitList 10 (outDigitsOfPos L m I J)

@[simp] theorem length_outDigitsOfPos (L m I J : ℕ) : (outDigitsOfPos L m I J).length = L := by
  rw [outDigitsOfPos, length_outDigits, length_unrank]

theorem digitList_outCodeOfPos (L m I J : ℕ) :
    digitList 10 L (outCodeOfPos L m I J) = outDigitsOfPos L m I J := by
  have h := digitList_ofDigitList (outDigitsOfPos L m I J)
    (lt_of_mem_outDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_outDigitsOfPos] at h

theorem codeO_outStrOfPos {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) :
    codeO (outStrOfPos (stdLayout hmL) I J) = outCodeOfPos L m I J := by
  have hof : ∀ k : Fin (N0 L m), (List.ofFn fun ℓ => ((stdLayout hmL).rowIdx k ℓ : ℕ)) =
      digitList 3 (L - m) k := fun k =>
    (digitList_codeStr (Equiv.refl (Fin 3)) _).symm.trans (congrArg (digitList 3 (L - m)) (codeOuter_rowIdx hmL k))
  rw [outStrOfPos, codeO_outStrOf, outCodeOfPos, outDigitsOfPos,
    show maskOf ((stdLayout hmL).table _) = unrank L m _ from maskOf_maskSet _ (length_unrank _ _ _)]
  change ofDigitList 10 (outDigits m _ (List.ofFn fun ℓ => ((stdLayout hmL).rowIdx _ ℓ : ℕ))
    (List.ofFn fun ℓ => ((stdLayout hmL).rowIdx _ ℓ : ℕ))) = _
  rw [hof, hof]; rfl

def gluedDigits (mask : List Bool) (o i : List ℕ) : List ℕ := weaveList mask o (i.map (3 + ·))

@[simp] theorem length_gluedDigits (mask : List Bool) (o i : List ℕ) :
    (gluedDigits mask o i).length = mask.length := length_weaveList ..

theorem lt_of_mem_gluedDigits {mask : List Bool} {o i : List ℕ} (ho : ∀ x ∈ o, x < 3)
    (hi : ∀ x ∈ i, x < 4) : ∀ d ∈ gluedDigits mask o i, d < 7 :=
  lt_of_mem_weaveList (by norm_num) (fun d hd => (ho d hd).trans (by norm_num)) fun d hd => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd; have := hi x hx; omega

def gluedCode (L m : ℕ) (mask : List Bool) (r k : ℕ) : ℕ :=
  ofDigitList 7 (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))

theorem gluedCode_lt {L : ℕ} (m : ℕ) {mask : List Bool} (hmask : mask.length = L) (r k : ℕ) :
    gluedCode L m mask r k < 7 ^ L := by
  have hlt := ofDigitList_lt (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))
    (lt_of_mem_gluedDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_gluedDigits, hmask] at hlt

private theorem codeStr_glue {α : Type} (e : α ≃ Fin 7) {inner : Fin 2 × Fin 2 → α}
    {outer : Fin 3 → α} (hinner : ∀ p, (e (inner p) : ℕ) = 3 + pairIdx p)
    (houter : ∀ i, (e (outer i) : ℕ) = i) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r : OuterStr L m) (π : InnerStr m) :
    codeStr e (glue Q hQ (fun k => inner (π k)) fun k => outer (r k))
      = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) := by
  rw [gluedCode, gluedDigits, codeOuter, codeInner, digitList_codeStr, digitList_codeStr,
    List.map_ofFn, codeStr, map_glue Q hQ (fun s => ((e s : Fin 7) : ℕ)), code_glue]
  simp only [hinner, houter, pairEquiv_apply, Equiv.refl_apply, Function.comp_def]

theorem codeL_leftStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r : OuterStr L m)
    (π : InnerStr m) :
    codeL (leftStrOf Q hQ r π) = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) :=
  codeStr_glue leftEquiv (inner := fun p => .p p.1 p.2) (fun p => leftIdx_p p.1 p.2)
    (fun _ => rfl) Q hQ r π

theorem codeR_rightStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (π : InnerStr m)
    (c : OuterStr L m) :
    codeR (rightStrOf Q hQ π c) = gluedCode L m (maskOf Q) (codeOuter c) (codeInner π) :=
  codeStr_glue rightEquiv (inner := fun p => .q p.1 p.2) (fun p => rightIdx_q p.1 p.2)
    (fun _ => rfl) Q hQ c π

theorem bandArrayL_at {L m N : ℕ} (hmL : m ≤ L) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) (r : Fin (N0 L m)) (k : Fin (D m)) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) r k) 0
      = padRows X ((β * K0 L m + g) * N0 L m + r) k := by
  have hc : gluedCode L m (unrank L m (g * K0 L m + h)) r k =
      codeL (leftStrOf ((stdLayout hmL).table (g, h)) ((stdLayout hmL).table_card (g, h))
        ((stdLayout hmL).rowIdx r) ((stdLayout hmL).innerIdx k)) := by
    rw [codeL_leftStrOf, codeOuter_rowIdx, codeInner_innerIdx]; exact congrArg (gluedCode L m · _ _) (maskOf_maskSet _ (length_unrank _ _ _)).symm
  rw [hc, getD_arrL, bandArrayL, arrayL_leftStrOf, bandFamilyL_table, rowBlock,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem bandArrayR_at {L m N : ℕ} (hmL : m ≤ L) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) (c : Fin (N0 L m)) (k : Fin (D m)) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) c k) 0
      = padCols Y k ((β * K0 L m + h) * N0 L m + c) := by
  have hc : gluedCode L m (unrank L m (g * K0 L m + h)) c k =
      codeR (rightStrOf ((stdLayout hmL).table (g, h)) ((stdLayout hmL).table_card (g, h))
        ((stdLayout hmL).innerIdx k) ((stdLayout hmL).colIdx c)) := by
    rw [codeR_rightStrOf, show (stdLayout hmL).colIdx c = (stdLayout hmL).rowIdx c from rfl,
      codeOuter_rowIdx, codeInner_innerIdx]
    exact congrArg (gluedCode L m · _ _) (maskOf_maskSet _ (length_unrank _ _ _)).symm
  rw [hc, getD_arrR, bandArrayR, arrayR_rightStrOf, bandFamilyR_table, colBlock,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem bandArrayL_eq_zero {L m N : ℕ} (hmL : m ≤ L) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (r : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) r k) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero leftEquiv _ fun u hcode => ?_
  rw [bandArrayL, arrayL]
  split_ifs with hcard
  · rw [bandFamilyL_eq_zero _ X β fun gh hgh => ?_]; rfl
    have hu := leftStr_eq_leftStrOf ((stdLayout hmL).table_card gh) hgh.symm hcard
    refine hpos gh.1 gh.2 ((stdLayout hmL).rowIdx.symm (outerPartL u hcard))
      ((stdLayout hmL).innerIdx.symm (innerPartL u hcard)) ?_
    rw [← hcode]; conv_lhs => rw [hu]
    change codeL _ = _
    rw [codeL_leftStrOf, show maskOf ((stdLayout hmL).table gh) = unrank L m _ from
        maskOf_maskSet _ (length_unrank _ _ _),
      show codeOuter (outerPartL u hcard) = ((stdLayout hmL).rowIdx.symm (outerPartL u hcard) : ℕ) from by
        have := codeOuter_rowIdx hmL ((stdLayout hmL).rowIdx.symm (outerPartL u hcard)); simpa using this,
      show codeInner (innerPartL u hcard) = ((stdLayout hmL).innerIdx.symm (innerPartL u hcard) : ℕ) from by
        have := codeInner_innerIdx hmL ((stdLayout hmL).innerIdx.symm (innerPartL u hcard)); simpa using this]
  · rfl

theorem bandArrayR_eq_zero {L m N : ℕ} (hmL : m ≤ L) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (c : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) c k) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero rightEquiv _ fun v hcode => ?_
  rw [bandArrayR, arrayR]
  split_ifs with hcard
  · rw [bandFamilyR_eq_zero _ Y β fun gh hgh => ?_]; rfl
    have hv := rightStr_eq_rightStrOf ((stdLayout hmL).table_card gh) hgh.symm hcard
    refine hpos gh.1 gh.2 ((stdLayout hmL).colIdx.symm (outerPartR v hcard))
      ((stdLayout hmL).innerIdx.symm (innerPartR v hcard)) ?_
    rw [← hcode]; conv_lhs => rw [hv]
    change codeR _ = _
    rw [codeR_rightStrOf, show maskOf ((stdLayout hmL).table gh) = unrank L m _ from
        maskOf_maskSet _ (length_unrank _ _ _),
      show codeOuter (outerPartR v hcard) = ((stdLayout hmL).colIdx.symm (outerPartR v hcard) : ℕ) from by
        have := codeOuter_rowIdx hmL ((stdLayout hmL).colIdx.symm (outerPartR v hcard))
        change codeOuter ((stdLayout hmL).colIdx ((stdLayout hmL).colIdx.symm _)) = _ at this
        simpa using this,
      show codeInner (innerPartR v hcard) = ((stdLayout hmL).innerIdx.symm (innerPartR v hcard) : ℕ) from by
        have := codeInner_innerIdx hmL ((stdLayout hmL).innerIdx.symm (innerPartR v hcard)); simpa using this]
  · rfl

end ThreeSumApsp.Spec
