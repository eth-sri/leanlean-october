module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvLMHost

/-!
# Down-phase level math (D7), part 2: the buckets of the extracted chord ends

`DrvR.keyBkt Q N x` is `2 · #{arc starts below key x} + [key x is an arc start]`.

* `keyBkt_le`: at most `2 · #arcs + 1`;
* `key_lt_of_keyBkt_lt`: a smaller bucket means a smaller key;
* for `N = buildNF I Q L E` (`K > 0`): the arc starts increase strictly (`st_lt`), every arc
  other than the last ends at the next start (`key_e_eq`), the last one at the first start
  (`key_e_last_eq`);
* **`arc_of_bkt`**: a position on the closure of arc `j` has a bucket `b` with
  `j = arcA A b ∨ j = arcB A b` — every bucket meets at most two arcs.
-/

namespace Chazelle.Core.DrvLM

@[expose] public section

open DrvR (keyBkt OnArcKey)
open BuildNF (wposOf)
open Chazelle.Chain (sideInArc)

/-! ## Buckets and keys -/

variable {A j n b q R M q' a m k k' c i i' : ℕ} {x y : WPos} {l₁ l₂ L₂ : List (ℕ × ℕ × ℕ)}
  {Lx : ℕ → List (ℕ × ℕ × ℕ)}

theorem keyBkt_le (Q : Polygon) (N : NF) (x : WPos) : keyBkt Q N x ≤ 2 * N.arcs.length + 1 := by
  unfold keyBkt
  have := List.length_filter_le (fun j => decide (Q.interiorModel.key Q (N.arc j).s <
    Q.interiorModel.key Q x)) (List.range N.arcs.length)
  rw [List.length_range] at this
  split_ifs <;> omega

/-- Filtering a range by a stronger predicate, with a witness, is shorter. -/
theorem filter_range_lt {p p' : ℕ → Bool} (hpp : ∀ i, p i = true → p' i = true)
    (hj : j < A) (hj1 : p' j = true) (hj0 : p j = false) :
    ((List.range A).filter p).length < ((List.range A).filter p').length := by
  induction A with
  | zero => omega
  | succ A ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    have hle : ((List.range A).filter p).length ≤ ((List.range A).filter p').length :=
      (List.monotone_filter_right _ (by omega)).length_le
    grind

theorem keyBkt_mono (Q : Polygon) (N : NF)
    (h : Q.interiorModel.key Q y ≤ Q.interiorModel.key Q x) :
    keyBkt Q N y ≤ keyBkt Q N x := by
  classical
  rcases lt_or_eq_of_le h with h | h
  · unfold keyBkt
    have hle : ((List.range N.arcs.length).filter fun j =>
          decide (Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q y)).length ≤
        ((List.range N.arcs.length).filter fun j =>
          decide (Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q x)).length :=
      (List.monotone_filter_right _ (by grind)).length_le
    by_cases hex : ∃ j, j < N.arcs.length ∧
        Q.interiorModel.key Q (N.arc j).s = Q.interiorModel.key Q y
    · obtain ⟨j, hj, hjy⟩ := hex
      have hlt := auto filter_range_lt
        (p := fun j => decide (Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q y))
        (p' := fun j => decide (Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q x))
      rw [auto ite_eq_left]
      omega
    grind
  · unfold keyBkt; rw [h]

/-- **A smaller bucket means a smaller key.** -/
theorem key_lt_of_keyBkt_lt (Q : Polygon) (N : NF)
    (h : keyBkt Q N x < keyBkt Q N y) :
    Q.interiorModel.key Q x < Q.interiorModel.key Q y := by
  by_contra hc
  push Not at hc
  have := keyBkt_mono Q N hc
  omega

/-! ## Counting the ends of a bucket -/

section count

open DrvR (bcnt bfilt)

theorem bcnt_congr {bk bk' : ℕ → ℕ} (h : sameBelow n bk bk') :
    bcnt bk n b = bcnt bk' n b := by
  unfold bcnt bfilt
  congr 1
  refine List.filter_congr fun q hq => ?_
  rw [List.mem_range] at hq
  rw [h q hq]

section
variable (bk : ℕ → ℕ)

theorem bcnt_le (n b : ℕ) : bcnt bk n b ≤ n := by
  grind [bfilt, bcnt]

theorem bcnt_add (a c b : ℕ) :
    bcnt bk (a + c) b = bcnt bk a b + bcnt (fun q => bk (a + q)) c b := by
  induction c with
  | zero => simp [bcnt, bfilt]
  | succ c ih =>
    rw [← Nat.add_assoc, DrvR.bcnt_succ, ih, DrvR.bcnt_succ]
    omega

end

/-- The number of ends of `l` in bucket `b`. -/
noncomputable def cntB (Q : Polygon) (N : NF) (l : List (ℕ × ℕ × ℕ)) (b : ℕ) : ℕ :=
  bcnt (fun q => keyBkt Q N (DrvR.endPos l q)) (2 * l.length) b

theorem endPos_append_left (hq : q < 2 * l₁.length) :
    DrvR.endPos (l₁ ++ l₂) q = DrvR.endPos l₁ q := by
  grind [DrvR.endPos]

theorem endPos_append_right (l₁ l₂ : List (ℕ × ℕ × ℕ)) (q : ℕ) :
    DrvR.endPos (l₁ ++ l₂) (2 * l₁.length + q) = DrvR.endPos l₂ q := by
  grind [DrvR.endPos]

variable {Q : Polygon} {N : NF}

theorem cntB_nil (b : ℕ) : cntB Q N [] b = 0 := by simp [cntB, bcnt, bfilt]

theorem cntB_append (l₁ l₂ : List (ℕ × ℕ × ℕ)) (b : ℕ) :
    cntB Q N (l₁ ++ l₂) b = cntB Q N l₁ b + cntB Q N l₂ b := by
  unfold cntB
  rw [List.length_append, Nat.mul_add, bcnt_add]
  grind [endPos_append_left, endPos_append_right, bcnt_congr]

theorem cntB_flatMap (Lx : ℕ → List (ℕ × ℕ × ℕ)) (R b : ℕ) :
    cntB Q N ((List.range R).flatMap Lx) b = ∑ r ∈ Finset.range R, cntB Q N (Lx r) b := by
  induction R with
  | zero => simp [cntB_nil]
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, cntB_append, ih, Finset.sum_range_succ]
    simp

theorem length_flatMap_range (Lx : ℕ → List (ℕ × ℕ × ℕ)) (R : ℕ) :
    ((List.range R).flatMap Lx).length = ∑ r ∈ Finset.range R, (Lx r).length := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

/-- **A bucket fed by two regions** holds at most `4 M` ends. -/
theorem cntB_flat_le (rA rB : ℕ)
    (hM : ∀ r, r < R → (Lx r).length ≤ M)
    (hreg : ∀ r, r < R → ∀ q, q < 2 * (Lx r).length →
      keyBkt Q N (DrvR.endPos (Lx r) q) = b → r = rA ∨ r = rB) :
    cntB Q N ((List.range R).flatMap Lx) b ≤ 4 * M := by
  classical
  rw [cntB_flatMap]
  refine (Finset.sum_le_sum (show ∀ r ∈ Finset.range R, cntB Q N (Lx r) b ≤
      (if r = rA then 2 * M else 0) + (if r = rB then 2 * M else 0) by
      intro r hr
      by_cases hab : r = rA ∨ r = rB
      · grind [bcnt_le, cntB]
      · have h0 : cntB Q N (Lx r) b = 0 := by
          unfold cntB bcnt bfilt
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          grind
        omega)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  grind

end count

/-! ## The order of the new codes -/

/-- The positions of the new event codes. -/
theorem wposOf_new' {L : List (ℕ × ℕ × ℕ)} (_hq : q < 2 * L₂.length) :
    wposOf (L ++ L₂) (2 * L.length + q) = DrvR.endPos L₂ q := by
  grind [wposOf, BuildRegions.crec, DrvR.endPos]

/-- **Bucket order gives code order.** -/
theorem codeLe_of_keyBkt (Q : Polygon) (N : NF) {L : List (ℕ × ℕ × ℕ)}
    (hq : q < 2 * L₂.length) (hq' : q' < 2 * L₂.length)
    (h : keyBkt Q N (DrvR.endPos L₂ q) < keyBkt Q N (DrvR.endPos L₂ q')) :
    Q.interiorModel.codeLe Q (L ++ L₂) (2 * L.length + q) (2 * L.length + q') := by
  left
  grind [key_lt_of_keyBkt_lt, wposOf_new']

/-! ## The arcs of `buildNF` -/

section arcs

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-- The key of the start of arc `i`. -/
noncomputable def st (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (i : ℕ) : ℝ :=
  Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc i).s

/-- Equal keys between gap starts. -/
theorem kE_const (hsort : E.Pairwise (Q.interiorModel.codeLe Q L)) (hab : a ≤ b)
    (hb : b < E.length)
    (hgap : ∀ m, a ≤ m → m < b → m ∉ Q.interiorModel.gapStarts Q L E) :
    DrvD.kE Q.interiorModel Q L E a = DrvD.kE Q.interiorModel Q L E b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hm := hgap b hab (by omega)
    rw [DrvD.mem_gapStarts] at hm
    push Not at hm
    have h2 := (auto hm).2
    rwd [DrvD.kap_evs, DrvD.kap_evs] at h2
    have h3 := DrvD.kE_mono hsort (show b ≤ b + 1 by omega) hb
    grind

/-- A gap start index is some `gs k`. -/
theorem gs_of_mem (hm : m ∈ Q.interiorModel.gapStarts Q L E) :
    ∃ k, k < (Q.interiorModel.gapStarts Q L E).length ∧ DrvD.gs Q.interiorModel Q L E k = m := by
  obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.1 hm
  exact ⟨k, hk, by grind [DrvD.gs]⟩

theorem gs_strict (hk : k < (Q.interiorModel.gapStarts Q L E).length)
    (_hk' : k' < (Q.interiorModel.gapStarts Q L E).length)
    (h : DrvD.gs Q.interiorModel Q L E k < DrvD.gs Q.interiorModel Q L E k') : k < k' := by
  by_contra hc
  push Not at hc
  rcases lt_or_eq_of_le hc with hc | hc
  · have := auto DrvD.gs_lt_gs
    omega
  grind

/-! ## The bucket of a key -/

theorem len_filter_lt (c A : ℕ) :
    ((List.range A).filter fun i => decide (i < c)).length = min A c := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    grind

/-- The bucket of a key, from the number `c` of arc starts below it. -/
theorem keyBkt_eq
    (hA : (BuildNF.buildNF Q.interiorModel Q L E).arcs.length = A) (hc : c ≤ A)
    (h : ∀ i, i < A → (st Q L E i < Q.interiorModel.key Q x ↔ i < c)) :
    ((∃ i, i < A ∧ st Q L E i = Q.interiorModel.key Q x) →
      keyBkt Q (BuildNF.buildNF Q.interiorModel Q L E) x = 2 * c + 1) ∧
    ((¬ ∃ i, i < A ∧ st Q L E i = Q.interiorModel.key Q x) →
      keyBkt Q (BuildNF.buildNF Q.interiorModel Q L E) x = 2 * c) := by
  classical
  subst hA
  have hf : ((List.range (BuildNF.buildNF Q.interiorModel Q L E).arcs.length).filter fun j =>
      decide (Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s <
        Q.interiorModel.key Q x)) =
      (List.range (BuildNF.buildNF Q.interiorModel Q L E).arcs.length).filter
        fun i => decide (i < c) := by
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    exact decide_eq_decide.2 (h i hi)
  have hm := Nat.min_eq_right hc
  constructor
  · intro hex
    unfold st at hex
    grind [len_filter_lt, keyBkt]
  grind [len_filter_lt, st, keyBkt]

/-- The first arc of bucket `b` (`A` arcs). -/
def arcA (A b : ℕ) : ℕ := if b = 0 then A - 1 else (b - 1) / 2

/-- The second arc of bucket `b`. -/
def arcB (A b : ℕ) : ℕ := if b ≤ 1 then A - 1 else (b - 1) / 2 - 1

attribute [grind =] arcA arcB

variable (hK : 0 < L.length) (hperm : E.Perm (List.range (2 * L.length)))
  (hsort : E.Pairwise (Q.interiorModel.codeLe Q L))
include hK hperm hsort

omit hK hperm hsort in
theorem hElen (hK : 0 < L.length) (hperm : E.Perm (List.range (2 * L.length)))
    (_hsort : E.Pairwise (Q.interiorModel.codeLe Q L)) : 0 < E.length := by rw [hperm.length_eq, List.length_range]; omega

/-- **The arc starts increase strictly.** -/
theorem st_lt (hii : i < i') (hi' : i' < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length) :
    st Q L E i < st Q L E i' := by
  have hE := auto hElen
  rw [DrvD.arcs_length (M := Q.interiorModel) (Q := Q) (E := E) hK] at hi'
  unfold st
  rwd [DrvD.key_s, DrvD.key_s hK hi']
  have h1 := auto DrvD.gs_succ (M := Q.interiorModel) (Q := Q) (L := L) hE (j := i)
  have h2 := DrvD.gs_lt_gs hii hi'
  have h3 := DrvD.kE_mono hsort (show DrvD.gs Q.interiorModel Q L E i + 1 ≤
    DrvD.gs Q.interiorModel Q L E i' by omega) (DrvD.gs_lt_len hi')
  grind

theorem st_le (hii : i ≤ i')
    (hi' : i' < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length) :
    st Q L E i ≤ st Q L E i' := by
  rcases lt_or_eq_of_le hii with h | h
  · exact (auto st_lt).le
  grind

/-- **An arc other than the last ends at the next start.** -/
theorem key_e_eq (hj : j + 1 < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length) :
    Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e = st Q L E (j + 1) := by
  have hE := auto hElen
  rw [DrvD.arcs_length (M := Q.interiorModel) (Q := Q) (E := E) hK] at hj
  unfold st
  rw [auto DrvD.key_e, DrvD.key_s hK hj]
  have h2 := DrvD.gs_lt_gs
    (show j < j + 1 by omega) hj
  refine kE_const hsort (by omega) (DrvD.gs_lt_len hj) fun m hm1 hm2 hm => ?_
  obtain ⟨k, hk, rfl⟩ := gs_of_mem hm
  have := auto gs_strict _ hk (k := j)
  have := gs_strict hk hj hm2
  omega

/-- **The last arc ends at the first start.** -/
theorem key_e_last_eq :
    Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc
      ((BuildNF.buildNF Q.interiorModel Q L E).arcs.length - 1)).e = st Q L E 0 := by
  have hE := auto hElen
  obtain ⟨hA0, -⟩ := DrvD.gs_last (M := Q.interiorModel) (Q := Q) (L := L) hE
  rw [DrvD.arcs_length (M := Q.interiorModel) (Q := Q) (E := E) hK, DrvD.key_e_last hK hE]
  unfold st
  rw [DrvD.key_s hK hA0]
  refine kE_const hsort (Nat.zero_le _) (DrvD.gs_lt_len hA0) fun m _ hm2 hm => ?_
  obtain ⟨k, hk, rfl⟩ := gs_of_mem hm
  have := gs_strict hk hA0 hm2
  omega

/-- **Every bucket meets at most two arcs**: a position on the closure of arc `j` has a bucket
`b` with `j = arcA A b ∨ j = arcB A b`. -/
theorem arc_of_bkt
    (hj : j < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length)
    (hx : OnArcKey Q (BuildNF.buildNF Q.interiorModel Q L E) j x) :
    j = arcA (BuildNF.buildNF Q.interiorModel Q L E).arcs.length
        (keyBkt Q (BuildNF.buildNF Q.interiorModel Q L E) x) ∨
      j = arcB (BuildNF.buildNF Q.interiorModel Q L E).arcs.length
        (keyBkt Q (BuildNF.buildNF Q.interiorModel Q L E) x) := by
  have hlt : ∀ i i', i < i' → i' < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length →
      st Q L E i < st Q L E i' := fun i i' h1 h2 => st_lt hK hperm hsort h1 h2
  have hle : ∀ i i', i ≤ i' → i' < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length →
      st Q L E i ≤ st Q L E i' := fun i i' h1 h2 => st_le hK hperm hsort h1 h2
  have hke : (j + 1 < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length →
      Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e =
        st Q L E (j + 1)) ∧
      (j + 1 = (BuildNF.buildNF Q.interiorModel Q L E).arcs.length →
      Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e =
        st Q L E 0) := by
    grind [key_e_last_eq, key_e_eq]
  unfold OnArcKey at hx
  rw [show Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s =
      st Q L E j from rfl] at hx
  generalize hA : (BuildNF.buildNF Q.interiorModel Q L E).arcs.length = A at hlt hle hke hj ⊢
  have hkb := fun c (hc : c ≤ A) h => keyBkt_eq (x := x) hA hc h
  rcases hx with hx | hx | hx
  · -- the start of arc `j`
    have := (hkb j hj.le (by grind)).1 (by grind)
    grind
  · rcases Nat.lt_or_ge (j + 1) A with hj1 | hj1
    · rw [hke.1 hj1] at hx
      right; rw [(hkb (j + 1) hj1.le fun i hi => ⟨fun h => by
                   by_contra h'; grind,
                 fun h => by rw [hx]; exact hlt i (j + 1) h hj1⟩).1 ⟨j + 1, hj1, hx.symm⟩]; unfold arcB; rw [ite_eq_right (by omega)]; omega
    · rwd [hke.2] at hx
      have := (hkb 0 (Nat.zero_le _) fun i hi => ⟨fun h => by
          have := hle 0 i (by omega) hi; linarith, by omega⟩).1 (by grind)
      grind
  · rcases Nat.lt_or_ge (j + 1) A with hj1 | hj1
    · grind [sideInArc]
    · rwd [hke.2] at hx
      unfold sideInArc at hx
      rw [ite_eq_right (by have := hle 0 j (by omega) hj; linarith)] at hx
      rcases hx with hx | hx
      · have := (hkb A le_rfl fun i hi => ⟨fun _ => hi,
          fun _ => by have := hle i j (by omega) hj; linarith⟩).2 (by
            rintro ⟨i, hi, hie⟩
            have := hle i j (by omega) hj; linarith)
        grind
      · have := (hkb 0 (Nat.zero_le _) fun i hi => ⟨fun h => by
            have := hle 0 i (by omega) hi; linarith, by omega⟩).2 (by
            rintro ⟨i, hi, hie⟩
            have := hle 0 i (by omega) hi; linarith)
        grind

/-- **At most `4 M` ends per bucket.** -/
theorem bcnt_le_four {reg : ℕ → Set Point}
    (hregs : Q.interiorModel.NFRegs Q (BuildNF.buildNF Q.interiorModel Q L E) reg)
    (hM : ∀ r, r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions → (Lx r).length ≤ M)
    (hon : ∀ r, r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions →
      ∀ q, q < 2 * (Lx r).length →
        ∃ j ∈ ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs,
          OnArcKey Q (BuildNF.buildNF Q.interiorModel Q L E) j (DrvR.endPos (Lx r) q))
    (b : ℕ) :
    DrvR.bcnt (fun q => keyBkt Q (BuildNF.buildNF Q.interiorModel Q L E)
        (DrvR.endPos ((List.range (BuildNF.buildNF Q.interiorModel Q L E).nRegions).flatMap
          Lx) q))
      (2 * ((List.range (BuildNF.buildNF Q.interiorModel Q L E).nRegions).flatMap Lx).length)
      b ≤ 4 * M := by
  refine cntB_flat_le
    ((BuildNF.buildNF Q.interiorModel Q L E).arc
      (arcA (BuildNF.buildNF Q.interiorModel Q L E).arcs.length b)).reg
    ((BuildNF.buildNF Q.interiorModel Q L E).arc
      (arcB (BuildNF.buildNF Q.interiorModel Q L E).arcs.length b)).reg hM ?_
  intro r hr q hq hqb
  obtain ⟨j, hj, hjx⟩ := hon r hr q hq
  obtain ⟨hjA⟩ := (hregs.2.2.1.2.2.2 r hr j).1 hj
  grind [arc_of_bkt]
