module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRBSort

/-!
# Down-phase driver (RAM side): sorting every bucket

After the bucket distribution (`bktS`), `bsLoop` sorts the segment of every bucket `b ≤ A`
(`[bstart b, bstart (b + 1))` of the array `R`) in place by the event comparator (`sortBack`).
With buckets ordered by the comparator (`b q < b q' → codeLe (base + q) (base + q')`), the whole
array is then sorted (`bsLoop_exec`): a `codeLe`-sorted permutation of the new codes.
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs SortL BuildRam

@[expose] public section

/-! ## The program -/

variable {m bk m₁ : ℕ → ℕ} {n A base R b Cb Sb Rb D T j : ℕ} {c₀ d : Config} {M : Model}
  {L : List (ℕ × ℕ × ℕ)}

/-- One bucket: its start and length, sort in place, next bucket. -/
def bsBody : Stmt :=
  block [.addN 210057 210037 210050, .loadN 210052 210057, .addN 210057 210036 210050,
      .loadN 210053 210057, .subN 210054 210053 210052, .addN 210055 210048 210052] ;;
    sortBack ;; .instr (.addN 210050 210050 210034)

/-- **Sort every bucket.** -/
def bsLoop : Stmt := .whileLtN 210050 210039 bsBody

/-! ## Lists -/

/-- The array split into its buckets. -/
theorem seg_flat (bk m : ℕ → ℕ) (n R : ℕ) :
    ∀ b, seg m R (bstart bk n b) =
      (List.range b).flatMap fun b' => seg m (R + bstart bk n b') (bcnt bk n b') := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih => rw [bstart_succ, seg_add, ih, List.range_succ, List.flatMap_append]; simp

/-- The bucket segments of `bktList`. -/
theorem seg_bkt (hA : ∀ q, q < n → bk q ≤ A)
    (h : seg m R n = bktList bk n A base) (hb : b ≤ A) :
    seg m (R + bstart bk n b) (bcnt bk n b) = (bfilt bk n b).map (base + ·) := by
  have hn := bstart_all hA
  have hl := seg_flat bk m n R (A + 1)
  rw [hn, h] at hl
  unfold bktList at hl
  have hle : b + 1 ≤ A + 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  -- split both sides at bucket `b`
  have hsplit : ∀ (f : ℕ → List ℕ), (List.range (A + 1)).flatMap f =
      (List.range b).flatMap f ++ f b ++ ((List.range d).map (b + 1 + ·)).flatMap f := by
    intro f
    rw [hd, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
    simp
  rw [hsplit, hsplit] at hl
  have hlen : ((List.range b).flatMap fun b' => (bfilt bk n b').map (base + ·)).length =
      ((List.range b).flatMap fun b' => seg m (R + bstart bk n b') (bcnt bk n b')).length := by
    rw [← seg_flat, seg_length]
    have := bktPre_length (bk := bk) n b base
    unfold bktPre at this; omega
  have hlen2 : (seg m (R + bstart bk n b) (bcnt bk n b)).length =
      ((bfilt bk n b).map (base + ·)).length := by rw [seg_length, List.length_map]; rfl
  rw [List.append_assoc, List.append_assoc] at hl
  exact (List.append_inj (List.append_inj hl hlen).2 hlen2.symm).1.symm

/-! ## The loop -/

/-- The band-`bDownDrv` registers the bucket loop writes. -/
def Bbl (r : ℕ) : Bool := decide (210050 ≤ r ∧ r ≤ 210059)

attribute [grind =] Bbl

theorem wrM_bs1 : wrM Bbl (block [.addN 210057 210037 210050, .loadN 210052 210057,
    .addN 210057 210036 210050, .loadN 210053 210057, .subN 210054 210053 210052,
    .addN 210055 210048 210052]) = true := by decide

/-- The fixed data of the bucket loop: the model descriptor, the chord list `L` with its event
records, the arrays of the bucket distribution. -/
structure BsEnv (P : Polygon) (W : ℕ) (m₁ : ℕ → ℕ) (bk : ℕ → ℕ) (n A base Cb Sb Rb D T : ℕ)
    (M : Model) (L : List (ℕ × ℕ × ℕ)) : Prop where
  good : P.GoodEnv
  hw : hostWords P.n ≤ W
  bkA : ∀ q, q < n → bk q ≤ A
  hS : Sb = Cb + (A + 1)
  hR : Rb = Sb + (A + 1)
  cnt : ∀ b, b ≤ A → m₁ (Cb + b) = bstart bk n (b + 1)
  st : ∀ b, b ≤ A → m₁ (Sb + b) = bstart bk n b
  wf : ModelDescWF P Cb m₁ D
  desc : ModelDescAt m₁ D P.sheared M
  ok : M.ChordTriplesOK P.sheared L
  recs : RecsAt m₁ T L
  hT : T + 8 * L.length ≤ Cb
  codes : base + n ≤ 2 * L.length

/-- The invariant of the bucket loop. -/
structure BsI (P : Polygon) (W : ℕ) (c₀ : Config) (m₁ : ℕ → ℕ) (bk : ℕ → ℕ)
    (n A base Cb Sb Rb D T : ℕ) (M : Model) (L : List (ℕ × ℕ × ℕ)) (j : ℕ) (d : Config) : Prop where
  wb : WordsBounded W d
  r34 : d.nreg 210034 = 1
  r36 : d.nreg 210036 = Cb
  r37 : d.nreg 210037 = Sb
  r39 : d.nreg 210039 = A + 1
  r48 : d.nreg 210048 = Rb
  r50 : d.nreg 210050 = j
  r40 : d.nreg 40000 = D
  r42 : d.nreg 42000 = T
  r42' : d.nreg 42001 = 2 * L.length
  alloc : Rb + n ≤ d.nreg ALLOC
  low : ∀ a, a < Rb → d.nmem a = m₁ a
  done : ∀ b, b < j → (seg d.nmem (Rb + bstart bk n b) (bcnt bk n b)).Perm
    ((bfilt bk n b).map (base + ·)) ∧
    (seg d.nmem (Rb + bstart bk n b) (bcnt bk n b)).Pairwise (M.codeLe P.sheared L)
  todo : ∀ b, j ≤ b → b ≤ A →
    seg d.nmem (Rb + bstart bk n b) (bcnt bk n b) = (bfilt bk n b).map (base + ·)
  fr : ∀ r, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → Bbl r = false → r ≠ ALLOC →
    d.nreg r = c₀.nreg r
  r43 : ∀ r, 43000 ≤ r → r < 44000 → d.nreg r = c₀.nreg r
  rr : ∀ r, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → Bbl r = false →
    d.rreg r = c₀.rreg r
  rm : ∀ a, a < Rb + n → d.rmem a = c₀.rmem a
  out : d.output = c₀.output

/-- The cost of one bucket. -/
def bsCost (bk : ℕ → ℕ) (n b : ℕ) : ℕ := SortR.sortCost 11010 (bcnt bk n b) + 7 * bcnt bk n b + 12

section exec

variable {P : Polygon} {W : ℕ}

section
variable (E : BsEnv P W m₁ bk n A base Cb Sb Rb D T M L)
include E

set_option maxHeartbeats 2000000 in
theorem bsBody_exec
    (hj : j < A + 1)
 (I : BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L j d)
    (hroom : d.nreg ALLOC + bsCost bk n j + 1 ≤ W) :
    ∃ d' k, Exec P W bsBody d d' k ∧ BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L (j + 1) d' ∧
      k ≤ bsCost bk n j ∧ d'.nreg ALLOC ≤ d.nreg ALLOC + bsCost bk n j := by
  have hst := auto E.st j
  have hcn := auto E.cnt j
  have hSb : Sb + j < Rb := by grind [BsEnv.hR]
  have hCb : Cb + j < Rb := by rw [E.hR, E.hS]; omega
  have hl1 := I.low _ hSb
  have hl2 := I.low _ hCb
  have hbn := bstart_le E.bkA (show j + 1 ≤ A + 1 by omega)
  have hsucc := bstart_succ (bk := bk) n j
  have hW : Rb + n + 1 ≤ W := by have := I.alloc; omega
  -- the bucket's segment
  obtain ⟨d₁, k₁, e₁, hk₁, v55, v54, v50, hm₁, hf₁⟩ : runsEq P W (block [.addN 210057 210037 210050,
      .loadN 210052 210057, .addN 210057 210036 210050, .loadN 210053 210057,
      .subN 210054 210053 210052, .addN 210055 210048 210052]) d 6 d₁,
    d₁.nreg 210055 = Rb + bstart bk n j ∧ d₁.nreg 210054 = bcnt bk n j ∧
      d₁.nreg 210050 = j ∧ d₁.nmem = d.nmem ∧ FrameM Bbl d d₁ := by
    obtain ⟨d₁, k₁, e₁, hk₁, v55, v54, v50, hm₁⟩ : runsEq P W (block [.addN 210057 210037 210050,
        .loadN 210052 210057, .addN 210057 210036 210050, .loadN 210053 210057,
        .subN 210054 210053 210052, .addN 210055 210048 210052]) d 6 d₁,
      d₁.nreg 210055 = Rb + bstart bk n j ∧ d₁.nreg 210054 = bcnt bk n j ∧
        d₁.nreg 210050 = j ∧ d₁.nmem = d.nmem := by
      have w := I.wb
      exec_block
      all_goals grind [BsI.r37, BsI.r48, BsI.r36, BsI.r50]
    exact ⟨d₁, k₁, e₁, hk₁, v55, v54, v50, hm₁, exec_frameM e₁ wrM_bs1⟩
  have g₁ := hf₁.1
  have hlow₁ : sameBelow Rb d₁.nmem m₁ := fun a ha => by rw [hm₁]; exact I.low a ha
  obtain ⟨hM₁, hwf₁⟩ := auto desc_agree E.wf E.desc (m' := d₁.nmem)
  have hA₁ : d₁.nreg ALLOC = d.nreg ALLOC := by grind
  have hseg₁ : seg d₁.nmem (Rb + bstart bk n j) (bcnt bk n j) = (bfilt bk n j).map (base + ·) := by
    grind [BsI.todo]
  -- sort the segment
  obtain ⟨d₂, k₂, e₂, hk₂, w₂, hperm, hsort, hm₂, hA₂, hA₂', g₂, rr₂, rm₂, o₂, v40, v42, v42', v43⟩ :=
    sortBack_exec E.good E.hw d₁ e₁.wb_right (T := T) v55 v54
      (by grind [BsI.r34]) (by grind [BsI.r40])
      (by grind [BsI.r42]) (by grind [BsI.r42'])
      (hwf₁.mono (by have := I.alloc; omega)) hM₁ E.ok (fun c hc => by
      obtain ⟨a1⟩ := E.recs c hc
      have hT := E.hT
      grind)
      (by have := I.alloc; rw [hA₁]; have := E.hT; omega)
      (by rw [hA₁]; have := I.alloc; omega)
      (by rw [hseg₁]; intro x hx; rw [List.mem_map] at hx
          obtain ⟨q, hq, rfl⟩ := hx; rw [mem_bfilt] at hq; have := E.codes; omega)
      (by rw [hA₁]; unfold bsCost at hroom; omega)
  -- the next bucket
  have v50₂ : d₂.nreg 210050 = j := by
    grind
  have v34₂ : d₂.nreg 210034 = 1 := by
    grind [BsI.r34]
  have e₃ := auto Exec.addN (P := P) w₂ 210050 210050 210034
  set d₃ := { d₂ with nreg := upd d₂.nreg 210050 (d₂.nreg 210050 + d₂.nreg 210034) }
    with hd₃
  have g₃ : keeps d₃ d₂ [210050] := by grind
  have bcb : ∀ r, Bbl r = false → Bcb r = false := by grind
  -- registers of band `bDownDrv` other than the loop's
  have k21 : agreesOn r d₃ d, 210000 ≤ r → r < 220000 → Bbl r = false := by
    grind
  have hst' := hsucc.symm
  refine ⟨d₃, k₁ + (k₂ + 1), e₁ ;; e₂ ;; e₃, ?_, by unfold bsCost; omega,
    by grind [bsCost]⟩
  refine ⟨e₃.wb_right, by grind,
    by grind [BsI.r36],
    by grind [BsI.r37],
    by grind [BsI.r39],
    by grind [BsI.r48], ?_,
    by grind, by grind,
    by grind,
    by rw [show d₃.nreg ALLOC = d₂.nreg ALLOC from (by grind)]; have := I.alloc; omega,
    fun a ha => ?_, fun b hb => ?_, fun b hb1 hb2 => ?_, fun r hr hb hra => ?_,
    fun r h1 h2 => ?_, fun r hr hb => ?_, fun a ha => ?_, ?_⟩
  · grind
  · rw [auto hm₂ a (by rw [hA₁]; have := I.alloc; omega), hlow₁ a ha]
  · show (seg d₂.nmem (Rb + bstart bk n b) (bcnt bk n b)).Perm _ ∧ _
    rcases Nat.lt_or_ge b j with hbj | hbj
    · rw [show seg d₂.nmem (Rb + bstart bk n b) (bcnt bk n b) =
          seg d.nmem (Rb + bstart bk n b) (bcnt bk n b) by
          apply seg_congr; intro i hi
          have h1 := bstart_mono (bk := bk) n (show b + 1 ≤ j by omega)
          rw [bstart_succ] at h1
          have h3 := I.alloc
          grind]; exact I.done b hbj
    · have hbj' : b = j := by omega
      subst hbj'
      rw [← hseg₁]; exact ⟨hperm, hsort⟩
  · rw [show seg d₂.nmem (Rb + bstart bk n b) (bcnt bk n b) =
        seg d.nmem (Rb + bstart bk n b) (bcnt bk n b) by
        apply seg_congr; intro i hi
        have h1 := bstart_mono (bk := bk) n (show j + 1 ≤ b by omega)
        have h2 := bstart_le E.bkA (show b + 1 ≤ A + 1 by omega)
        rw [bstart_succ] at h2
        have h3 := I.alloc
        rw [auto hm₂ _ _ (auto Or.inr), hm₁]]; exact auto I.todo b
  · rw [g₃ r fun h => by subst h; simp [Bbl] at hb, g₂ r hr (bcb r hb) hra, g₁ r hb]
    exact auto I.fr r
  · rwd [g₃, v43 r h1 h2, g₁ r (by simp [Bbl]; omega)]; exact I.r43 r h1 h2
  · rw [rr₂ r hr (bcb r hb), hf₁.2.1 r hb]
    exact I.rr r hr hb
  · rw [rm₂ a (by rw [hA₁]; have := I.alloc; omega), hf₁.2.2.1]; exact I.rm a ha
  · rw [o₂, hf₁.2.2.2]; exact I.out

/-- **The bucket loop.** -/
theorem bsLoop_exec
    (I : BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L 0 d)
    (hroom : d.nreg ALLOC + (∑ b ∈ Finset.range (A + 1), bsCost bk n b) + 1 ≤ W) :
    ∃ d' k, Exec P W bsLoop d d' k ∧ BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L (A + 1) d' ∧
      k ≤ (∑ b ∈ Finset.range (A + 1), (bsCost bk n b + 2)) + 2 ∧
      d'.nreg ALLOC ≤ d.nreg ALLOC + ∑ b ∈ Finset.range (A + 1), bsCost bk n b := by
  obtain ⟨d', k, ex, ⟨hI, hA⟩, hk⟩ := forLoopSum
    (fun j e => BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L j e ∧
      e.nreg ALLOC ≤ d.nreg ALLOC + ∑ b ∈ Finset.range j, bsCost bk n b)
    (bsCost bk n) (A + 1)
    (fun j e ⟨h, _⟩ => ⟨h.wb, h.r50, h.r39⟩)
    (fun j e hj ⟨h, hA⟩ => by
      have hsum : ∑ b ∈ Finset.range (j + 1), bsCost bk n b ≤
          ∑ b ∈ Finset.range (A + 1), bsCost bk n b :=
        auto Finset.sum_le_sum_of_subset
      rw [Finset.sum_range_succ] at hsum
      obtain ⟨e', k, ex, h', hk, hA'⟩ := auto bsBody_exec
      exact ⟨e', k, ex, ⟨h', by rw [Finset.sum_range_succ]; omega⟩, hk⟩) ⟨I, by simp⟩ (Nat.zero_le _)
  refine ⟨d', k, ex, hI, by rw [Finset.range_eq_Ico]; omega, hA⟩

/-- **The sorted new codes**: with the buckets ordered by the comparator, the array is a sorted
permutation of the new codes. -/
theorem bs_result
    (I : BsI P W c₀ m₁ bk n A base Cb Sb Rb D T M L (A + 1) d)
    (hmono : ∀ q q', q < n → q' < n → bk q < bk q' →
      M.codeLe P.sheared L (base + q) (base + q')) :
    (seg d.nmem Rb n).Perm ((List.range n).map (base + ·)) ∧
      (seg d.nmem Rb n).Pairwise (M.codeLe P.sheared L) := by
  have hflat := seg_flat bk d.nmem n Rb (A + 1)
  rw [bstart_all E.bkA] at hflat
  rw [hflat]
  constructor
  · -- permutation
    have h1 : ((List.range (A + 1)).flatMap fun b => seg d.nmem (Rb + bstart bk n b) (bcnt bk n b)).Perm
        (bktList bk n A base) :=
      List.Perm.flatMap_left _ fun b hb => (I.done b (List.mem_range.1 hb)).1
    refine h1.trans ?_
    -- `bktList` is a permutation of the codes
    have h2 : (bktList bk n A base).Perm ((List.range n).map (base + ·)) := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
      · unfold bktList
        rw [List.nodup_flatMap]
        refine ⟨fun b _ => ?_, ?_⟩
        · exact ((List.nodup_range).filter _).map fun a b h => by omega
        · refine List.pairwise_lt_range.imp fun {b b'} hbb => ?_
          show List.Disjoint _ _
          rw [List.disjoint_left]
          grind [bfilt]
      · exact (List.nodup_range).map fun a b h => by omega
      · unfold bktList
        simp only [List.mem_flatMap, List.mem_range, List.mem_map, mem_bfilt]
        constructor
        · rintro ⟨b, -, q, ⟨hq, -⟩, rfl⟩; grind
        · rintro ⟨q, hq, rfl⟩
          exact ⟨bk q, by have := E.bkA q hq; omega, q, by omega, rfl⟩
    omega
  · -- sortedness
    rw [List.pairwise_flatMap]
    refine ⟨fun b hb => (I.done b (List.mem_range.1 hb)).2, ?_⟩
    refine List.pairwise_lt_range.imp_of_mem fun {b b'} hb hb' hbb x hx y hy => ?_
    have hx' := (I.done b (List.mem_range.1 hb)).1.mem_iff.1 hx
    have hy' := (I.done b' (List.mem_range.1 hb')).1.mem_iff.1 hy
    grind [bfilt]
