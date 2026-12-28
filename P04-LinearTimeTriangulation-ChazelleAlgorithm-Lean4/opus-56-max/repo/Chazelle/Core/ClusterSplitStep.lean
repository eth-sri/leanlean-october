module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterDriver

/-!
# WP-I, part 36: one split step preserves the driver invariant

* `sel_iff`: the selections of the three class passes on the memory after the marks and the
  copy are the classes of `ClusterCentroid.lean` at the items of the segment;
-/

namespace Chazelle.Core.Cluster

open Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

section step

variable {S : SS} {A0 U lo hi nsp lbot ltop : ℕ} {m : ℕ → ℕ} {rest : List (ℕ × ℕ)}
  {fin : Finset (ℕ × ℕ)} {D : Finset ℕ}

variable {μ N : ℕ} {F : Type} [Fintype F] [DecidableEq F] {M : CombMap (Fin μ) F (Fin N)}
  {T : SpanTree M} {a : F → Fin N} {ha : ∀ g, M.face (a g) = g}
  {C : CoTree (starTree T a ha)} {R : BTree} {first : Fin μ → Fin N} {preE slot : ℕ → ℕ}
  {upT : ℕ → ℕ} {k c : ℕ} {W : ℕ}

/-- The class predicate of the star dart `t` of `f` at the vertex `v`, read from memory. -/
def QC (m : ℕ → ℕ) (S : SS) (T : SpanTree M) (a : F → Fin N) (f : Fin N) (t v : ℕ) : Prop :=
  ¬ markN T a f v ∧ inClass (fun x => m (S.bSO + x)) (fun x => m (S.bSF + x))
    (fun x => m (S.bFPAR + x)) (fun x => m (S.bFPRE + x)) (fun x => m (S.bFSZ + x)) 0
    (enc N (starDarts (M := M) f t)) f (m (S.bFPRE + m (S.bFIRST + v)))

section
variable (hSF : SFacts M T a ha C R first preE slot upT k c S A0 U W m)
include hSF

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The selections of the passes are the classes.** -/
theorem sel_iff
    (hD : DInv M T k c S m ((lo, hi) :: rest) fin D nsp)
    (hwin : ∀ x : Fin μ, (x : ℕ) ∈ items (fun i => m (S.bACT + i)) (lo, hi) →
      lbot ≤ T.level x ∧ T.level x ≤ ltop) (f : Fin N) :
    let m2 := copyF (marksF m S lo hi lbot ltop upT f) S lo hi
    (∀ i, lo ≤ i → i < hi → (SelI m2 S f f i ↔ QC m S T a f 0 (m (S.bACT + i)))) ∧
    (∀ i, lo ≤ i → i < hi → (SelI m2 S (2 * S.N + m2 (S.bFP + f)) f i ↔
      QC m S T a f 1 (m (S.bACT + i)))) ∧
    (∀ i, lo ≤ i → i < hi → (SelI m2 S (S.N + f) f i ↔ QC m S T a f 2 (m (S.bACT + i)))) := by
  intro m2
  have hL := hSF.lay
  have := hL.hFIRST; have := hL.hLEV; have := hL.hFP; have := hL.hATT; have := hL.hSO
  have := hL.hSF; have := hL.hFPAR; have := hL.hFSZ; have := hL.hFPRE; have := hL.hACT
  have := hL.hPOS; have := hL.hTMP; have := hL.hDF; have := hL.hμU; have := hL.hNU
  have hN := hSF.hN; have hμ := hSF.hμ
  have_hlv
  have hhi : hi ≤ μ := hD.rng _ hlv
  have hmk := fun (y : ℕ) hy => auto marksF_df (lo := lo) (hi := hi) T hSF.upT_eq (fun x hx => by rw [hμ] at hx ⊢; exact hSF.upT_lt x hx)
    hμ (fun x hx => hD.pos_iff hlv hx) hwin hSF.lev hSF.vert hSF.opp hSF.att
    _ f ⟨y, hy⟩
  have hmo : ∀ x, ¬ (S.bDF ≤ x ∧ x < S.bDF + S.μ) → marksF m S lo hi lbot ltop upT f x = m x := by
    intro_x_4
    unfold_marksF
  have_hm2
  have htmp : ∀ i, lo ≤ i → i < hi → m2 (S.bTMP + i) = m (S.bACT + i) := by
    intro i h1 h2
    show copyF _ S lo hi _ = _
    unfold copyF
    grind
  have hm2d : ∀ x, ¬ (S.bTMP + lo ≤ x ∧ x < S.bTMP + hi) →
      m2 x = marksF m S lo hi lbot ltop upT f x := by
    grind [copyF]
  clear_value m2
  have hcp := hSF.cpMem
  -- the class reads
  have hcls : ∀ X, X < 3 * N → ∀ κ, (inClass (fun x => m2 (S.bSO + x)) (fun x => m2 (S.bSF + x))
      (fun x => m2 (S.bFPAR + x)) (fun x => m2 (S.bFPRE + x)) (fun x => m2 (S.bFSZ + x)) 0 X f κ ↔
      inClass (fun x => m (S.bSO + x)) (fun x => m (S.bSF + x))
      (fun x => m (S.bFPAR + x)) (fun x => m (S.bFPRE + x)) (fun x => m (S.bFSZ + x)) 0 X f κ) := by
    intro X hX κ
    have h1 := auto hcp.so_lt X
    have h2 := hcp.sf_lt _ h1
    have h6 := auto hcp.fp_lt f
    have hf := f.2
    have hfU : f + 1 ≤ U := by omega
    set y := m (S.bSO + X) with hy
    set z := m (S.bSF + y) with hz
    have e1 : m2 (S.bSO + X) = m (S.bSO + X) := by grind
    have e2 : m2 (S.bSF + y) = m (S.bSF + y) := by grind
    set w := m (S.bFPAR + f) with hw
    generalize hfv : (f : ℕ) = fv at hfU hw
    have e6 : m2 (S.bFPAR + fv) = m (S.bFPAR + fv) := hm2 _ (by omega) (by omega)
    have e7 : m2 (S.bSO + w) = m (S.bSO + w) := hm2 _ (by omega) (by omega)
    have e8 : m2 (S.bFPRE + fv) = m (S.bFPRE + fv) := auto hm2
    have e9 : m2 (S.bFSZ + fv) = m (S.bFSZ + fv) := auto hm2
    subst hfv
    exact auto inClass_congr
  have hsel : ∀ X, X < 3 * N → ∀ i, lo ≤ i → i < hi → (SelI m2 S X f i ↔
      (¬ markN T a f (m (S.bACT + i)) ∧ inClass (fun x => m (S.bSO + x)) (fun x => m (S.bSF + x))
      (fun x => m (S.bFPAR + x)) (fun x => m (S.bFPRE + x)) (fun x => m (S.bFSZ + x)) 0 X f
      (m (S.bFPRE + m (S.bFIRST + m (S.bACT + i)))))) := by
    intro X hX i h1 h2
    have hvi : m (S.bACT + i) ∈ items (fun i => m (S.bACT + i)) (lo, hi) :=
      auto mem_items.mpr
    have hv := auto hD.sinv.lt
    unfold SelI
    rw [htmp i h1 h2, auto hm2d (S.bDF + _), hmk _ hv,
      hm2 (S.bFIRST + _) (by omega) (by omega)]
    have hfi : m (S.bFIRST + m (S.bACT + i)) < N := by
      have := hSF.first ⟨_, hv⟩; grind
    rw [auto hm2 (S.bFPRE + _), hcls X hX]
    constructor
    · grind
    · rintro ⟨hne, hc⟩
      refine ⟨?_, hc⟩
      rw [auto ite_eq_right]
      intro h
      exact ((auto hD.sinv.off).1) ((hD.df _ hv).mp h)
  have hf := f.2
  refine ⟨hsel f (by omega), fun i h1 h2 => ?_,
    fun i h1 h2 => ?_⟩
  · rw [show m2 (S.bFP + f) = M.fperm f by
        rwd [hm2]; exact hSF.fp f, hN]; exact auto hsel _ _ i
  · rw [hN]; exact auto hsel _ _ i

/-- The preorder interval test in memory. -/
theorem SFacts.hint
    (g h : Fin N) :
    C.IsDesc h g ↔ m (S.bFPRE + g) ≤ m (S.bFPRE + h) ∧
      m (S.bFPRE + h) < m (S.bFPRE + g) + m (S.bFSZ + g) := by
  rw [hSF.pre g g.2, hSF.pre h h.2, hSF.sz g g.2]
  exact desc_interval hSF.R_ok hSF.R_n hSF.R_up hSF.R_pre g h

open Classical in
/-- **The classes of the split**, in terms of `QC`: they cover the unmarked items, are unique,
hold at most half of the items each and are not joined by an edge. -/
theorem cls_facts
    (hD : DInv M T k c S m ((lo, hi) :: rest) fin D nsp) {f : Fin N}
    (hgood : Good C (delta first a)
      (liftP (items (fun i => m (S.bACT + i)) (lo, hi))) f)
    (hch : ∀ g, g ≠ C.r0 → C.parent g = f → ¬ Good C (delta first a)
      (liftP (items (fun i => m (S.bACT + i)) (lo, hi))) g) :
    (∀ i, lo ≤ i → i < hi → ¬ markN T a f (m (S.bACT + i)) →
      ∃ t, t < 3 ∧ QC m S T a f t (m (S.bACT + i))) ∧
    (∀ i, lo ≤ i → i < hi → ∀ t t', t < 3 → t' < 3 → QC m S T a f t (m (S.bACT + i)) →
      QC m S T a f t' (m (S.bACT + i)) → t = t') ∧
    (∀ t, t < 3 → 2 * cntS (fun i => QC m S T a f t (m (S.bACT + i))) lo hi ≤ hi - lo) ∧
    (∀ (d : Fin N) t t', t < 3 → t' < 3 →
      ((M.vert d : ℕ) ∈ items (fun i => m (S.bACT + i)) (lo, hi) ∧ QC m S T a f t (M.vert d)) →
      ((M.head d : ℕ) ∈ items (fun i => m (S.bACT + i)) (lo, hi) ∧ QC m S T a f t' (M.head d)) →
      t = t') := by
  have hinj := hD.sinv.inj _ (Or.inl List.mem_cons_self)
  obtain ⟨h1, h2, h3, h4⟩ := split_math hSF.planar hSF.vert_first
    (firstN := fun v => m (S.bFIRST + v)) hSF.first
    (sopp := fun x => m (S.bSO + x)) (sface := fun x => m (S.bSF + x))
    (fparN := fun x => m (S.bFPAR + x)) (pre := fun x => m (S.bFPRE + x))
    (sz := fun x => m (S.bFSZ + x)) hSF.so hSF.sf hSF.r0.symm hSF.fpar hSF.hint
    hinj (hD.sinv.lt _ (Or.inl List.mem_cons_self)) hgood hch
  refine ⟨fun i a b hm => ?_, fun i a b t t' ht ht' q q' => ?_, fun t ht => ?_,
    by grind [QC]⟩
  · obtain ⟨t, ht, hc⟩ := h1 _ ((fun i a b => mem_items.mpr ⟨i, a, b, rfl⟩) i a b) hm
    exact ⟨t, ht, hm, hc⟩
  · exact h2 _ ((fun i a b => mem_items.mpr ⟨i, a, b, rfl⟩) i a b) q.1 t t' ht ht' q.2 q'.2
  · have := h3 t ht
    rw [card_items_filter hinj] at this
    unfold cntS QC
    grind
