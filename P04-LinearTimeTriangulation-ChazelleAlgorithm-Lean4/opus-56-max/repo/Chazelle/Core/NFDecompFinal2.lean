module

public import Chazelle.Auto
public import Chazelle.Core.NFDecompFinal

/-!
# Tree decomposition (WP-C), part 9: the decomposition is valid

`isDecomp_final`: when the rounds stop (no active component), the arrays of the state, attached
to the normal form (`withDec`), form a valid tree decomposition of depth `decDepth D K`.
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Finset

section final2

variable {s e v k r x : ℕ}

variable {R K D : ℕ} {ord pos prg pch isdn chOf : ℕ → ℕ}
variable {N : NF} (hK : N.nChords = K) (hRR : N.nRegions = R)
variable (h : Rooted R K (fun i => (N.chord i).up) (fun i => (N.chord i).dn) ord pos prg pch)
variable (hch : ∀ e, e < K → chOf e < R ∧ chOf e ≠ 0 ∧ pch (chOf e) = e)
variable (hisdn : ∀ s, s < R → s ≠ 0 → (isdn s = 1 ↔ (N.chord (pch s)).dn = s))
variable {j : ℕ} {σ : RS} {gc : ℕ → Finset ℕ} {cr : ℕ → ℕ}
variable (hI : RInv R K D prg pch isdn chOf j σ gc cr)
variable (hna : ∀ t, t < R → IsTop pch σ.rem t → σ.act t ≠ 1)
include hK hRR h hch hisdn hI hna

local notation "N'" => withDec N K R σ

theorem mem_sideSet' :
    v ∈ sideSet R prg pch isdn chOf s e ↔ v < R ∧ OnSide R prg pch isdn chOf s e v := by
  classical
  simp [sideSet]

/-- The two endpoints of a cut chord are on different sides. -/
theorem other_side (hk : k < K) :
    ∃ w, w ∈ gc k ∧ w ∉ sideSet R prg pch isdn chOf s k := by
  obtain ⟨hr, -⟩ := auto final_cut
  obtain ⟨-, hcm, hpm, -⟩ := hI.i1 k hk hr
  obtain ⟨c1, c2, -⟩ := hch k hk
  have hnp : ¬ AncX R prg pch rem0 (chOf k) (prg (chOf k)) := fun hh => by
    have := (AncX.pos_le h hh (auto h.prg_lt)).2.1
    have := auto h.pos_prg
    omega
  by_cases hcond : (isdn (chOf k) = 1 ↔ s = 0)
  · grind [OnSide, sideSet]
  · refine ⟨chOf k, hcm, fun hh => ?_⟩
    rw [auto mem_sideSet'] at hh
    exact hcond (hh.2.1 ReflTransGen.refl)

/-- **Below a placed code** are exactly the regions of its component. -/
theorem below_iff (hr : r < R) (hx : ValidC R K pch σ x) :
    (∃ i, (N').parentCode^[i] (2 * r + 1) = x) ↔ r ∈ compOf gc x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (chain_mem hK hRR h hch hisdn hI hna hr i).2
  · intro hrx
    have key : ∀ n, ∀ x, (compOf gc x).card ≤ n → ValidC R K pch σ x → r ∈ compOf gc x →
        ∃ i, (N').parentCode^[i] (2 * r + 1) = x := by
      intro n
      induction n with
      | zero =>
        grind
      | succ n ih =>
        intro x hc hv hm
        rcases auto valid_range with ⟨a, b⟩ | ⟨a, b⟩
        · -- a chord node: descend to the child on the side of `r`
          set k := x / 2 with hkdef
          obtain ⟨s, hs, hrs⟩ : ∃ s, s ≤ 1 ∧ r ∈ sideSet R prg pch isdn chOf s k := by
            by_cases hc0 : OnSide R prg pch isdn chOf 0 k r
            · exact ⟨0, by norm_num, auto (mem_sideSet' hK hRR h hch hisdn hI hna).2⟩
            · refine ⟨1, le_rfl, (mem_sideSet' hK hRR h hch hisdn hI hna).2 ⟨hr, ?_⟩⟩
              grind [OnSide]
          obtain ⟨v1, v2, v3⟩ := auto slot_facts
          obtain ⟨w, hw1, hw2⟩ := other_side hK hRR h hch hisdn hI hna b
          have hlt : (compOf gc (if s = 0 then σ.dlo k else σ.dhi k)).card < (compOf gc x).card := by
            rw [v2]
            rw [show compOf gc x = gc k by grind [compOf]]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e => ?_⟩
            exact hw2 (Finset.mem_inter.1 (by rwa [e])).2
          obtain ⟨i, hi⟩ := auto ih _ _ v1 (by grind [compOf])
          refine ⟨i + 1, ?_⟩
          rw [Function.iterate_succ_apply', hi, auto parentCode_eq, v3, show x = 2 * k by omega]
        · have hmx : r = x / 2 := by grind [compOf]
          exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
    exact key _ _ le_rfl hx hrx

/-- Out of range leaves go straight to the root. -/
theorem chain_out (hr : R ≤ r) (i : ℕ) (hi : 1 ≤ i) :
    (N').parentCode^[i] (2 * r + 1) = σ.root := by
  obtain ⟨o1, -, o3⟩ := hI.i8 (auto final_j)
  have hroot : (N').parentCode σ.root = σ.root := by
    rw [auto parentCode_eq, o3]
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp only [Function.iterate_zero, id]
      grind [NF.parentCode, withDec]
    grind

/-- The regions of the low (high) side of a chord in the normal form. -/
theorem side_iff (hk : k < K) (s : ℕ) (_hs : s ≤ 1) :
    ReflTransGen ((N').AdjAvoid k) (if s = 0 then ((N').chord k).dn else ((N').chord k).up) r ↔
      r ∈ sideSet R prg pch isdn chOf s k := by
  obtain ⟨c1, c2, c3⟩ := hch k hk
  have hadj : (N').AdjAvoid k = AdjAv K (fun i => (N.chord i).up) (fun i => (N.chord i).dn) k := by
    funext a b
    simp only [NF.AdjAvoid, AdjAv, withDec, NF.nChords, NF.chord] at hK ⊢
    grind
  have hchord : (N').chord k = N.chord k := rfl
  rw [hadj, hchord, mem_sideSet' hK hRR h hch hisdn hI hna]
  have hends := h.ends _ c1 c2
  rw [c3] at hends
  have hdn := hisdn _ c1 c2
  rw [c3] at hdn
  have hpR := h.prg_lt _ c1 c2
  have hnp : ¬ AncX R prg pch rem0 (chOf k) (prg (chOf k)) := fun hh => by
    have := (AncX.pos_le h hh hpR).2.1
    have := h.pos_prg _ c1 c2
    omega
  have hpc : prg (chOf k) ≠ chOf k := fun e => hnp (by rw [e]; exact ReflTransGen.refl)
  rw [auto rtg_adjAv_iff]
  unfold OnSide
  apply and_congr_right
  intro _
  apply iff_congr Iff.rfl
  -- the starting endpoint is in the subtree iff it is the child endpoint
  rcases hends with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have hd := hdn.2 a2
    by_cases hs0 : s = 0
    · rw [ite_eq_left hs0, a2]
      exact ⟨by omega, fun _ => ReflTransGen.refl⟩
    grind
  · have hd : isdn (chOf k) ≠ 1 := by omega
    by_cases hs0 : s = 0
    · grind
    · rw [ite_eq_right hs0, a1]
      exact ⟨by omega, fun _ => ReflTransGen.refl⟩

/-- The chain from a removed chord reaches the root in `cr e` steps. -/
theorem chord_reach (he : e < K) :
    (N').parentCode^[cr e] (2 * e) = σ.root := by
  induction hn : cr e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    obtain ⟨hr, -⟩ := auto final_cut
    obtain ⟨-, -, -, -, -, h6⟩ := hI.i1 e he hr
    rcases h6 with ⟨-, a2, a3, -⟩ | ⟨p, hp, -, a1, a2, -⟩
    · rw [← hn, a2, a3]; rfl
    · rw [← hn, ← a2, Function.iterate_succ_apply, parentCode_eq hK hRR h hch hisdn hI hna (auto Or.inl)]
      grind [pcode]

/-- **The final decomposition is valid**, of depth `decDepth D K`. -/
theorem isDecomp_final (hD : K = 0 ∨ 1 ≤ D) : IsDecomp (N') (decDepth D K) := by
  obtain ⟨o1, o2⟩ := hI.i8 (auto final_j)
  have hnc : (N').nChords = K := by grind [NF.nChords, withDec]
  have hnr : (N').nRegions = R := by grind [NF.nRegions, withDec]
  have hrounds : rounds D K ≤ D * Nat.clog 2 (K + 1) := by
    rcases hD with h0 | h1
    · rw [h0, rounds_zero]; omega
    · exact rounds_le h1 K
  -- the children of a chord node
  have hlohi : ∀ k, k < K → (N').dnode k = ⟨σ.dpar k, σ.dlo k, σ.dhi k⟩ :=
    fun k hk => auto withDec_dnode
  -- `Below` for a placed code other than the root
  have hbelow : ∀ x r, ValidC R K pch σ x → x ≠ σ.root →
      ((N').Below x r ↔ r < R ∧ r ∈ compOf gc x) := by
    intro x r hx hxr
    unfold NF.Below
    by_cases hr : r < R
    · rw [auto below_iff]; grind
    · rw [not_lt] at hr
      refine ⟨fun ⟨i, hi⟩ => ?_, by omega⟩
      exfalso
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simp only [Function.iterate_zero, id] at hi
        rcases auto valid_range with ⟨a, _⟩ | ⟨_, b⟩
        all_goals omega
      grind [chain_out]
  -- the slots of a chord are not the root
  have hsne : ∀ k, k < K → ∀ s, s ≤ 1 → (if s = 0 then σ.dlo k else σ.dhi k) ≠ σ.root := by
    intro k hk s hs e
    obtain ⟨-, v2, -⟩ := auto slot_facts
    obtain ⟨w⟩ := other_side hK hRR h hch hisdn hI hna (s := s) hk
    obtain ⟨hr, -⟩ := auto final_cut
    obtain ⟨g1, -⟩ := hI.i1 k hk hr
    grind
  -- the slots of a chord
  have hslot : ∀ k, k < K → ∀ s, s ≤ 1 → ∀ r,
      (N').Below (2 * k) r → ((N').Below (if s = 0 then σ.dlo k else σ.dhi k) r ↔
        ReflTransGen ((N').AdjAvoid k) (if s = 0 then ((N').chord k).dn else ((N').chord k).up) r) := by
    intro k hk s hs r hkr
    obtain ⟨v1, v2, v3⟩ := auto slot_facts
    rw [hbelow _ r v1 (hsne k hk s hs), v2, side_iff hK hRR h hch hisdn hI hna hk s hs]
    by_cases hr : r < R
    · have hmk : r ∈ gc k := by
        simpa [compOf, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega] using ((below_iff hK hRR h hch hisdn hI hna hr (auto valid_of_range)).1 hkr)
      grind
    grind [sideSet]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind [withDec]
  · grind [withDec]
  · intro k hk
    rw [hnc] at hk
    rw [hlohi k hk]
    obtain ⟨v1, -, v3⟩ := auto slot_facts hK hRR h hch hisdn hI hna hk (s := 0)
    obtain ⟨w1, -, w3⟩ := auto slot_facts hK hRR h hch hisdn hI hna hk (s := 1)
    simp only [ite_true, one_ne_zero, ite_false] at v1 v3 w1 w3
    exact ⟨by rw [auto parentCode_eq, v3],
      by rw [auto parentCode_eq, w3]⟩
  · intro k hk r hkr
    rw [hnc] at hk
    rw [hlohi k hk]
    exact auto hslot k hk 0 _ r
  · intro k hk r hkr
    rw [hnc] at hk
    rw [hlohi k hk]
    exact hslot k hk 1 le_rfl r hkr
  · grind [NF.Below, withDec, below_iff]
  · intro x hx
    rw [hnc] at hx
    show ∃ i, i ≤ decDepth D K ∧ (N').parentCode^[i] x = σ.root
    unfold decDepth
    rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hmK := auto hx
      rw [show x / 2 = m by omega] at hmK
      obtain ⟨hr, -⟩ := auto final_cut
      obtain ⟨-, -, -, -, h5, -⟩ := hI.i1 m hmK hr
      refine ⟨cr m, by omega, ?_⟩
      grind [chord_reach]
    · by_cases hmR : m < R
      · have hv : ValidC R K pch σ x :=
          auto valid_of_range
        have htop : IsTop pch σ.rem m := by
          rcases hv with ⟨a, -⟩ | ⟨-, -, c, -⟩
          · omega
          · rwa [show x / 2 = m by omega] at c
        obtain ⟨-, l2⟩ := hI.i5 m hmR htop (hna m hmR htop)
        rcases l2 with ⟨a1, a2, -⟩ | ⟨p, hp, hrp, a1, a2, -⟩
        · exact ⟨0, by omega, by rw [hm, a2]; rfl⟩
        · refine ⟨cr p + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply, auto parentCode_eq]
          have : pcode σ x = 2 * p := by
            unfold pcode; rwd [ite_eq_right, show x / 2 = m by omega, a1]
          grind [chord_reach]
      · refine ⟨1, by omega, ?_⟩
        grind [chain_out]
  · -- only its own region is below a leaf
    intro r r' hr hr' hb
    rw [hnr] at hr hr'
    have hv : ValidC R K pch σ (2 * r + 1) :=
      auto valid_of_range
    grind [compOf]
  · -- the children of a chord node are valid codes other than the root
    intro k hk x hx
    rw [hnc] at hk
    rw [hnc, hnr]
    rw [hlohi k hk] at hx
    have key : ∀ s, s ≤ 1 → x = (if s = 0 then σ.dlo k else σ.dhi k) →
        x ≠ σ.root ∧ ((x % 2 = 0 ∧ x / 2 < K) ∨ (x % 2 = 1 ∧ x / 2 < R)) := by
      intro s hs e
      obtain ⟨v1, -⟩ := auto slot_facts
      rw [e]
      exact ⟨by grind, auto valid_range⟩
    rcases hx with e | e
    · exact auto key 0
    · exact auto key 1
  · -- the root is a valid code
    rw [hnc, hnr]
    exact auto valid_range
