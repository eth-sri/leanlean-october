module

public import Chazelle.Auto
public import Chazelle.Core.ClusterRegsRam

/-!
# WP-I, part 62: the initial state of the split driver

`dinv_init`: after stage D and the stack scan, the memory satisfies the driver invariant `DInv`
with the stack `segL`, the finished blocks `finL`, no separator vertex and `nsp = 0`. The
blocks are the slabs of `k'` levels shifted by `cs`, minus the light levels (the set `Hset`).
-/

namespace Chazelle.Core.Cluster

open Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

variable {pre slot preE upT m : ℕ → ℕ} {g h a k b cs : ℕ}

/-- The preorder numbering is injective. -/
theorem BTree.PreInv.pre_inj {R : BTree} (hR : R.OK)
    (hP : R.PreInv pre slot R.n) (hg : g < R.n) (hh : h < R.n) (he : pre g = pre h) :
    g = h := by
  have s1 := BTree.one_le_card_sub hg
  have s2 := BTree.one_le_card_sub hh
  exact hR.anc_antisymm hh hg (auto (hP.anc_iff hR hg hh).mpr) (auto (hP.anc_iff hR hh hg).mpr)

section
variable (hk : 0 < k)
include hk

theorem div_succ_eq (h : a % k ≠ k - 1) : (a + 1) / k = a / k := by
  apply Nat.succ_div_of_not_dvd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  have := Nat.mod_lt a hk
  rw [auto Nat.one_mod_eq_one.mpr, auto Nat.mod_eq_of_lt]
  omega

/-- Adjacent levels off the boundary levels are in one slab. -/
theorem div_eq_of_adj (h1 : b ≤ a + 1) (h2 : a ≤ b + 1)
    (ha : a % k ≠ k - 1) (hb : b % k ≠ k - 1) : a / k = b / k := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [show b = a + 1 by omega, div_succ_eq hk ha]
  · grind
  · rw [show a = b + 1 by omega, div_succ_eq hk hb]

end

variable {W : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The initial driver invariant.** -/
theorem dinv_init {g : GV} {F : Type} [Fintype F] [DecidableEq F]
    {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M} {a : F → Fin g.N}
    {ha : ∀ f, M.face (a f) = f} {C : CoTree (starTree T a ha)} {R : BTree} {first : Fin g.μ → Fin g.N}
    (hSF : SFacts M T a ha C R first preE slot upT g.k' cs (ssOf g) g.A0 g.U W m)
    (hhead : ∀ d, T.level (M.head d) ≤ T.level (M.vert d) + 1)
    (hk : 0 < g.k') (hcs : cs < g.k')
    (hlv : ∀ l, l < g.μ → LvOK g m cs l)
    (hpos : ∀ v, v < g.μ → m (g.base 44 + v) =
      if blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        (fun l => m (g.base 35 + l)) v < g.μ then
      plPos g.μ (blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        fun l => m (g.base 35 + l)) (fun v => m (g.base 29 + m (g.base 0 + v))) v else g.μ)
    (hact : ∀ v, v < g.μ → blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        (fun l => m (g.base 35 + l)) v < g.μ →
      m (g.base 43 + plPos g.μ (blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        fun l => m (g.base 35 + l)) (fun v => m (g.base 29 + m (g.base 0 + v))) v) = v)
    (hdf : ∀ v, v < g.μ → m (g.base 48 + v) = 0)
    (hstk : segL g.s g.μ (blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        fun l => m (g.base 35 + l)) g.μ = stkList m (g.base 46) (segL g.s g.μ
        (blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        fun l => m (g.base 35 + l)) g.μ).length) :
    DInv M T g.k' cs (ssOf g) m (segL g.s g.μ (blkOf g.μ (fun v => m (g.base 3 + v))
      (fun l => m (g.base 36 + l)) fun l => m (g.base 35 + l)) g.μ)
      (finL g.s g.μ (blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
        fun l => m (g.base 35 + l))) ∅ 0 := by
  set bo := blkOf g.μ (fun v => m (g.base 3 + v)) (fun l => m (g.base 36 + l))
    (fun l => m (g.base 35 + l)) with hbo
  set key : ℕ → ℕ := fun v => m (g.base 29 + m (g.base 0 + v)) with hkey
  have hkeyv : ∀ v : Fin g.μ, key v = preE (first v) := fun v => by
    simp only [hkey]
    rw [show m (g.base 0 + v) = first v from hSF.first v]; exact auto hSF.pre
  have hinj : ∀ v w, v < g.μ → w < g.μ → key v = key w → v = w := fun v w hv hw h => by
    have := BTree.PreInv.pre_inj hSF.R_ok hSF.R_pre (by rw [hSF.R_n]; exact (first ⟨v, hv⟩).2)
      (by rw [hSF.R_n]; exact (first ⟨w, hw⟩).2) ((hkeyv ⟨v, hv⟩).symm.trans (h.trans (hkeyv ⟨w, hw⟩)))
    have := congrArg M.vert (Fin.ext this)
    rw [hSF.vert_first, hSF.vert_first] at this
    grind
  -- the blocks
  have hlev : ∀ v hv, m (g.base 3 + v) = T.level ⟨v, hv⟩ := fun v hv => hSF.lev ⟨v, hv⟩
  have hbo_eq : ∀ v (hv : v < g.μ), bo v = if (T.level ⟨v, hv⟩ + cs) % g.k' < g.k' - 1 then
      (T.level ⟨v, hv⟩ + cs) / g.k' else g.μ := fun v hv => by
    obtain ⟨-, -, h35, h36⟩ := hlv _ (hSF.lev_lt ⟨v, hv⟩)
    simp only [hbo, blkOf]; rw [hlev v hv, h36, h35]
    split_ifs <;> simp_all
  have hdivlt : ∀ l, l < g.μ → (l + cs) / g.k' < g.μ := fun l hl => by
    rw [Nat.div_lt_iff_lt_mul hk]
    obtain ⟨t, ht⟩ : ∃ t, g.μ = t + 1 := ⟨g.μ - 1, by omega⟩
    rw [ht, Nat.succ_mul]
    have : t ≤ t * g.k' := Nat.le_mul_of_pos_right _ hk
    omega
  have hbo_lt : ∀ v hv, bo v < g.μ ↔ (T.level ⟨v, hv⟩ + cs) % g.k' < g.k' - 1 :=
    fun v hv => by
      rw [hbo_eq v hv]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => hdivlt _ (by have := hSF.lev_lt ⟨v, hv⟩; omega)⟩
      omega
  have hH : ∀ v, v < g.μ → (v ∈ Hset T cs g.k' ↔ ¬ bo v < g.μ) := fun v hv => by
    rw [hbo_lt v hv]
    simp only [Hset, Finset.mem_filter, Finset.mem_range]
    have := Nat.mod_lt (T.level ⟨v, hv⟩ + cs) hk
    constructor
    all_goals grind
  have hedge : ∀ x y, AdjN M x y → x ∉ Hset T cs g.k' → y ∉ Hset T cs g.k' →
      x < g.μ ∧ y < g.μ ∧ bo x = bo y := fun x y hxy hx hy => by
    obtain ⟨d, rfl, rfl⟩ := hxy
    have hxμ := (M.vert d).2; have hyμ := (M.head d).2
    refine ⟨hxμ, hyμ, ?_⟩
    have hx' := (hH _ hxμ).not.mp hx; have hy' := (hH _ hyμ).not.mp hy
    simp only [not_not] at hx' hy'
    rw [hbo_lt _ hxμ] at hx'; rw [hbo_lt _ hyμ] at hy'
    rw [hbo_eq _ hxμ, hbo_eq _ hyμ, ite_eq_left hx', ite_eq_left hy']
    have h1 := hhead d
    have h2 := hhead (M.opp d)
    have e2 : M.vert (M.opp d) = M.head d := rfl
    rw [show M.head (M.opp d) = M.vert d by simp [CombMap.head, M.opp_opp], e2] at h2
    simp only [Fin.eta] at hx' hy' ⊢
    exact auto div_eq_of_adj
  refine ⟨SInv.init hinj hact hH (fun v h => by
        grind [Hset]) (show ∀ v w, v < g.μ → w < g.μ → bo v < g.μ → bo v = bo w →
      slabN T cs g.k' v = slabN T cs g.k' w by grind [slabN]) hedge, fun v hv => ?_, by grind, fun p hp i h1 h2 => ?_,
    fun w hw => ?_, fun p hp => ?_, hstk, fun p hp => ?_⟩
  · grind [ssOf]
  · obtain ⟨b, hb, rfl⟩ := lv_iff.mp hp
    obtain ⟨v, hv, hbv, rfl⟩ := auto exists_plPos
    grind [ssOf]
  · show m (g.base 44 + w) = g.μ ∨ _
    by_cases hb : bo w < g.μ
    · right
      have e := hpos w hw; rw [ite_eq_left hb] at e
      rw [show (ssOf g).bPOS = g.base 44 from rfl, show (ssOf g).bACT = g.base 43 from rfl, e]
      exact ⟨seg g.μ bo (bo w), auto lv_iff.mpr, plPos_ge w, plPos_lt hw,
        hact w hw hb⟩
    grind
  · obtain ⟨b, hb, -, rfl⟩ := mem_segL.mp hp
    intro i i' h1 h2 h3
    simp only [seg] at h1 h3
    obtain ⟨v, hv, hbv, rfl⟩ := auto exists_plPos
    obtain ⟨v', hv', hbv', rfl⟩ := auto exists_plPos hinj _ h3
    show m (g.base 29 + m (g.base 0 + m (g.base 43 + plPos g.μ bo key v))) ≤
      m (g.base 29 + m (g.base 0 + m (g.base 43 + plPos g.μ bo key v')))
    rwd [hact, hact]
    exact auto key_le_of_plPos (key := key) hv' _ h2
  · obtain ⟨b, hb, rfl⟩ := lv_iff.mp hp
    exact cntLt_le bo g.μ (b + 1)
