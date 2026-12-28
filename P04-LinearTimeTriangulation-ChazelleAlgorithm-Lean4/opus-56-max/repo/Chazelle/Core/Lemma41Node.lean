module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Merge
public import Chazelle.Core.Facts2Chain
public import Chazelle.Core.ShearInv

/-!
# WP-J, part 13: the nodes of the merge tree and the precondition of a merge

* `NodeOK P m A d f C γ`: a node, i.e. the descriptor at `d` (whole host) of a chain `C` of `Q` and
  a `γ`-canonical normal form at `f`, all readable below `A`; `NodeOK.agree` (stable under writes
  at `≥ A`) and `NodeOK.mono`;
* `sharedGeneric_q`: junctions of consecutive chains of `Q` are generic (distinct heights);
* `mergePre_of`: two consecutive nodes, the descriptor of their union, the context and the
  targets give `MergePre`.
-/

namespace Chazelle.Core.L41

open Chazelle Chazelle.Merge

@[expose] public section

variable {m m' : ℕ → ℕ} {hp A d n f γ A' B W d1 f1 d2 f2 TD γ1 γ2 : ℕ} {H H' : Host}
  {Q P : Polygon} {C C1 C2 : Chain}

/-- **A node** of the merge tree. -/
def NodeOK (P : Polygon) (m : ℕ → ℕ) (A hp d f : ℕ) (C : Chain) (γ : ℕ) : Prop :=
  ChainDescAt m d P.sheared (Host.whole P.n) C ∧ C.P = P.sheared ∧ m d = hp ∧ d + 5 ≤ A ∧
    hp + 7 ≤ A ∧ C.s + C.m + 1 ≤ P.n ∧
    ∃ N, NFWithin m f A N ∧ IsCanonicalNF C.model P.sheared N γ 4

theorem hostAt_agree (h : HostAt m hp H) (hl : H.length = 1)
    (hA : hp + 4 ≤ A) (he : sameBelow A m' m) : HostAt m' hp H := by
  grind [HostAt]

theorem chainDescAt_agree
    (h : ChainDescAt m d Q (Host.whole n) C) (hd : d + 5 ≤ A) (hh : m d = hp) (hA : hp + 7 ≤ A)
    (he : sameBelow A m' m) : ChainDescAt m' d Q (Host.whole n) C := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, h1, by grind⟩
  rwd [he]
  exact auto hostAt_agree h0 rfl _ he

section
variable (h : NodeOK P m A hp d f C γ)
include h

/-- Nodes survive writes at or above `A`. -/
theorem NodeOK.agree
    (he : sameBelow A m' m) : NodeOK P m' A hp d f C γ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, N, hN, hc⟩ := h
  refine ⟨auto chainDescAt_agree, h2, by grind, h4, h5, h6,
    N, ?_, hc⟩
  intro m'' hm''
  exact auto hN m''

/-- Nodes stay nodes for a larger bound. -/
theorem NodeOK.mono
    (hA : A ≤ A') : NodeOK P m A' hp d f C γ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, N, hN, hc⟩ := h
  exact ⟨h1, h2, h3, by omega, by omega, h6, N, fun m' hm' => auto hN m',
    hc⟩

end

/-- **Junctions of consecutive chains of `Q` are generic.** -/
theorem sharedGeneric_q (hG : P.GoodEnv) {J : Junction} (hJ : J.P = P.sheared)
    (hn : J.s + J.m₁ + J.m₂ + 1 ≤ P.n) : SharedGeneric J := by
  have hDH : P.sheared.DistinctHeights := (goodShear_epsOf hG.2).2.1
  have_hQn
  have h1 := J.one_le_m₁; have h2 := J.one_le_m₂
  have ev : ∀ k, J.s + k < P.n → J.whole.vertex k = P.sheared.vtx (J.s + k) := fun k hk => by
    show J.P.vtx ((J.s + k) % J.P.n) = _
    rw [hJ, hQn, Nat.mod_eq_of_lt hk]
  unfold SharedGeneric Merge.Junction.sharedU Merge.Junction.sharedV Merge.Junction.sharedW
  rwd [ev, ev, ev]
  refine ⟨hDH _ _ (by omega) (by omega) (by omega), hDH _ _ (by omega) (by omega) (by omega),
    hDH _ _ (by omega) (by omega) (by omega)⟩

/-- A host description in memory is determined by the memory. -/
theorem hostAt_unique (h : HostAt m B H) (h' : HostAt m B H') :
    H = H' := by
  obtain ⟨l⟩ := h
  obtain ⟨l'⟩ := h'
  apply List.ext_getElem (by omega)
  grind

/-- **The precondition of a merge** from two consecutive nodes and the union's descriptor. -/
theorem mergePre_of {c : Config} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hX : X.holds P c.nmem (rd c bMerge 9) (c.nreg ALLOC))
    (hcap : rd c bMerge 5 + fuseLoss ≤ X.cap P c.nmem (rd c bMerge 9))
    (h7 : rd c bMerge 7 = 4) (h56 : rd c bMerge 5 + fuseLoss ≤ rd c bMerge 6)
    (hn1 : NodeOK P c.nmem (c.nreg ALLOC) hp d1 f1 C1 γ1)
    (hn2 : NodeOK P c.nmem (c.nreg ALLOC) hp d2 f2 C2 γ2)
    (hγ1 : γ1 ≤ rd c bMerge 5) (hγ2 : γ2 ≤ rd c bMerge 5)
    (hcons : C2.s = C1.s + C1.m) (hlen : C1.m + C2.m + 1 ≤ C1.P.n)
    (r0 : rd c bMerge 0 = d1) (r1 : rd c bMerge 1 = d2) (r2 : rd c bMerge 2 = TD)
    (r3 : rd c bMerge 3 = f1) (r4 : rd c bMerge 4 = f2)
    (hTD : ChainDescAt c.nmem TD P.sheared (Host.whole P.n) (jOf C1 C2 hlen).whole)
    (hTDm : c.nmem TD = hp) (hTDA : TD + 5 ≤ c.nreg ALLOC)
    (hOk : ∀ C : Chain, C.P = P.sheared → Ok P C.model) : MergePre X Ok P W c := by
  obtain ⟨d1a, d1P, d1h, d1A, hpA, d1n, N1, hN1⟩ := hn1
  obtain ⟨d2a, d2P, d2h, d2A, -, d2n, N2, hN2⟩ := hn2
  have_hQn
  have_hQ
  set J := jOf C1 C2 hlen with hJ
  have hl : J.left = C1 := jOf_left C1 C2 hlen
  have hr : J.right = C2 := auto jOf_right
  have hwP : J.whole.P = P.sheared := by rw [jOf_whole_P]; omega
  have hHA : HostAt c.nmem hp (Host.whole P.n) := by have := d1a.1; grind
  -- well-formed descriptors
  have wf : ∀ d, d + 5 ≤ c.nreg ALLOC → c.nmem d = hp → c.nmem (d + 1) < P.n →
      ChainWF P (c.nreg ALLOC) c.nmem d := by
    intro d hd hdh hds
    refine ⟨hd, fun H C hC => ?_⟩
    have hH : H = Host.whole P.n := auto hostAt_unique hC.1
    subst hH
    refine ⟨by simp [Host.whole], hostWF_whole (by omega), ?_, ?_⟩
    · grind [Host.whole]
    · rw [hC.2.1, show (Host.whole P.n).poly P.sheared = P.sheared by
          have := auto poly_whole P.sheared; grind, hQn, ← hC.2.2.1]; omega
  have s1 : c.nmem (d1 + 1) < P.n := by rw [d1a.2.2.1]; omega
  have s2 : c.nmem (d2 + 1) < P.n := by rw [d2a.2.2.1]; omega
  have sT : c.nmem (TD + 1) < P.n := by rw [hTD.2.2.1, jOf_whole_s]; omega
  refine ⟨hG, hWh, hX, hcap, by omega, h56, ⟨?_, ?_, ?_, fun H hH => ?_⟩,
    Host.whole P.n, J, N1, N2, ⟨?_, ?_, ?_⟩, by rw [show J.P = P.sheared from hwP]; omega,
    sharedGeneric_q hG hwP (by show C1.s + C1.m + C2.m + 1 ≤ P.n; omega),
    by grind, by grind, hOk _ hwP,
    by rw [h7]; exact (fullDegSpec P hG.1 hG.2).1 _ hwP, by grind⟩
  · grind
  · grind
  · grind
  · rw [r2, hTDm] at hH
    rw [hostAt_unique hH hHA]; exact hostRegular_whole (by omega)
  · rwa [r0, hl]
  · rwa [r1, hr]
  · rwa [r2]
