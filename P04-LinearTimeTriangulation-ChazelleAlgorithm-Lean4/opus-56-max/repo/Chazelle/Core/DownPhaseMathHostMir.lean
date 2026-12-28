module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMathWalkAll

/-!
# Down phase, math (H-R1): host keys of a mirrored region

For the mirror image `Q.mir` of `Q` (`Mir.modelMir_interior`, shift `c = n - 1`, `n` the length of
the interior walk), the host keys of the mirrored region `mir '' R` of `mirF S` are the reflected
keys `rk n c x` of the host keys `x` of `R` (`hostKeys_mir`), their walk points are the mirrored
walk points (`hostPt_mir`), the sorted lists are reversed up to rotation (`hk_mir`), and chord gaps
correspond (`chordGap_mir`).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost Mir

variable {x' : ℝ} {g j : ℕ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- The walk points of a mirrored walk. -/
theorem hostPt_mir (hQ : Q.Simple) (hx0 : 0 ≤ x') (hxn : x' < Q.interiorModel.W.n) :
    hostPt Q.mir.interiorModel.W x' =
      mir (hostPt Q.interiorModel.W (rk Q.interiorModel.W.n (Q.n - 1) x')) := by
  have h := modelMir_interior hQ
  set p := ⌊x'⌋₊ with hp
  set t := x' - ⌊x'⌋₊ with ht
  have ht0 : 0 ≤ t := by linarith [Nat.floor_le hx0]
  have ht1 : t < 1 := by linarith [Nat.lt_floor_add_one x']
  have hpn : p < Q.interiorModel.W.n := by
    have : (p : ℝ) < Q.interiorModel.W.n := by grind
    exact_mod_cast this
  obtain ⟨b1, b2, b3⟩ := posMir_bounds (c := Q.n - 1) (p' := p) h.walk.n_pos ht0 ht1
  rw [show hostPt Q.mir.interiorModel.W x' = Q.mir.interiorModel.W.sidePt p t by
      grind [hostPt], h.walk.sidePt_mir hpn t, show x' = p + t by grind, ← auto posMir_key h.walk.c_lt, auto hostPt_eq]

section

variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

omit hQ hFam hne hR in
/-- **Host keys of the mirrored region are the reflected host keys.** -/
theorem hostKeys_mir (hQ : Q.Simple) (_hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
    (_hR : R ∈ Q.interiorModel.regions S) (hx0 : 0 ≤ x')
    (hxn : x' < Q.interiorModel.W.n) :
    x' ∈ hostKeys Q.mir.interiorModel (mirF S) (mir '' R) ↔
      rk Q.interiorModel.W.n (Q.n - 1) x' ∈ hostKeys Q.interiorModel S R := by
  have h := modelMir_interior hQ
  have hc := h.walk.c_lt
  have hrk := auto rk_bounds
  have hT : ∀ c : Set Point, TouchesIn Q.mir.interiorModel.D (mir '' c) (mir '' R) ↔
      TouchesIn Q.interiorModel.D c R := by
    intro c; rw [h.D]; exact touchesIn_mir
  have hnat : ∀ k : ℕ, k < Q.interiorModel.W.n →
      ∃ k' : ℕ, k' < Q.interiorModel.W.n ∧ rk Q.interiorModel.W.n (Q.n - 1) k = k' := by
    intro k hk
    exact ⟨_, Nat.mod_lt _ h.walk.n_pos, rk_nat hc hk⟩
  constructor
  · rintro (⟨c', hc', ht', p', t', hA', rfl⟩ | ⟨k, hk, rfl, a', b', harc', hin'⟩)
    · -- an exit key
      left
      have hA'' : Q.mir.interiorModel.W.SideAttach (mir '' (mir '' c')) p' t' := by
        rwa [image_mir_image_mir]
      rw [h.walk.sideAttach_mir (h.n_eq ▸ hA'.1) hA'.2.1 hA'.2.2.1] at hA''
      refine ⟨mir '' c', mem_mirF.1 hc', ?_, _, _, hA'', ?_⟩
      · grind [mir, TouchesIn]
      · rw [posMir_key hc (h.n_eq ▸ hA'.1) hA'.2.1 hA'.2.2.1]
    · -- a vertex key
      right
      have hk' := h.n_eq ▸ hk
      have ha0 := harc'.1
      have han := harc'.2.1
      have hb0 := harc'.2.2.1
      have hbn := harc'.2.2.2.1
      rw [h.n_eq] at han hbn
      rw [auto h.isArc hne R] at harc'
      obtain ⟨k', hk'n, hkk⟩ := hnat k hk'
      refine ⟨k', hk'n, hkk, _, _, harc', ?_⟩
      rw [← hkk]
      exact (auto sideInArc_rk hc ha0 han hb0 hbn (Nat.cast_nonneg k)).1 hin'
  · rintro (⟨c, hc', ht, p, t, hA, hx⟩ | ⟨k, hk, hkx, a, b, harc, hin⟩)
    · -- an exit key
      left
      have hA'' : Q.interiorModel.W.SideAttach (mir '' (mir '' c)) p t := by
        rwa [image_mir_image_mir]
      rw [h.walk.symm.sideAttach_mir (h.n_eq.symm ▸ hA.1) hA.2.1 hA.2.2.1] at hA''
      refine ⟨mir '' c, image_mem_mirF.2 hc', by grind, _, _, hA'', ?_⟩
      rw [posMir_key h.walk.symm.c_lt (h.n_eq.symm ▸ hA.1) hA.2.1 hA.2.2.1, h.n_eq, ← hx, auto rk_rk]
    · -- a vertex key
      right
      obtain ⟨k', hk'n, hkk⟩ := hnat k hk
      obtain ⟨ra0, ran⟩ := rk_bounds hc harc.1 harc.2.1
      obtain ⟨rb0, rbn⟩ := rk_bounds hc harc.2.2.1 harc.2.2.2.1
      refine ⟨k', h.n_eq ▸ hk'n, by grind [rk], rk Q.interiorModel.W.n (Q.n - 1) b,
        rk Q.interiorModel.W.n (Q.n - 1) a, ?_, ?_⟩
      · rw [auto h.isArc hne R, rk_rk hc harc.2.2.1 harc.2.2.2.1, rk_rk hc harc.1 harc.2.1]
        omega
      · rw [← hkk]
        exact (auto sideInArc_rk hc harc.1 harc.2.1 harc.2.2.1 harc.2.2.2.1 (Nat.cast_nonneg k)).1 hin

/-- **The sorted host keys of the mirrored region**: the reflected host keys of `R` in reversed
order, rotated (`a` the number of host keys `≤ c`). -/
theorem hk_mir : ∃ a, nk Q.mir.interiorModel (mirF S) (mir '' R) = nk Q.interiorModel S R ∧
    a ≤ nk Q.interiorModel S R ∧
    ∀ j, j < nk Q.interiorModel S R →
      hk Q.mir.interiorModel (mirF S) (mir '' R) j =
        rk Q.interiorModel.W.n (Q.n - 1) (hk Q.interiorModel S R
          ((a + nk Q.interiorModel S R - 1 - j) % nk Q.interiorModel S R)) := by
  classical
  set I := Q.interiorModel with hI
  set I' := Q.mir.interiorModel with hI'
  set K := nk I S R with hK
  set n := I.W.n with hn
  set c := Q.n - 1 with hcdef
  have h := modelMir_interior hQ
  have hc : c < n := h.walk.c_lt
  have_hM_4
  have_hF
  have h3 : 3 ≤ K := auto three_le_nk
  have hb : ∀ i, i < K → 0 ≤ hk I S R i ∧ hk I S R i < n := fun i hi =>
    hostKeys_bounds (auto hk_mem)
  -- the number of host keys `≤ c`
  have hex : ∃ i, K ≤ i ∨ c < hk I S R i := ⟨K, Or.inl le_rfl⟩
  set a := Nat.find hex with ha
  have haK : a ≤ K := Nat.find_min' hex (Or.inl le_rfl)
  have hlow : ∀ i, i < a → hk I S R i ≤ c := by
    intro i hi
    have := Nat.find_min hex hi
    grind
  have hhigh : ∀ i, a ≤ i → i < K → c < hk I S R i := by
    intro i hai hi
    rcases Nat.find_spec hex with h1 | h1
    · omega
    · rcases hai.lt_or_eq with h2 | h2
      · exact lt_trans h1 (auto hk_strictMono)
      grind
  -- the index map
  set σ : ℕ → ℕ := fun j => (a + K - 1 - j) % K with hσ
  have hσlo : ∀ j, j < a → σ j = a - 1 - j := by
    intro j hj
    simp only [hσ]
    rwd [show a + K - 1 - j = (a - 1 - j) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]
  have hσhi : ∀ j, a ≤ j → j < K → σ j = a + K - 1 - j := by
    intro j hj hjK
    simp only [hσ]
    rwd [Nat.mod_eq_of_lt]
  have hσlt : ∀ j, j < K → σ j < K := fun j _ => auto Nat.mod_lt
  have hrklo : ∀ i, i < a → rk n c (hk I S R i) = c - hk I S R i := by
    grind [rk]
  have hrkhi : ∀ i, a ≤ i → i < K → rk n c (hk I S R i) = c - hk I S R i + n := by
    grind [rk]
  set L' := (List.range K).map fun j => rk n c (hk I S R (σ j)) with hL'
  have hL'len : L'.length = K := by grind
  have hL'get : ∀ j, j < K → L'.getD j 0 = rk n c (hk I S R (σ j)) := by
    intro j hj
    grind
  -- strictly increasing
  have hfin' : (hostKeys I' (mirF S) (mir '' R)).Finite := by
    have hFam' := (h.chordFamily Q S).2 hFam
    exact hostKeys_finite (walkAx_interiorModel (mir_simple Q hQ)) hFam'.2.1 hFam'.1
  have hsortL' : L'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro j j' hj hj' hjj
    have := (show ∀ j j', j < j' → j' < K → L'.getD j 0 < L'.getD j' 0 by
        intro j j' hjj hj'
        rwd [hL'get, hL'get j' hj']
        by_cases h1 : j' < a
        · rwd [hσlo, hσlo j' h1, hrklo, hrklo]
          have := auto hk_strictMono (U := R) hM hF hfin (show a - 1 - j' < a - 1 - j by omega)
          linarith
        · by_cases h2 : j < a
          · rwd [hσlo j h2, hσhi, hrklo,
              hrkhi]
            grind
          · rwd [hσhi, hσhi, hrkhi,
              hrkhi]
            have := auto hk_strictMono (U := R) hM hF hfin (show a + K - 1 - j' < a + K - 1 - j by omega)
            linarith) j j' hjj (by omega)
    rwa [auto List.getD_eq_getElem, auto List.getD_eq_getElem] at this
  have heq : hostKeyList I' (mirF S) (mir '' R) = L' := by
    rw [hostKeyList_eq hfin']
    apply List.Perm.eq_of_pairwise (by grind)
      (Finset.pairwise_sort _ _) (hsortL'.imp le_of_lt)
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hsortL'.nodup]
    intro x
    rw [Finset.mem_sort, Set.Finite.mem_toFinset, show ∀ x, x ∈ L' ↔ x ∈ hostKeys I' (mirF S) (mir '' R) by
        intro x
        constructor
        · intro hx
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_range] at hj
          have hb' := hb _ (hσlt j hj)
          obtain ⟨r0, rn⟩ := rk_bounds hc hb'.1 hb'.2
          rw [auto hostKeys_mir, rk_rk hc hb'.1 hb'.2]
          exact hk_mem hM hF hfin (hσlt j hj)
        · intro hx
          have hxb := hostKeys_bounds hx
          rw [h.n_eq] at hxb
          have := (hostKeys_mir hQ hFam hne hR hxb.1 hxb.2).1 hx
          obtain ⟨i, hi, hie⟩ := auto exists_hk
          refine List.mem_map.2 ⟨σ i, by grind, ?_⟩
          rw [(show ∀ i, i < K → σ (σ i) = i by
              intro i hi
              by_cases hia : i < a
              · rw [hσlo i hia, auto hσlo]; omega
              · rw [auto hσhi i, auto hσhi]; omega) i hi, hie, rk_rk hc hxb.1 hxb.2]]
  refine ⟨a, ?_, haK, fun j hj => ?_⟩
  all_goals grind [hk, nk]

omit hFam hne hR in
/-- **Chord gaps correspond**: the gap of the mirrored region between the reflected keys of
`hk (g + 1)` and `hk g` is a chord gap. -/
theorem chordGap_mir (hC : ChordGap Q.interiorModel S R g)
    (h1 : hk Q.mir.interiorModel (mirF S) (mir '' R) j =
      rk Q.interiorModel.W.n (Q.n - 1) (hk Q.interiorModel S R ((g + 1) % nk Q.interiorModel S R)))
    (h2 : hk Q.mir.interiorModel (mirF S) (mir '' R)
        ((j + 1) % nk Q.mir.interiorModel (mirF S) (mir '' R)) =
      rk Q.interiorModel.W.n (Q.n - 1) (hk Q.interiorModel S R g)) :
    ChordGap Q.mir.interiorModel (mirF S) (mir '' R) j := by
  have h := modelMir_interior hQ
  obtain ⟨c0, hc0, p, p', t, t', hA, hA', e1⟩ := hC
  -- the mirrored attachment of a position
  have hmir : ∀ q s, Q.interiorModel.W.SideAttach c0 q s →
      Q.mir.interiorModel.W.SideAttach (mir '' c0) (posMir Q.interiorModel.W.n (Q.n - 1) q s).1
        (posMir Q.interiorModel.W.n (Q.n - 1) q s).2 ∧
      ((posMir Q.interiorModel.W.n (Q.n - 1) q s).1) +
        (posMir Q.interiorModel.W.n (Q.n - 1) q s).2 = rk Q.interiorModel.W.n (Q.n - 1) (q + s) ∧
      Q.mir.interiorModel.W.sidePt (posMir Q.interiorModel.W.n (Q.n - 1) q s).1
        (posMir Q.interiorModel.W.n (Q.n - 1) q s).2 = mir (Q.interiorModel.W.sidePt q s) := by
    intro q s hAq
    obtain ⟨b1, b2, b3⟩ := posMir_bounds h.walk.n_pos hAq.2.1 hAq.2.2.1
    have hpp := posMir_posMir h.walk.c_lt hAq.1 hAq.2.2.1
    refine ⟨?_, posMir_key h.walk.c_lt hAq.1 hAq.2.1 hAq.2.2.1, ?_⟩
    · rw [h.walk.sideAttach_mir b1 b2 b3, hpp]; omega
    · rw [h.walk.sidePt_mir b1, hpp]
  obtain ⟨hB', hk'⟩ := hmir p' t' hA'
  obtain ⟨hB, hk0⟩ := hmir p t hA
  refine ⟨mir '' c0, image_mem_mirF.2 hc0, _, _, _, _, hB', hB, ?_, ?_, ?_⟩
  all_goals grind [mir]
