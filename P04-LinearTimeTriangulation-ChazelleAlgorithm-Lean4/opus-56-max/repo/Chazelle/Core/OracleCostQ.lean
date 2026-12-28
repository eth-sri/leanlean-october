module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleQueryExec

/-!
# Lemma 3.6 (WP-H), part 25: the sizes behind the query cost

For a `γ`-canonical normal form of a chain (degree cap `4`):

* `gamma_pos`: `γ ≥ 1` (the walk has counted edges, and some arc meets one);
* `arcWt_le_gamma`: an arc of a region meets at most `γ` counted edges;
* `scanLen_le`: the walk edges scanned for an arc are at most `γ + 10` (and `2 m + 9`) — all but
  the seven box and slit edges among them are counted edges met by the arc;
* `region_arcs_le`: a region lists at most `5` arcs (`arcsPerRegion`, degree `≤ 4`).
-/

namespace Chazelle.Core.OracleR

open OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {M : Model} {a b : ℝ} {p r : ℕ}

variable {C : Chain} {Q : Polygon} {N : NF} {γ : ℕ}

/-- An arc of a region of a `γ`-semigranular family meets at most `γ` counted edges. -/
theorem arcWt_le_gamma (hGM : M.GoodModel) {F : Set (Set Point)}
    (hF : M.ChordFamily Q F) (hsg : M.Semigranular F γ) {U : Set Point} (hU : U ∈ M.regions F)
 (harc : M.IsArc F U a b) : M.arcWt a b ≤ γ := by
  exact (le_csSup ((((walkAx_of_goodModel hGM).arcs_bound hF.2.1 hF.1 hU).1.image _).bddAbove) ⟨(a, b), harc, rfl⟩).trans (hsg U hU)

/-- A finite set of counted edges met by an interval bounds its weight from below. -/
theorem card_le_arcWt (T : Finset ℕ)
    (hT : ∀ q ∈ T, q < M.W.n ∧ M.counted q ∧ sideInArc a b (q + 1 / 2)) :
    T.card ≤ M.arcWt a b := by
  unfold Model.arcWt
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun q hq => ?_) (auto (Set.finite_Iio M.W.n).subset)
  obtain ⟨h1, h2, h3⟩ := hT q hq
  exact ⟨h1, h2, 1 / 2, by norm_num, by norm_num, h3⟩

/-- **`γ ≥ 1`** for a `γ`-canonical normal form of a chain. -/
theorem gamma_pos (hP : C.P.Simple) (hC : IsCanonicalNF C.model Q N γ 4) : 1 ≤ γ := by
  have hGM : C.model.GoodModel := auto Or.inl
  have hF := hC.1.1
  have hsg := hC.2.2.1.semigranular
  have hnW := walk_n C
  have hm1 := C.one_le
  by_contra h0
  have hγ : γ = 0 := by omega
  subst hγ
  by_cases hne : (N.F C.model Q).Nonempty
  · exact auto (walkAx_of_goodModel hGM).not_semigranular_zero hF.2.1 hF.1 hne _
      (show 6 ≤ 6 ∧ 6 < 2 * C.m + 6 by omega)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨U, hU, a, b, harc⟩ := (auto arcCover C.model Q).1
    have hab : a = 0 ∧ b = 0 := by
      rcases_1
    obtain ⟨rfl, rfl⟩ := hab
    have := card_le_arcWt (M := C.model) (a := 0) (b := 0) {6} (by grind [sideInArc, Chain.model])
    have := auto arcWt_le_gamma
    grind

/-- All but at most seven walk edges of a set are counted edges. -/
theorem card_counted_ge (m : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q < 2 * m + 7) :
    S.card ≤ (S.filter fun q => 6 ≤ q ∧ q < 2 * m + 6).card + 7 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := S)
    fun q => 6 ≤ q ∧ q < 2 * m + 6
  have hc := Finset.card_le_card (show S.filter (fun q => ¬ (6 ≤ q ∧ q < 2 * m + 6)) ⊆ Finset.range 6 ∪ {2 * m + 6} by
      grind)
  grind

section
variable (hP : C.P.Simple) (hC : IsCanonicalNF C.model Q N γ 4)
include hP hC

/-- **The walk edges scanned for an arc.** -/
theorem scanLen_le
    (hp : p < N.arcs.length) :
    scanLenR N (2 * C.m + 7) N.arcs.length p ≤ γ + 10 ∧
      scanLenR N (2 * C.m + 7) N.arcs.length p ≤ 2 * C.m + 9 := by
  classical
  have hN := hC.1
  have hnW := walk_n C
  obtain ⟨reg, hR, hA, harc⟩ := isArc_sj hN hp
  have hwt := arcWt_le_gamma (auto Or.inl) hN.1 hC.2.2.1.semigranular (hR.1 _ (hA.1 _ (NFLoc.seq_lt hN hp)).1) harc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpp⟩ := id hN
  obtain ⟨⟨hs0, hs1, -⟩, ⟨he0, he1, -⟩⟩ := hpp _ (NFLoc.seq_lt hN hp)
  set se := (N.arc (sj N p)).s.edge
  set ee := (N.arc (sj N p)).e.edge
  have hsk : sk C.model Q N p = se + C.model.param Q (N.arc (sj N p)).s := rfl
  have hek : ek C.model Q N p = ee + C.model.param Q (N.arc (sj N p)).e := rfl
  have hts1 : C.model.param Q (N.arc (sj N p)).s < 1 := hs1
  have hte0 : 0 ≤ C.model.param Q (N.arc (sj N p)).e := he0
  have ha1 := harc.2.1
  have hb1 := harc.2.2.2.1
  rw [hnW] at ha1 hb1
  have hee : ee < 2 * C.m + 7 := by
    have : (ee : ℝ) < 2 * C.m + 7 := by grind
    exact_mod_cast this
  have hw := wrap_iff hN (auto Or.inl) hp
  unfold scanLenR
  by_cases hwr : p + 1 < N.arcs.length
  · rw [ite_eq_left hwr]
    have hab := hw.2 hwr
    rw [hsk, hek] at hab
    have hT := card_le_arcWt (M := C.model) (a := sk C.model Q N p)
      (b := ek C.model Q N p) ((Finset.Ioo se ee).filter fun q => 6 ≤ q ∧ q < 2 * C.m + 6) (by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Ioo] at hq
        refine ⟨by omega, hq.2, ?_⟩
        rw [hsk, hek]; unfold sideInArc; rw [ite_eq_left hab]
        have h1 : (se : ℝ) + 1 ≤ q := by exact_mod_cast hq.1.1
        have h2 : (q : ℝ) + 1 ≤ ee := by exact_mod_cast hq.1.2
        grind)
    have hc := auto card_counted_ge C.m (Finset.Ioo se ee)
    rw [Nat.card_Ioo] at hc
    omega
  · rw [ite_eq_right hwr]
    have hes : ee ≤ se := by
      have : (ee : ℝ) < se + 1 := by grind
      have : ee < se + 1 := by exact_mod_cast this
      omega
    have hT := card_le_arcWt (M := C.model) ((Finset.Ioo se (2 * C.m + 7) ∪ Finset.range ee).filter
      fun q => 6 ≤ q ∧ q < 2 * C.m + 6) (by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioo, Finset.mem_range] at hq
        refine ⟨by omega, hq.2, ?_⟩
        unfold sideInArc; rw [ite_eq_right (show ¬ (sk C.model Q N p < ek C.model Q N p) by grind), hsk, hek]
        rcases hq.1 with h | h
        · left
          have h1 : (se : ℝ) + 1 ≤ q := by exact_mod_cast h.1
          linarith
        · right
          have h2 : (q : ℝ) + 1 ≤ ee := by exact_mod_cast h
          linarith)
    have hc := auto card_counted_ge C.m (Finset.Ioo se (2 * C.m + 7) ∪ Finset.range ee)
    rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        grind), Nat.card_Ioo, Finset.card_range] at hc
    omega

/-- **A region lists at most five arcs.** -/
theorem region_arcs_le
    (hr : r < N.regions.length) : (N.region r).arcs.length ≤ 5 := by
  classical
  have hGM : C.model.GoodModel := auto Or.inl
  obtain ⟨hF, -, -, reg, hR, -, hA, hRs, -⟩ := hC.1
  have hU := hR.1 r hr
  have hnd := (hRs r hr).2.2.1
  set L := (N.region r).arcs
  set f : ℕ → ℝ × ℝ := fun j => (C.model.key Q (N.arc j).s, C.model.key Q (N.arc j).e)
  have_hmem_2
  obtain ⟨hfin, hcard⟩ := (walkAx_of_goodModel hGM).arcs_bound hF.2.1 hF.1 hU
  have hdeg := hC.2.1 _ hU
  have_hL_4
  have h1 := (Set.InjOn.ncard_image (show Set.InjOn f {j | j ∈ L} by
      intro j hj j' hj' hjj
      obtain ⟨h1, h2⟩ := hmem j hj
      obtain ⟨h1', h2'⟩ := hmem j' hj'
      exact hA.2.1 j j' h1 h1' (h2.trans h2'.symm) (congrArg Prod.fst hjj))).symm
  have h2 := Set.ncard_le_ncard (show f '' {j | j ∈ L} ⊆ {ab : ℝ × ℝ | C.model.IsArc (N.F C.model Q) (reg r) ab.1 ab.2} by
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := hmem j hj
      have := (hA.1 j h1).2
      grind) hfin
  omega

/-- **At most five arcs per region.** -/
theorem arcs_le_regions :
    N.arcs.length ≤ 5 * N.regions.length := by
  classical
  obtain ⟨reg, hR, hA, -⟩ := NFLoc.isNF_arcs hC.1
  have := Finset.card_le_mul_card_image_of_maps_to
    (t := Finset.range N.regions.length)
    (fun j hj => Finset.mem_range.2 (hA.1 j (Finset.mem_range.1 hj)).1) 5 (by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      calc ((Finset.range N.arcs.length).filter fun j => (N.arc j).reg = r).card
          ≤ (N.region r).arcs.toFinset.card := by
            apply Finset.card_le_card
            intro j hj
            rw [Finset.mem_filter, Finset.mem_range] at hj
            rw [List.mem_toFinset]
            exact (hA.2.2.2 r hr' j).2 hj
        _ ≤ (N.region r).arcs.length := List.toFinset_card_le _
        _ ≤ 5 := auto region_arcs_le)
  grind

end

/-- **The regions of a normal form are one more than its chords.** -/
theorem regions_eq (hP : C.P.Simple) (hN : C.model.IsNF Q N) :
    N.regions.length = N.chords.length + 1 := by
  classical
  obtain ⟨hF, hinj, -, reg, hR, -⟩ := hN
  obtain ⟨-, hcard, -⟩ := regionTree C.model Q _ (auto Or.inl) hF
  -- the regions
  have hRc : (C.model.regions (N.F C.model Q)).ncard = N.regions.length := by
    rw [show C.model.regions (N.F C.model Q) = reg '' Set.Iio N.regions.length by
        ext U; constructor
        · intro hU; obtain ⟨r, hr, rfl⟩ := hR.2.2 U hU; exact ⟨r, hr, rfl⟩
        · rintro ⟨r, hr, rfl⟩; exact hR.1 r hr, Set.InjOn.ncard_image (s := Set.Iio N.regions.length)
      fun a ha b hb h => auto hR.2.1 a b, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  -- the chords
  have hFc : (N.F C.model Q).ncard = N.chords.length := by
    rw [show N.F C.model Q = (fun i => (N.chord i).toSet C.model Q) ''
      Set.Iio N.chords.length by
        ext c; constructor
        · rintro_r
          obtain_i_3
          refine_i_2
          grind [NF.chord]
        grind [NF.chord, NF.F], Set.InjOn.ncard_image (s := Set.Iio N.chords.length) fun a ha b hb h => auto hinj a b,
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  omega
