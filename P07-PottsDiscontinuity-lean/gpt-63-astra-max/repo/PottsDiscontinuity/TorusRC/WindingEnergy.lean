module

public import PottsDiscontinuity.TorusRC.BoundedChain

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength TorusTopology
open scoped Classical

variable {N M : ℕ}

/-! # Explicit vertical zigzags in the lifted right half -/

/-- A nearest-neighbor zigzag in the two columns x and x+1. -/
def columnZigzagSite (x : ℤ) (hx : Even x) (t : ℕ) : RotatedVertex :=
  ⟨(x + (t % 2 : ℕ), t), by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k + ((t + 1) / 2), ?_⟩
    omega⟩

theorem columnZigzagSite_adj (x : ℤ) (hx : Even x) (t : ℕ) :
    rotatedLattice.Adj (columnZigzagSite x hx t) (columnZigzagSite x hx (t + 1)) := by
  grind [rotatedLattice, columnZigzagSite, Nat.add_mod]

theorem columnZigzagSite_even (x : ℤ) (hx : Even x) (t : ℕ) (ht : Even t) :
    columnZigzagSite x hx t = liftedColumnSite x t hx (by exact_mod_cast ht) := by
  grind [columnZigzagSite, liftedColumnSite]

theorem columnZigzagSite_index (hNp : 0 < N) (hMp : 0 < M)
    (x : ℤ) (hx : Even x) (t : ℕ) :
    liftedEdgeIndex hNp hMp (columnZigzagSite x hx t)
      (columnZigzagSite x hx (t + 1)) =
      (periodicCoordinate hNp (x + 1), periodicCoordinate hMp (t + 1)) := by
  change (periodicCoordinate hNp (max (x + (t % 2))
    (x + ((t + 1) % 2))), periodicCoordinate hMp (max t (t + 1))) = _
  grind

/-- Every finite portion of an open zigzag gives a localized lifted path.
The endpoint is allowed to be the top seam lift at height M. -/
theorem columnZigzag_box_connection (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b x : ℤ) (hx : Even x) (s t R : ℕ)
    (hst : s ≤ t) (hR : t - s ≤ R) (hR1 : 1 ≤ R)
    (ha : a ≤ x) (hb : x + 1 ≤ b)
    (hopen : ∀ k, s ≤ k → k < t →
      A (periodicCoordinate hNp (x + 1), periodicCoordinate hMp (k + 1)) = true) :
    liftedBoxConnection hNp hMp A a b R
      (columnZigzagSite x hx s) (columnZigzagSite x hx t) := by
  have hwalk (d : ℕ) (hd : s + d ≤ t) :
      ∃ w : (liftedStripGraph hNp hMp A a b).Walk
          (columnZigzagSite x hx s) (columnZigzagSite x hx (s + d)),
        ∀ z ∈ w.support, inLiftedBox R (columnZigzagSite x hx s) z := by
    induction d with
    | zero =>
      refine ⟨.nil, ?_⟩
      simp [inLiftedBox]
    | succ d ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : (liftedStripGraph hNp hMp A a b).Adj
          (columnZigzagSite x hx (s + d)) (columnZigzagSite x hx (s + (d + 1))) := by
        refine ⟨columnZigzagSite_adj x hx (s + d), ?_, ?_, ?_⟩
        · rw [← Nat.add_assoc, columnZigzagSite_index]
          grind
        · dsimp [columnZigzagSite]
          omega
        · dsimp [columnZigzagSite]
          omega
      refine ⟨w.append (.cons hadj .nil), ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hw z hz
      · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at hz
        subst z
        dsimp [inLiftedBox, columnZigzagSite]
        constructor <;> apply abs_le.mpr <;> constructor <;> omega
  have hw := hwalk (t - s) (by omega)
  rw [Nat.add_sub_of_le hst] at hw
  exact hw

/-! # Completing the localized chain with bounded seam collars -/

/-- Open vertical-zigzag edges in the bottom and top collars of width L. -/
def columnCollarOpen (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (L : ℕ)
    (A : RCConfig N M) : Prop :=
  ∀ k, k < M → k < L ∨ M - L ≤ k →
    A (periodicCoordinate hNp (x + 1), periodicCoordinate hMp (k + 1)) = true

theorem columnZigzagSite_chain (x : ℤ) (hx : Even x) (n j : ℕ) :
    columnZigzagSite x hx (2 * n * j) = liftedChainSite x hx n j := by
  grind [columnZigzagSite_even, liftedChainSite, liftedColumnSite]

/-- Only boxes meeting the horizontal seam require forced zigzags. Their
required edges lie in collars of width R+2n, independently of the height M. -/
theorem liftedCPrime_of_interior_and_collar (hNp : 0 < N) (hMp : 0 < M)
    (a b x : ℤ) (hx : Even x) (hMeven : Even M) (n R : ℕ)
    (hn : 0 < n) (hR : 2 * n ≤ R) (ha : a ≤ x) (hb : x + 1 ≤ b)
    (A : RCConfig N M) (hcollar : columnCollarOpen hNp hMp x (R + 2 * n) A)
    (hinterior : ∀ j < M / (2 * n),
      R < 2 * n * j → 2 * n * j + R < M →
      liftedBoxConnection hNp hMp A a b R
        (liftedChainSite x hx n j) (liftedChainSite x hx n (j + 1))) :
    A ∈ liftedCPrime hNp hMp a b x hx hMeven n R := by
  have hR1 : 1 ≤ R := by omega
  have hdiv : 2 * n * (M / (2 * n)) ≤ M := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self M (2 * n)
  have hmod := Nat.mod_lt M (show 0 < 2 * n by omega)
  have hdecomp := Nat.mod_add_div M (2 * n)
  constructor
  · intro j hj
    by_cases hbottom : R < 2 * n * j
    · by_cases htop : 2 * n * j + R < M
      · solve_by_elim
      · have ht : 2 * n * (j + 1) ≤ M :=
          (Nat.mul_le_mul_left (2 * n) (Nat.succ_le_of_lt hj)).trans hdiv
        have hconn := columnZigzag_box_connection hNp hMp A a b x hx
          (2 * n * j) (2 * n * (j + 1)) R (Nat.mul_le_mul_left _ (Nat.le_succ j))
          (by omega) hR1 ha hb
          (fun k hsk hkt => hcollar k (by omega) (Or.inr (by omega)))
        rwa [columnZigzagSite_chain, columnZigzagSite_chain] at hconn
    · have ht : 2 * n * (j + 1) ≤ M :=
        (Nat.mul_le_mul_left (2 * n) (Nat.succ_le_of_lt hj)).trans hdiv
      have hconn := columnZigzag_box_connection hNp hMp A a b x hx
        (2 * n * j) (2 * n * (j + 1)) R (Nat.mul_le_mul_left _ (Nat.le_succ j))
        (by simpa [Nat.mul_add] using hR) hR1 ha hb
        (fun k hsk hkt => hcollar k (by omega) (Or.inl (by
          grind)))
      rwa [columnZigzagSite_chain, columnZigzagSite_chain] at hconn
  · have hconn := columnZigzag_box_connection hNp hMp A a b x hx
      (2 * n * (M / (2 * n))) M R hdiv (by omega) hR1 ha hb
      (fun k hsk hkt => hcollar k hkt (Or.inr (by omega)))
    rw [columnZigzagSite_chain, columnZigzagSite_even x hx M hMeven] at hconn
    exact hconn

/-! # Repeating a genuine lifted vertical period -/

abbrev verticalDeckStripHom (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b : ℤ) (l : ℤ) :
    liftedStripGraph hNp hMp A a b →g liftedStripGraph hNp hMp A a b where
  toFun := verticalDeck hM l
  map_rel' := by
    intro u v h
    exact ⟨verticalDeck_adj hM l h.1,by rw [verticalDeck_index]; exact h.2.1,h.2.2⟩

def periodColumnSite (hM : Even M) (x : ℤ) (hx : Even x) (l : ℤ) : RotatedVertex :=
  liftedColumnSite x (M*l) hx ((show Even (M:ℤ) by exact_mod_cast hM).mul_right l)

/-- A vertical winding path can be repeated over any finite range of deck
periods, retaining both actual open edges and precise vertical bounds. -/
theorem winding_path_repeat (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b x : ℤ) (hx : Even x)
    (hpath : liftedBoundedConnection hNp hMp A a b 0 M
      (liftedColumnSite x 0 hx ⟨0,rfl⟩)
      (liftedColumnSite x M hx (by exact_mod_cast hM))) (l : ℤ) (k : ℕ) :
    liftedBoundedConnection hNp hMp A a b (M*l) (M*(l+k))
      (periodColumnSite hM x hx l) (periodColumnSite hM x hx (l+k)) := by
  obtain ⟨w,hw⟩ := hpath
  have hstep (j : ℤ) : liftedBoundedConnection hNp hMp A a b (M*j) (M*(j+1))
      (periodColumnSite hM x hx j) (periodColumnSite hM x hx (j+1)) := by
    let F := verticalDeckStripHom hM hNp hMp A a b j
    have hstart : F (liftedColumnSite x 0 hx ⟨0,rfl⟩) = periodColumnSite hM x hx j := by
      apply Subtype.ext
      change (x,0+M*j) = (x,M*j)
      simp
    have hend : F (liftedColumnSite x M hx (by exact_mod_cast hM)) =
        periodColumnSite hM x hx (j+1) := by
      apply Subtype.ext
      change (x,M+M*j) = (x,M*(j+1))
      ring
    have hconn : liftedBoundedConnection hNp hMp A a b (M*j) (M*(j+1))
        (F (liftedColumnSite x 0 hx ⟨0,rfl⟩))
        (F (liftedColumnSite x M hx (by exact_mod_cast hM))) := by
      refine ⟨w.map F,?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨z',hzmem,heq⟩ := List.mem_map.mp hz
      subst z
      have h := hw z' hzmem
      change M*j ≤ z'.val.2 + M*j ∧
        z'.val.2 + M*j ≤ M*(j+1)
      constructor <;> nlinarith
    simpa [hstart, hend] using hconn
  induction k with
  | zero =>
    simp [Nat.cast_zero,add_zero]
    refine ⟨.nil,?_⟩
    simpa using ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := hstep (l+k)
    have heq : l + (k+1:ℕ) = (l+k)+1 := by omega
    rw [heq]
    refine ⟨p.append q,?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with hz | hz
    · have h := hp z hz
      constructor <;> nlinarith [show 0<M by exact_mod_cast hMp]
    · have h := hq z (List.mem_of_mem_tail hz)
      constructor <;> nlinarith

/-- Any finite lifted walk fits between a pair of integral vertical periods. -/
theorem walk_between_periods (hMp : 0 < M) {G : SimpleGraph RotatedVertex}
    {u v : RotatedVertex} (p : G.Walk u v) :
    ∃ L : ℕ, ∀ z ∈ p.support, -M*L ≤ z.val.2 ∧ z.val.2 ≤ M*L := by
  let L := ∑ z ∈ p.support.toFinset, z.val.2.natAbs
  refine ⟨L,?_⟩
  intro z hz
  have hNat :=
    Finset.single_le_sum (f := fun z : RotatedVertex => z.val.2.natAbs)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hz)
  have hcast : (z.val.2.natAbs:ℤ) ≤ L := by exact_mod_cast hNat
  have hlo : -z.val.2 ≤ (-z.val.2).natAbs := Int.le_natAbs
  rw [Int.natAbs_neg] at hlo
  have hhi : z.val.2 ≤ z.val.2.natAbs := Int.le_natAbs
  constructor <;> nlinarith

/-! # The finite terminal zigzag and the source winding event -/

/-- The source's primal winding event, with an explicit integer lift and a
single open seam edge. The width K is an honest geometric parameter. -/
def primalWindingSingleSeam (hNp : 0 < N) (hMp : 0 < M) (hM : Even M)
    (K : ℕ) : Set (RCConfig N M) :=
  {A | ∃ x : ℤ, ∃ hx : Even x, 0 ≤ x ∧ x ≤ K ∧
    liftedBoundedConnection hNp hMp A 0 K 0 M
      (liftedColumnSite x 0 hx ⟨0,rfl⟩)
      (liftedColumnSite x M hx (by exact_mod_cast hM)) ∧
    ∃ i₀ : Fin N, A (i₀,⟨0,hMp⟩) = true ∧
      ∀ i : Fin N, i ≠ i₀ → A (i,⟨0,hMp⟩) = false}

/-- Indexed edges of the terminal zigzag from height H to M. -/
def terminalZigzagEdges (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (H : ℕ) :
    Finset (Fin N × Fin M) :=
  (Finset.Ico H M).image (fun k : ℕ =>
    (periodicCoordinate hNp (x + 1),periodicCoordinate hMp (k + 1)))

theorem terminalZigzagEdges_card_le (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (H : ℕ) :
    (terminalZigzagEdges hNp hMp x H).card ≤ M - H :=
  Finset.card_image_le.trans_eq (Nat.card_Ico H M)

theorem terminalZigzagEdges_column (hNp : 0 < N) (hMp : 0 < M) (x : ℤ) (H : ℕ)
    (e : Fin N × Fin M) (he : e ∈ terminalZigzagEdges hNp hMp x H) :
    e.1 = periodicCoordinate hNp (x + 1) := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  rfl

theorem terminalZigzagEdges_contains_seam (hNp : 0 < N) (hMp : 0 < M) (x : ℤ)
    (H : ℕ) (hH : H < M) :
    (periodicCoordinate hNp (x + 1),⟨0,hMp⟩) ∈
      terminalZigzagEdges hNp hMp x H := by
  apply Finset.mem_image.mpr
  refine ⟨M - 1, Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  apply Prod.ext
  · rfl
  apply Fin.ext
  change ((((M - 1 : ℕ) : ℤ) + 1) % M).toNat = 0
  simp_all

/-- The terminal zigzag with its precise vertical range, rather than just a
box localization. -/
theorem columnZigzag_bounded_connection (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b x : ℤ) (hx : Even x) (s t : ℕ)
    (hst : s ≤ t) (ha : a ≤ x) (hb : x + 1 ≤ b)
    (hopen : ∀ k, s ≤ k → k < t →
      A (periodicCoordinate hNp (x + 1),periodicCoordinate hMp (k + 1)) = true) :
    liftedBoundedConnection hNp hMp A a b s t
      (columnZigzagSite x hx s) (columnZigzagSite x hx t) := by
  have hwalk (d : ℕ) (hd : s + d ≤ t) :
      ∃ w : (liftedStripGraph hNp hMp A a b).Walk
        (columnZigzagSite x hx s) (columnZigzagSite x hx (s + d)),
        ∀ z ∈ w.support, s ≤ z.val.2 ∧ z.val.2 ≤ t := by
    induction d with
    | zero =>
      refine ⟨.nil,?_⟩
      simp_all [SimpleGraph.Walk.support_nil, columnZigzagSite]
    | succ d ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      have hadj : (liftedStripGraph hNp hMp A a b).Adj
          (columnZigzagSite x hx (s + d)) (columnZigzagSite x hx (s + (d + 1))) := by
        refine ⟨columnZigzagSite_adj x hx (s + d),?_,?_,?_⟩
        · rw [← Nat.add_assoc,columnZigzagSite_index]
          grind
        · dsimp [columnZigzagSite]
          omega
        · dsimp [columnZigzagSite]
          omega
      refine ⟨w.append (.cons hadj .nil),?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hw z hz
      · simp [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,
          List.tail_cons,List.mem_singleton] at hz
        subst z
        dsimp [columnZigzagSite]
        omega
  have h := hwalk (t-s) (by omega)
  rw [Nat.add_sub_of_le hst] at h
  exact h

/-- Closing all other seam edges preserves the bounded chain and the chosen
terminal zigzag, which together produce the source's primal winding event. -/
theorem boundedChain_terminal_implies_winding (hNp : 0 < N) (hMp : 0 < M)
    (hM : Even M) (n : ℕ) (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ))
    (k : ℕ) (hheight : 2 * n * k < M) (A : RCConfig N M)
    (hchain : A ∈ boundedRectangleChain hNp hMp n i hi k)
    (hterminal : ∀ e ∈ terminalZigzagEdges hNp hMp i.val (2 * n * k), A e = true)
    (hclosed : ∀ j : Fin N, j ≠ periodicCoordinate hNp (i.val + 1) →
      A (j,⟨0,hMp⟩) = false) :
    A ∈ primalWindingSingleSeam hNp hMp hM (3 * n + 1) := by
  obtain ⟨w,hw⟩ := hchain
  let F : liftedStripGraph hNp hMp A 0 (3 * n) →g
      liftedStripGraph hNp hMp A 0 (3 * n + 1) :=
    ⟨id,fun h => ⟨h.1,h.2.1,
      ⟨h.2.2.1.1,by have hh := h.2.2.1.2; dsimp [id]; omega⟩,
      ⟨h.2.2.2.1,by have hh := h.2.2.2.2; dsimp [id]; omega⟩⟩⟩
  have hz0 : liftedChainSite i.val hi n 0 = liftedColumnSite i.val 0 hi ⟨0,rfl⟩ := rfl
  have hHeven : Even (2 * n * k) := ⟨n*k,by ring⟩
  have hzH : columnZigzagSite i.val hi (2 * n * k) = liftedChainSite i.val hi n k := by
    simp [*, columnZigzagSite_even, liftedChainSite, liftedColumnSite]
  have htail := columnZigzag_bounded_connection hNp hMp A 0 (3 * n + 1)
    i.val hi (2*n*k) M hheight.le (by omega) (by omega)
    (fun j hj hjM => hterminal _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_Ico.mpr ⟨hj,hjM⟩,rfl⟩))
  rw [hzH,columnZigzagSite_even _ _ _ hM] at htail
  obtain ⟨p,hp⟩ := htail
  refine ⟨i.val,hi,by omega,by omega,?_,
    periodicCoordinate hNp (i.val+1),?_,hclosed⟩
  · rw [← hz0]
    refine ⟨(w.map F).append p,?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨z',hz',heq⟩ := List.mem_map.mp hz
      change z' = z at heq
      subst z
      have h := hw z' hz'
      have hh : (2 : ℤ) * n * k < M := by exact_mod_cast hheight
      omega
    · have h := hp z (List.mem_of_mem_tail hz)
      omega
  · exact hterminal _ (terminalZigzagEdges_contains_seam hNp hMp i.val _ hheight)

/-! # Finite-energy completion of the source's primal winding event -/

def seamOtherEdges (hMp : 0 < M) (i₀ : Fin N) : Finset (Fin N × Fin M) :=
  (Finset.univ.erase i₀).image (fun i => (i,⟨0,hMp⟩))

theorem seamOtherEdges_card_le (hMp : 0 < M) (i₀ : Fin N) :
    (seamOtherEdges hMp i₀).card ≤ N :=
  Finset.card_image_le.trans (Finset.card_erase_le.trans_eq (by simp))

private theorem boundedChain_mono (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3*n+1)) (hi : Even (i.val : ℤ)) (k : ℕ)
    {A B : RCConfig N M} (hAB : A ≤ B)
    (hA : A ∈ boundedRectangleChain hNp hMp n i hi k) :
    B ∈ boundedRectangleChain hNp hMp n i hi k := by
  obtain ⟨w,hw⟩ := hA
  refine ⟨w.map ⟨id,fun h => liftedStripGraph_mono hNp hMp 0 (3*n) hAB h⟩,?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨z',hz',heq⟩ := List.mem_map.mp hz
  subst z; exact hw z' hz'

/-- Complete a bounded chain with its terminal zigzag, and close every seam
edge except the chosen one. Both costs are finite-energy costs on actual
indexed edges. The slightly enlarged strip leaves room for the zigzag. -/
theorem primalWinding_probability_ge_boundedChain (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (n : ℕ) (i : Fin (3*n+1)) (hi : Even (i.val : ℤ))
    (k : ℕ) (hheight : 2*n*k < M) :
    ((1 - (rcCriticalParameter q).val) ^ N *
      fkOpenEnergy (torusRCBridgeParameters q) ^ (M - 2*n*k)) *
      torusRCProbability hN hM q (boundedRectangleChain hNp hMp n i hi k) ≤
      torusRCProbability hN hM q (primalWindingSingleSeam hNp hMp hM (3*n+1)) := by
  let T := terminalZigzagEdges hNp hMp i.val (2*n*k)
  let i₀ := periodicCoordinate hNp (i.val+1)
  let S := seamOtherEdges hMp i₀
  let E := boundedRectangleChain hNp hMp n i hi k
  let U : Set (RCConfig N M) := {A | ∀ e ∈ T, A e = true}
  have hstable : ∀ e ∈ S, ∀ A : RCConfig N M,
      A ∈ E ∩ U ↔ toggleEdge A e ∈ E ∩ U := by
    intro e he A
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    have hchain := boundedRectangleChain_toggle_seam hNp hMp n i hi k hheight
      (j,⟨0,hMp⟩) rfl A
    have haway (f : Fin N × Fin M) (hf : f ∈ T) :
        toggleEdge A (j,⟨0,hMp⟩) f = A f := by
      apply toggleEdge_away
      intro hfe
      have hc := terminalZigzagEdges_column hNp hMp i.val (2*n*k) f hf
      grind
    constructor
    · rintro ⟨hc,hu⟩
      refine ⟨hchain.mp hc,?_⟩
      intro f hf
      rw [haway f hf]
      exact hu f hf
    · rintro ⟨hc,hu⟩
      refine ⟨hchain.mpr hc,?_⟩
      intro f hf
      have h := hu f hf
      rw [haway f hf] at h
      exact h
  have hclose := TorusLoops.torusRCProbability_close_finite_set hN hM q S (E ∩ U) hstable
  have hopen := torusRCProbability_allOpen_inter_ge hN hM hN4 hM4 q T E
    (fun {_ _} => boundedChain_mono hNp hMp n i hi k)
  rw [Set.inter_comm] at hopen
  have hsub : (E ∩ U) ∩ {A | ∀ e ∈ S, A e = false} ⊆
      primalWindingSingleSeam hNp hMp hM (3*n+1) := by
    rintro A ⟨⟨hc,hu⟩,hcl⟩
    apply boundedChain_terminal_implies_winding hNp hMp hM n i hi k hheight A hc hu
    intro j hj
    exact hcl (j,⟨0,hMp⟩) (Finset.mem_image.mpr
      ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩)
  have hc0 := (sub_pos.mpr (criticalParameter_lt_one q)).le
  have hc1 : 1 - (rcCriticalParameter q).val ≤ 1 := by
    have h := criticalParameter_pos q
    linarith
  have ho0 := (fkOpenEnergy_pos (torusRCBridgeParameters q)).le
  calc
    _ ≤ ((1-(rcCriticalParameter q).val)^S.card *
        fkOpenEnergy (torusRCBridgeParameters q)^T.card) * torusRCProbability hN hM q E :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_of_le_one hc0 hc1 (seamOtherEdges_card_le hMp i₀))
        (pow_le_pow_of_le_one ho0
          (fkOpenEnergy_le_one (torusRCBridgeParameters q)) (terminalZigzagEdges_card_le hNp hMp i.val (2*n*k)))
        (pow_nonneg ho0 _) (pow_nonneg hc0 S.card)) (torusRCProbability_nonneg hN hM q E)
    _ = (1-(rcCriticalParameter q).val)^S.card *
        (fkOpenEnergy (torusRCBridgeParameters q)^T.card * torusRCProbability hN hM q E) := by ring
    _ ≤ (1-(rcCriticalParameter q).val)^S.card * torusRCProbability hN hM q (E ∩ U) :=
      mul_le_mul_of_nonneg_left hopen (pow_nonneg hc0 _)
    _ ≤ _ :=
      hclose.trans (torusRCProbability_mono hN hM q hsub)

end PottsDiscontinuity.TorusRC
