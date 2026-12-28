module

public import PottsDiscontinuity.TorusRC.Crossing
public import PottsDiscontinuity.TorusRC.AnnularExclusion
public import PottsDiscontinuity.TorusTopology.ClusterVerticalValues
public import PottsDiscontinuity.TorusTopology.BoundarySpan
public import PottsDiscontinuity.TorusTopology.IndexedWalk
public import PottsDiscontinuity.TorusTopology.LiftedPotentials

/-! # Blocked strips and the clusters winding between them -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.TorusRC
open Torus CorrLength TorusTopology SixVertex TorusLoops

variable {N : ℕ} (hN : Even N) (hNp : 0 < N) {A : RCConfig N N}

/-- No open path crosses the vertical strip `[a, a + w]`. -/
def Blocked (A : RCConfig N N) (a w : ℤ) : Prop :=
  ∀ y y', ¬conn hNp A (Set.Icc a (a + w) ×ˢ Set.univ) (a, y) (a + w, y')

/-- The sites on the left of a blocked strip. -/
def leftOf (A : RCConfig N N) (a w : ℤ) : Set (ℤ × ℤ) :=
  {z | z.1 ≤ a ∨ ∃ y, conn hNp A (Set.Icc a (a + w) ×ˢ Set.univ) (a, y) z}

variable {hNp}

theorem Blocked.lt {a w : ℤ} (h : Blocked hNp A a w) (hw : 0 < w) {z : ℤ × ℤ} (hz : z ∈ leftOf hNp A a w) : z.1 < a + w := by
  rcases hz with hz | ⟨y, hz⟩
  · omega
  · refine lt_of_le_of_ne (conn_mem hz).1.2 fun hz' => h y z.2 (hz' ▸ hz)

theorem Blocked.leftOf_iff {a w : ℤ} (h : Blocked hNp A a w) (hw : 0 < w) {u v : ℤ × ℤ} (huv : conn hNp A Set.univ u v) :
    u ∈ leftOf hNp A a w ↔ v ∈ leftOf hNp A a w := by
  have key {u v : RotatedVertex} (huv : (region hNp A Set.univ).Adj u v) (hu : u.val ∈ leftOf hNp A a w) :
      v.val ∈ leftOf hNp A a w := by
    have h₁ := h.lt hw hu
    have h₂ := (abs_eq (zero_le_one' ℤ)).1 huv.1.1
    by_cases hv : v.val.1 ≤ a
    · exact .inl hv
    have hu' : ∃ y, conn hNp A (Set.Icc a (a + w) ×ˢ Set.univ) (a, y) u := by
      rcases hu with hu | hu
      · obtain rfl : a = u.val.1 := by omega
        exact ⟨u.val.2, conn_refl A ⟨⟨le_rfl, by omega⟩, trivial⟩ u.2⟩
      · exact hu
    obtain ⟨y, hy⟩ := hu'
    exact .inr ⟨y, (conn_step huv.1 huv.2.1 (conn_mem hy) ⟨⟨by omega, by omega⟩, trivial⟩ _).1 hy⟩
  obtain ⟨-, hu, hv, ⟨p⟩⟩ := huv
  suffices ∀ {u v} (p : (region hNp A Set.univ).Walk u v), u.val ∈ leftOf hNp A a w ↔ v.val ∈ leftOf hNp A a w from this p
  intro u v p
  induction p with
  | nil => rfl
  | cons h _ ih => exact Iff.trans ⟨key h, key h.symm⟩ ih

theorem lift_adj {u : RotatedVertex} {b : FaceVertex N N true} (h : (diamondOpenGraph hN hN true A).Adj (proj hN hNp u) b) :
    ∃ v, proj hN hNp v = b ∧ (region hNp A Set.univ).Adj u v := by
  obtain ⟨⟨e, he, h⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
  have key (l l' : RotatedVertex) (hl : rotatedLattice.Adj l l') (he' : liftedEdgeIndex hNp hNp l l' = e)
      (h₁ : proj hN hNp u = proj hN hNp l) (h₂ : b = proj hN hNp l') : ∃ v, proj hN hNp v = b ∧ (region hNp A Set.univ).Adj u v := by
    obtain ⟨h₃, h₄⟩ := (proj_congr hN hNp).1 h₁
    refine ⟨⟨(l'.val.1 + (u.val.1 - l.val.1), l'.val.2 + (u.val.2 - l.val.2)), ?_⟩, ((proj_congr hN hNp).2 ⟨?_, ?_⟩).trans h₂.symm, ⟨?_, ?_⟩, ?_, trivial, trivial⟩
    · have := (l'.2.add u.2).sub l.2
      convert this using 1; ring
    · simpa using (h₃.sub_right l.val.1).add_left l'.val.1
    · simpa using (h₄.sub_right l.val.2).add_left l'.val.2
    · rw [← hl.1]; congr 1; dsimp only; ring
    · rw [← hl.2]; congr 1; dsimp only; ring
    · rw [← he, ← he']
      refine congrArg A (show cellAt hNp (_, _) = cellAt hNp (_, _) from (cellAt_congr hNp).2 ⟨?_, ?_⟩)
      · have := (h₃.sub_right l.val.1).add_left (max l.val.1 l'.val.1)
        rw [sub_self, add_zero] at this
        convert this using 1; dsimp only; omega
      · have := (h₄.sub_right l.val.2).add_left (max l.val.2 l'.val.2)
        rw [sub_self, add_zero] at this
        convert this using 1; dsimp only; omega
  rw [← edgeLift_projects hN hN hNp hNp, ← edgeLift_projects hN hN hNp hNp] at h
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key _ _ (edgeLift_adj e) (edgeLift_index hNp hNp e) h₁ h₂
  · exact key _ _ (edgeLift_adj e).symm ((liftedEdgeIndex_comm ..).trans (edgeLift_index hNp hNp e)) h₁ h₂

include hN in
theorem conn_period {S S' : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : conn hNp A S u v) (a b : ℤ)
    (hS : ∀ z ∈ S, (z.1 + N * a, z.2 + N * b) ∈ S') :
    conn hNp A S' (u.1 + N * a, u.2 + N * b) (v.1 + N * a, v.2 + N * b) := by
  have hN' : Even (N : ℤ) := by exact_mod_cast hN
  let T : TorusSymm N := .shift (N * a) (N * b) (hN'.mul_right a) (hN'.mul_right b)
  have hA : T.act hNp A = A := funext fun e => by
    have h : T.act hNp A (cellAt hNp (e.1.val, e.2.val)) = A (cellAt hNp (e.1.val, e.2.val)) :=
      (T.act_cellAt hNp A _).trans (congrArg A ((cellAt_congr hNp).2 ⟨by simp [T, TorusSymm.shift, Int.ModEq], by
        simp [T, TorusSymm.shift, Int.ModEq]⟩))
    rwa [cellAt, periodicCoordinate_nat, periodicCoordinate_nat] at h
  exact T.conn_act (hA.symm ▸ h) hS rfl rfl

include hN in
/-- A vertical period in a strip blocks the crossings of the translated dual configuration: the signed number of
passages of a crossing below a site is constant along the period, but it is 0 far down and 1 far up. -/
theorem blocked_dual {a n x : ℤ} (h : conn hNp A (Set.Icc a (a + n) ×ˢ Set.univ) (x, 0) (x, N)) :
    Blocked hNp (translatedDualConfig A) a (n + 1) := by
  rintro y y' ⟨-, hu, hv, ⟨p⟩⟩
  obtain ⟨L, hL⟩ := walk_between_periods hNp p
  have hx := h.1.1
  have hN' : Even (N : ℤ) := by exact_mod_cast hN
  have hx' : Even x := by simpa using h.2.choose
  have hq := conn_chain (hNp := hNp) (S := Set.Icc a (a + n) ×ˢ Set.univ) (fun l : ℕ => (x, -(N * L : ℤ) + N * l)) (2 * L) ⟨hx, trivial⟩
    (by simpa using hx'.add (hN'.mul_right L).neg) fun l _ => by
      have := conn_period (S' := Set.Icc a (a + n) ×ˢ Set.univ) hN h 0 (l - L) fun z hz => ⟨by simpa using hz.1, trivial⟩
      convert this using 2 <;> push_cast <;> ring
  let c (z : RotatedVertex) : ℤ := (p.darts.map fun d => passBelow d.fst.val d.snd.val z.val).sum
  have hstep {z w : RotatedVertex} (h : (region hNp A (Set.Icc a (a + n) ×ˢ Set.univ)).Adj z w) (hzw : w.val.1 = z.val.1 + 1) :
      c z = c w := by
    have h₁ := h.2.2.1.1.1
    have h₂ := h.2.2.2.1.2
    have ht := darts_telescope (fun b : RotatedVertex => if b.val.1 = w.val.1 ∧ b.val.2 < z.val.2 then (1 : ℤ) else 0)
      (fun a b => passBelow a.val b.val w.val) (fun a b => passBelow a.val b.val z.val) p fun d _ => ?_
    · rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega), sub_self] at ht
      exact (sub_eq_zero.1 ht).symm
    · refine passBelow_step d.adj.1 h.1 hzw fun hc => ?_
      have h₃ := d.adj.2.1
      have h₄ := (abs_eq (zero_le_one' ℤ)).1 d.adj.1.1
      have h₅ := (abs_eq (zero_le_one' ℤ)).1 d.adj.1.2
      have h₆ := (abs_eq (zero_le_one' ℤ)).1 h.1.2
      have h₇ := translatedDual_cellAt hNp A (max z.val.1 w.val.1) (max z.val.2 w.val.2)
      rw [show A (cellAt hNp (_, _)) = true from h.2.1, show max z.val.1 w.val.1 + 1 = max d.fst.val.1 d.snd.val.1 by omega,
        show max z.val.2 w.val.2 = max d.fst.val.2 d.snd.val.2 by omega] at h₇
      exact Bool.false_ne_true (h₇.symm.trans h₃)
  have hc {z w : RotatedVertex} (q : (region hNp A (Set.Icc a (a + n) ×ˢ Set.univ)).Walk z w) : c z = c w := by
    induction q with
    | nil => rfl
    | @cons z w _ h _ ih =>
      rw [← ih]
      have := (abs_eq (zero_le_one' ℤ)).1 h.1.1
      obtain h' | h' : w.val.1 = z.val.1 + 1 ∨ z.val.1 = w.val.1 + 1 := by omega
      exacts [hstep h h', (hstep h.symm h').symm]
  obtain ⟨-, _, _, ⟨q⟩⟩ := hq
  have h₀ := hc q
  rw [show c _ = 0 from List.sum_eq_zero fun y hy => ?_] at h₀
  · have h₂ := darts_telescope (fun b : RotatedVertex => if x < b.val.1 then (0 : ℤ) else 1)
      (fun a b => passBelow a.val b.val (x, -(N * L : ℤ) + N * (2 * L : ℕ))) (fun _ _ => 0) p fun d hd => ?_
    · rw [ite_eq_right (by dsimp only; have := hx.1; omega), ite_eq_left (by dsimp only; have := hx.2; omega)] at h₂
      simp only [List.map_const', List.sum_replicate, smul_zero, sub_zero] at h₂
      exact absurd (h₀.trans h₂) (by decide)
    · have h₁ := hL _ (p.dart_fst_mem_support_of_mem_darts hd)
      have h₂ := hL _ (p.dart_snd_mem_support_of_mem_darts hd)
      have h₃ := (abs_eq (zero_le_one' ℤ)).1 d.adj.1.1
      obtain ⟨i, hi⟩ := d.fst.property
      obtain ⟨j, hj⟩ := d.snd.property
      obtain ⟨k, hk⟩ := hx'.add (hN'.mul_right (L : ℤ))
      simp only [passBelow, show -(N * L : ℤ) + N * (2 * L : ℕ) = N * L by push_cast; ring, neg_mul] at h₁ h₂ ⊢
      generalize (N : ℤ) * L = B at *
      split_ifs <;> omega
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    have h₁ := hL _ (p.dart_fst_mem_support_of_mem_darts hd)
    have h₂ := hL _ (p.dart_snd_mem_support_of_mem_darts hd)
    simp only [passBelow, Nat.cast_zero, mul_zero, add_zero, neg_mul] at h₁ h₂ ⊢
    generalize (N : ℤ) * L = B at h₁ h₂ ⊢
    split_ifs <;> omega

/-- A blocked strip kills all horizontal windings. -/
theorem Blocked.horizontal_zero {w : ℤ} (h : Blocked hNp A 0 w) (hw : 0 < w) (hwN : w < N) (f : diamondCycleSpace hN hN A) :
    diamondHorizontalDisplacement A f.val = 0 := by
  classical
  have hL (z : RotatedVertex) (h₀ : 0 ≤ z.val.1) (h₁ : z.val.1 < N) :
      (faceLift (proj hN hNp z)).val ∈ leftOf hNp A 0 w ↔ z.val ∈ leftOf hNp A 0 w := by
    have h₂ : (faceLift (proj hN hNp z)).val = (z.val.1, z.val.2 + N * -(z.val.2 / N)) := by
      refine Prod.ext ((periodicCoordinate_val hNp _).trans (Int.emod_eq_of_lt h₀ h₁)) ((periodicCoordinate_val hNp _).trans ?_)
      rw [Int.emod_def]; ring
    rw [h₂]
    refine or_congr Iff.rfl ⟨fun ⟨y, hy⟩ => ⟨y + N * (z.val.2 / N), ?_⟩, fun ⟨y, hy⟩ => ⟨y + N * -(z.val.2 / N), ?_⟩⟩
    · simpa using conn_period (S' := Set.Icc 0 (0 + w) ×ˢ Set.univ) hN hy 0 (z.val.2 / N) fun z hz => ⟨by simpa using hz.1, trivial⟩
    · simpa using conn_period (S' := Set.Icc 0 (0 + w) ×ˢ Set.univ) hN hy 0 (-(z.val.2 / N)) fun z hz => ⟨by simpa using hz.1, trivial⟩
  let g (v : FaceVertex N N true) : ℚ := if (faceLift v).val ∈ leftOf hNp A 0 w then 1 else 0
  have hg (e : OpenDiamondEdge A) : diamondCoboundary hN hN A g e = diamondSeamCrossX e.val := by
    have he : (region hNp A Set.univ).Adj (edgeLift e.val false) (edgeLift e.val true) :=
      ⟨edgeLift_adj _, by rw [edgeLift_index]; exact e.2, trivial, trivial⟩
    have hf := h.leftOf_iff hw ⟨trivial, (edgeLift e.val false).2, (edgeLift e.val true).2, he.reachable⟩
    rw [diamondCoboundary_apply, ← edgeLift_projects hN hN hNp hNp, ← edgeLift_projects hN hN hNp hNp]
    have h₁ (b) : (edgeLift e.val b).val.1 = if b = checker e.val then (e.val.1.val : ℤ) - 1 else e.val.1.val := by
      cases b <;> cases hc : checker e.val <;> simp [edgeLift, edgeLiftRaw, hc]
    have h₂ := e.val.1.isLt
    have g₀ (z : RotatedVertex) (hz : z.val.1 = 0) : g (proj hN hNp z) = 1 :=
      ite_eq_left ((hL z hz.ge (by omega)).2 (.inl hz.le))
    have g₁ (z : RotatedVertex) (hz : z.val.1 = -1) : g (proj hN hNp z) = 0 := by
      refine ite_eq_right fun hz' => absurd (h.lt hw hz') (not_lt.2 ?_)
      change _ ≤ ((periodicCoordinate hNp z.val.1).val : ℤ)
      rw [periodicCoordinate_val, hz, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    unfold diamondSeamCrossX
    split_ifs with hx hc
    · rw [g₀ (edgeLift e.val false) (by rw [h₁, hc]; simpa using hx), g₁ (edgeLift e.val true) (by rw [h₁, hc]; simp [hx])]; ring
    · rw [g₁ (edgeLift e.val false) (by rw [h₁, Bool.eq_false_iff.2 hc]; simp [hx]),
        g₀ (edgeLift e.val true) (by rw [h₁, Bool.eq_false_iff.2 hc]; simpa using hx)]; ring
    · have h₃ (b) : 0 ≤ (edgeLift e.val b).val.1 ∧ (edgeLift e.val b).val.1 < N := by rw [h₁]; split_ifs <;> omega
      exact sub_eq_zero.2 (if_congr ((hL _ (h₃ true).1 (h₃ true).2).trans (hf.symm.trans (hL _ (h₃ false).1 (h₃ false).2).symm)) rfl rfl)
  have he := diamondBoundary_pairing hN hN A g f.val
  rw [f.property] at he
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, hg] at he
  rw [← diamondWindingX_mul_period hN hN A f, show diamondWindingX A f.val = 0 from he.symm, mul_zero]

/-- Connections on the torus lift to the covering plane. -/
theorem exists_lift {u : RotatedVertex} {b : FaceVertex N N true}
    (h : (diamondOpenGraph hN hN true A).Reachable (proj hN hNp u) b) :
    ∃ v : RotatedVertex, proj hN hNp v = b ∧ conn hNp A Set.univ u v := by
  obtain ⟨p⟩ := h
  generalize ha : proj hN hNp u = a at p
  induction p generalizing u with
  | nil => exact ⟨u, ha, conn_refl A trivial u.2⟩
  | cons h _ ih =>
    subst ha
    obtain ⟨v, hv, h⟩ := lift_adj hN h
    obtain ⟨w, hw, h'⟩ := ih hv
    exact ⟨w, hw, conn_trans ⟨trivial, u.2, v.2, h.reachable⟩ h'⟩

theorem walk_step {u v : RotatedVertex} (h : (region hNp A Set.univ).Adj u v) {w : FaceVertex N N true}
    (p : IndexedWalk hN hN A (proj hN hNp v) w) :
    ∃ p' : IndexedWalk hN hN A (proj hN hNp u) w, p'.winding = v.val.2 / N - u.val.2 / N + p.winding := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hNp
  have hN2 : (N : ℤ) ≠ 1 := by obtain ⟨k, hk⟩ := hN; omega
  have hdiv (z : ℤ) : (z - 1) / N - z / N = if z % N = 0 then -1 else 0 := by
    have h := Int.emod_add_mul_ediv z N
    have h₁ := Int.emod_nonneg z hN0.ne'
    have h₂ := Int.emod_lt_of_pos z hN0
    split_ifs with h₀
    · rw [((Int.ediv_emod_unique hN0 (r := N - 1) (q := z / N - 1)).2 ⟨by rw [h₀] at h; linarith, by omega, by omega⟩).1]; ring
    · rw [((Int.ediv_emod_unique hN0 (r := z % N - 1) (q := z / N)).2 ⟨by linarith, by omega, by omega⟩).1]; ring
  have hne (z : ℤ) (h : z % N = (z + 1) % N) : False := by
    have := (Int.ModEq.dvd h).trans (by simp : z + 1 - z ∣ 1)
    exact hN2 (Int.eq_one_of_dvd_one hN0.le this)
  have hy := (abs_eq (zero_le_one' ℤ)).1 h.1.2
  have he := liftedFaceEndpoints_eq hN hN hNp hNp u v h.1
  let e : OpenDiamondEdge A := ⟨_, h.2.1⟩
  have h₀ : (e.val.2.val : ℤ) = max u.val.2 v.val.2 % N := periodicCoordinate_val hNp _
  have h₁ (z : RotatedVertex) (hz : proj hN hNp z = faceEndpoint hN hN true e.val false) : z.val.2 % N = max u.val.2 v.val.2 % N := by
    rw [← h₀, ← periodicCoordinate_val hNp, ← faceEndpoint_false_y hN hN]
    exact congrArg (fun z : FaceVertex N N true => (z.val.2.val : ℤ)) hz
  revert p
  rcases Sym2.eq_iff.1 he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h₂ := h₁ u hu
    rcases hy with hy | hy
    · have hy : v.val.2 = u.val.2 - 1 := by omega
      rw [show proj hN hNp u = _ from hu, show proj hN hNp v = _ from hv]
      intro p
      refine ⟨.forward e p, ?_⟩
      rw [IndexedWalk.winding, hy, hdiv, h₂, ← h₀]
      simp
    · exact (hne u.val.2 (by rw [h₂]; congr 1; omega)).elim
  · have h₂ := h₁ v hv
    rcases hy with hy | hy
    · exact (hne v.val.2 (by rw [h₂]; congr 1; omega)).elim
    · have hy : u.val.2 = v.val.2 - 1 := by omega
      rw [show proj hN hNp u = _ from hu, show proj hN hNp v = _ from hv]
      intro p
      refine ⟨.backward e p, ?_⟩
      rw [IndexedWalk.winding, hy, ← neg_sub (_ / _), hdiv, h₂, ← h₀]
      simp

/-- The projection of a path in the covering plane, with its number of vertical windings. -/
theorem exists_walk {u v : RotatedVertex} (h : conn hNp A Set.univ u v) :
    ∃ p : IndexedWalk hN hN A (proj hN hNp u) (proj hN hNp v), p.winding = v.val.2 / N - u.val.2 / N := by
  obtain ⟨-, hu, hv, ⟨p⟩⟩ := h
  change (region hNp A Set.univ).Walk u v at p
  clear hu hv
  induction p with
  | nil => exact ⟨.nil _, by simp [IndexedWalk.winding]⟩
  | cons h _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨p', hp'⟩ := walk_step hN h p
    exact ⟨p', by rw [hp', hp]; ring⟩

/-- A cluster containing a path which closes up after one vertical period is bordered by a loop of winding one. -/
theorem exists_loop (hX : ∀ f : diamondCycleSpace hN hN A, diamondHorizontalDisplacement A f.val = 0) (x : ℤ) (hx : Even x)
    (h : conn hNp A Set.univ (x, 0) (x, N)) : ∃ l : Loop hN hN (rcSmoothing A),
      loopPrimalCluster hN hN A l = (diamondOpenGraph hN hN true A).connectedComponentMk (proj hN hNp ⟨(x, 0), by simpa using hx⟩) ∧
      loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩ l = 1 := by
  classical
  have hx' : Even (x + N) := hx.add (by exact_mod_cast hN)
  obtain ⟨p, hp⟩ := exists_walk (u := ⟨(x, 0), by simpa using hx⟩) (v := ⟨(x, N), hx'⟩) hN h
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hNp.ne'
  rw [Int.ediv_self hN0, Int.zero_ediv] at hp
  have he : proj hN hNp ⟨(x, N), hx'⟩ = proj hN hNp ⟨(x, 0), by simpa using hx⟩ :=
    (proj_congr hN hNp).2 ⟨rfl, by simp [Int.ModEq]⟩
  let c := (diamondOpenGraph hN hN true A).connectedComponentMk (proj hN hNp ⟨(x, 0), by simpa using hx⟩)
  let v := loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩
  obtain ⟨f, hs, hint, hf⟩ : ∃ f : diamondCycleSpace hN hN A, SupportedOnDiamondCluster hN hN A c f ∧
      (∀ e, ∃ z : ℤ, f.val e = z) ∧ diamondWindingY A f.val = 1 := by
    generalize proj hN hNp ⟨(x, N), hx'⟩ = b at p he
    subst he
    exact ⟨⟨p.chain, by rw [diamondCycleSpace, LinearMap.mem_ker, p.boundary_chain, sub_self]⟩, p.chain_supported, p.chain_integral,
      by rw [p.winding_chain, hp]; simp⟩
  obtain ⟨a, ha⟩ := exists_integral_loop_expansion_supported hN hN A c f
    (mem_boundary_of_horizontal_displacement_zero hN hN hNp hNp A hX f) hs hint
  have h₁ := windingY_eq_sum_of_loop_expansion hN hN hNp ⟨0, hNp⟩ A c f a ha
  have h₂ := sum_vertical_winding_at_cluster_zero hN hN ⟨0, hNp⟩ A c
  obtain ⟨l, hl, hl'⟩ : ∃ l ∈ univ.filter fun l => loopPrimalCluster hN hN A l = c, 0 < v l := by
    by_contra! h₃
    have h₄ := (sum_eq_zero_iff_of_nonpos h₃).1 h₂
    rw [sum_eq_zero fun l hl => by rw [show loopVertical _ _ _ _ l = 0 from h₄ l hl, mul_zero]] at h₁
    norm_num [hf] at h₁
  have hl := (mem_filter.1 hl).2
  obtain ⟨z, hz⟩ := incident_vertical_winding_divides_integral_cycle hN hN ⟨0, hNp⟩ ⟨0, hNp⟩ A l hl'.ne' f (hl ▸ hs) hint
  rw [hf] at hz
  exact ⟨l, hl, Int.eq_one_of_dvd_one hl'.le ⟨z, by exact_mod_cast hz⟩⟩

/-- Periodic chains separated by blocked strips produce loops of winding one. -/
theorem exists_loops {r : ℕ} {W w c : ℤ} (hw : 0 < w) (hwc : w < c) (hcW : c ≤ W) (hNW : (N : ℤ) = r * W) (hW : Even W) (hc : Even c)
    (hB : ∀ s < r, Blocked hNp A (s * W) w) (hC : ∀ s < r, conn hNp A Set.univ (s * W + c, 0) (s * W + c, N)) :
    ∃ T : Finset (Loop hN hN (rcSmoothing A)), T.card = r ∧
      ∀ l ∈ T, loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩ l = 1 := by
  classical
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hNp
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hNW; omega
  have hs (s : ℕ) : Even (s * W + c) := (hW.mul_left _).add hc
  have hW0 : 0 < W := by nlinarith
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hWN : W ≤ N := by nlinarith
  choose l hl hl' using fun s : Fin r => exists_loop hN
    (fun f => Blocked.horizontal_zero hN (by simpa using hB 0 hr) hw (by omega) f) (s * W + c) (hs s) (hC s s.2)
  have key (s t : Fin r) (hst : s < t) (h : l s = l t) : False := by
    obtain ⟨v, hv, h'⟩ := exists_lift hN (SimpleGraph.ConnectedComponent.exact ((hl s).symm.trans ((congrArg _ h).trans (hl t))))
    obtain ⟨k, hk⟩ := ((proj_congr hN hNp).1 hv).1.symm.dvd
    have hst' : ((s : ℕ) : ℤ) + 1 ≤ (t : ℕ) := by exact_mod_cast hst
    have ht : ((t : ℕ) : ℤ) + 1 ≤ r := by exact_mod_cast t.2
    have hs0 : (0 : ℤ) ≤ (s : ℕ) := Int.natCast_nonneg _
    have e₁ := mul_le_mul_of_nonneg_right hst' hW0.le
    have e₂ := mul_le_mul_of_nonneg_right ht hW0.le
    have e₃ := mul_nonneg hs0 hW0.le
    dsimp only at hk
    rcases le_or_gt 0 k with hk0 | hk0
    · have h₁ := (hB t t.2).lt hw (((hB t t.2).leftOf_iff hw h').1 (.inl (by dsimp only; linarith)))
      nlinarith
    · have h₁ := (hB s s.2).lt hw (((hB s s.2).leftOf_iff hw h').2 (.inl (by nlinarith)))
      dsimp only at h₁
      linarith
  have hinj : Function.Injective l := fun s t h => by
    rcases lt_trichotomy s t with hst | hst | hst
    exacts [(key s t hst h).elim, hst, (key t s hst h.symm).elim]
  exact ⟨univ.image l, by rw [card_image_of_injective _ hinj, card_fin], by simpa using hl'⟩

end PottsDiscontinuity.TorusRC
