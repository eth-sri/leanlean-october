module

public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover
public import PottsDiscontinuity.TorusTopology.StripCover
public import PottsDiscontinuity.TorusRC.MeasureFacts
public import PottsDiscontinuity.TorusRC.TiltDuality
public import PottsDiscontinuity.TorusRC.Association
public import PottsDiscontinuity.TorusRC.DualPathSeparation

/-! # Crossings of squares and strips on the square torus -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.TorusRC
open Torus CorrLength TorusTopology SixVertex

variable {N : ℕ} (hN : Even N) (hNp : 0 < N) (q : Set.Ici (1 : ℝ))

/-- The cell of the torus with upper right corner `z`. -/
def cellAt (z : ℤ × ℤ) : Fin N × Fin N := (periodicCoordinate hNp z.1, periodicCoordinate hNp z.2)

theorem cellAt_congr {z w : ℤ × ℤ} :
    cellAt hNp z = cellAt hNp w ↔ z.1 ≡ w.1 [ZMOD N] ∧ z.2 ≡ w.2 [ZMOD N] := by
  simp only [cellAt, Prod.mk.injEq, Fin.ext_iff, ← Int.natCast_inj, periodicCoordinate_val]
  rfl

/-- The covering projection. -/
abbrev proj (u : RotatedVertex) : FaceVertex N N true := liftedFaceVertex hN hN hNp hNp u

theorem proj_congr {u v : RotatedVertex} :
    proj hN hNp u = proj hN hNp v ↔ u.val.1 ≡ v.val.1 [ZMOD N] ∧ u.val.2 ≡ v.val.2 [ZMOD N] :=
  Subtype.ext_iff.trans (cellAt_congr hNp)

theorem adj_proj {A : RCConfig N N} {u v : RotatedVertex} (h : rotatedLattice.Adj u v)
    (hA : A (liftedEdgeIndex hNp hNp u v) = true) :
    (diamondOpenGraph hN hN true A).Adj (proj hN hNp u) (proj hN hNp v) := by
  refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨_, hA, liftedFaceEndpoints_eq hN hN hNp hNp u v h⟩, fun he => ?_⟩
  have h₁ := (Int.natCast_dvd_natCast.2 hN.two_dvd).trans ((proj_congr hN hNp).1 he).1.dvd
  have h₂ := (abs_eq (zero_le_one' ℤ)).1 h.1
  omega

/-- Open connections in the covering plane which stay inside a region. -/
def region (A : RCConfig N N) (S : Set (ℤ × ℤ)) : SimpleGraph RotatedVertex where
  Adj u v := rotatedLattice.Adj u v ∧ A (liftedEdgeIndex hNp hNp u v) = true ∧ u.val ∈ S ∧ v.val ∈ S
  symm := ⟨fun u v h => ⟨h.1.symm, liftedEdgeIndex_comm hNp hNp u v ▸ h.2.1, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun u h => rotatedLattice.loopless.irrefl u h.1⟩

def conn (A : RCConfig N N) (S : Set (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  u ∈ S ∧ ∃ hu hv, (region hNp A S).Reachable ⟨u, hu⟩ ⟨v, hv⟩

variable {hNp}

theorem region_mono {A B : RCConfig N N} {S T : Set (ℤ × ℤ)} (hAB : A ≤ B) (hST : S ⊆ T) :
    region hNp A S ≤ region hNp B T :=
  fun _ _ h => ⟨h.1, Bool.eq_true_of_true_le (h.2.1 ▸ hAB _), hST h.2.2.1, hST h.2.2.2⟩

theorem conn_mono {A B : RCConfig N N} {S T : Set (ℤ × ℤ)} (hAB : A ≤ B) (hST : S ⊆ T) {u v : ℤ × ℤ}
    (h : conn hNp A S u v) : conn hNp B T u v :=
  ⟨hST h.1, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec.mono (region_mono hAB hST)⟩

theorem conn_mem {A : RCConfig N N} {S : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : conn hNp A S u v) : v ∈ S := by
  obtain ⟨hu, _, hv, ⟨p⟩⟩ := h
  have key {a b} (p : (region hNp A S).Walk a b) (ha : a.val ∈ S) : b.val ∈ S := by
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih h.2.2.2
  exact key p hu

theorem conn_trans {A : RCConfig N N} {S : Set (ℤ × ℤ)} {u v w : ℤ × ℤ} (h : conn hNp A S u v) (h' : conn hNp A S v w) :
    conn hNp A S u w :=
  ⟨h.1, h.2.choose, h'.2.choose_spec.choose, h.2.choose_spec.choose_spec.trans h'.2.choose_spec.choose_spec⟩

theorem conn_symm {A : RCConfig N N} {S : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : conn hNp A S u v) : conn hNp A S v u :=
  ⟨conn_mem h, h.2.choose_spec.choose, h.2.choose, h.2.choose_spec.choose_spec.symm⟩

theorem isUpperSet_conn (S : Set (ℤ × ℤ)) (u v : ℤ × ℤ) : IsUpperSet {A : RCConfig N N | conn hNp A S u v} :=
  fun _ _ hAB h => conn_mono hAB le_rfl h

theorem conn_chain {A : RCConfig N N} {S : Set (ℤ × ℤ)} (z : ℕ → ℤ × ℤ) (k : ℕ) (h₀ : z 0 ∈ S) (h₁ : Even ((z 0).1 + (z 0).2))
    (h : ∀ l < k, conn hNp A S (z l) (z (l + 1))) : conn hNp A S (z 0) (z k) := by
  induction k with
  | zero => exact ⟨h₀, h₁, h₁, .rfl⟩
  | succ k ih => exact conn_trans (ih fun l hl => h l (by omega)) (h k k.lt_succ_self)

theorem conn_refl (A : RCConfig N N) {S : Set (ℤ × ℤ)} {u : ℤ × ℤ} (h : u ∈ S) (h' : Even (u.1 + u.2)) :
    conn hNp A S u u := ⟨h, h', h', .rfl⟩

theorem conn_step {A : RCConfig N N} {S : Set (ℤ × ℤ)} {v w : ℤ × ℤ} (h : |v.1 - w.1| = 1 ∧ |v.2 - w.2| = 1)
    (hA : A (cellAt hNp (max v.1 w.1, max v.2 w.2)) = true) (hv : v ∈ S) (hw : w ∈ S) (u : ℤ × ℤ) :
    conn hNp A S u v ↔ conn hNp A S u w := by
  have key {v w : ℤ × ℤ} (h : |v.1 - w.1| = 1 ∧ |v.2 - w.2| = 1)
      (hA : A (cellAt hNp (max v.1 w.1, max v.2 w.2)) = true) (hw : w ∈ S) (hu : conn hNp A S u v) : conn hNp A S u w := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
    refine ⟨h₁, h₂, ?_, h₄.trans (SimpleGraph.Adj.reachable ⟨h, hA, conn_mem ⟨h₁, h₂, h₃, h₄⟩, hw⟩)⟩
    simp only [abs_eq (zero_le_one' ℤ), Int.even_iff] at h h₃ ⊢
    omega
  exact ⟨key h hA hw, key (by simpa [abs_sub_comm] using h) (by simpa [max_comm] using hA) hv⟩

variable (hNp)

/-- A symmetry of the covering lattice which descends to the torus, by its action on sites and on cells. -/
structure TorusSymm (N : ℕ) where
  site : ℤ × ℤ → ℤ × ℤ
  cell : ℤ × ℤ → ℤ × ℤ
  even z : Even (z.1 + z.2) → Even ((site z).1 + (site z).2)
  adj u v : |u.1 - v.1| = 1 → |u.2 - v.2| = 1 → |(site u).1 - (site v).1| = 1 ∧ |(site u).2 - (site v).2| = 1 ∧
    (max (site u).1 (site v).1, max (site u).2 (site v).2) = cell (max u.1 v.1, max u.2 v.2)
  surj z : Even (z.1 + z.2) → ∃ w, Even (w.1 + w.2) ∧ site w = z
  cell_surj : Function.Surjective cell
  site_mod z w : z.1 ≡ w.1 [ZMOD N] → z.2 ≡ w.2 [ZMOD N] →
    (site z).1 ≡ (site w).1 [ZMOD N] ∧ (site z).2 ≡ (site w).2 [ZMOD N]
  cell_mod z w : z.1 ≡ w.1 [ZMOD N] → z.2 ≡ w.2 [ZMOD N] →
    (cell z).1 ≡ (cell w).1 [ZMOD N] ∧ (cell z).2 ≡ (cell w).2 [ZMOD N]

namespace TorusSymm

/-- Translation by an even vector. -/
def shift (a b : ℤ) (ha : Even a) (hb : Even b) : TorusSymm N where
  site z := (z.1 + a, z.2 + b)
  cell z := (z.1 + a, z.2 + b)
  even z := by simp only [Int.even_iff] at *; omega
  adj u v h h' := by simp only [add_sub_add_right_eq_sub, h, h', max_add_add_right, true_and]
  surj z h := ⟨(z.1 - a, z.2 - b), by simp only [Int.even_iff] at *; omega, by simp⟩
  cell_surj z := ⟨(z.1 - a, z.2 - b), by simp⟩
  site_mod z w h h' := ⟨h.add_right a, h'.add_right b⟩
  cell_mod z w h h' := ⟨h.add_right a, h'.add_right b⟩

/-- Reflection in the horizontal line at height `t / 2`. -/
def refl (t : ℤ) (ht : Even t) : TorusSymm N where
  site z := (z.1, t - z.2)
  cell z := (z.1, t + 1 - z.2)
  even z := by simp only [Int.even_iff] at *; omega
  adj u v h h' := by
    simp only [abs_eq (zero_le_one' ℤ), Prod.mk.injEq] at *
    refine ⟨h, ?_, trivial, ?_⟩ <;> omega
  surj z h := ⟨(z.1, t - z.2), by simp only [Int.even_iff] at *; omega, by simp⟩
  cell_surj z := ⟨(z.1, t + 1 - z.2), by simp⟩
  site_mod z w h h' := ⟨h, h'.sub_left t⟩
  cell_mod z w h h' := ⟨h, h'.sub_left (t + 1)⟩

/-- Exchange of the two coordinates. -/
def swap : TorusSymm N where
  site := Prod.swap
  cell := Prod.swap
  even z h := by simpa [add_comm] using h
  adj u v h h' := ⟨h', h, rfl⟩
  surj z h := ⟨z.swap, by simpa [add_comm] using h, rfl⟩
  cell_surj := Prod.swap_surjective
  site_mod z w h h' := ⟨h', h⟩
  cell_mod z w h h' := ⟨h', h⟩

variable (T : TorusSymm N)

/-- The action on configurations. -/
def act (A : RCConfig N N) : RCConfig N N := fun e => A (cellAt hNp (T.cell (e.1.val, e.2.val)))

theorem act_cellAt (A : RCConfig N N) (z : ℤ × ℤ) : T.act hNp A (cellAt hNp z) = A (cellAt hNp (T.cell z)) := by
  refine congrArg A ((cellAt_congr hNp).2 (T.cell_mod _ _ ?_ ?_)) <;>
    simp only [cellAt, periodicCoordinate_val] <;> exact Int.mod_modEq _ _

variable {hNp}

theorem conn_act {A : RCConfig N N} {S S' : Set (ℤ × ℤ)} {u v u' v' : ℤ × ℤ} (h : conn hNp (T.act hNp A) S u v)
    (hS : ∀ z ∈ S, T.site z ∈ S') (hu : T.site u = u') (hv : T.site v = v') : conn hNp A S' u' v' := by
  subst hu hv
  obtain ⟨hu, hu', hv', h⟩ := h
  let f : region hNp (T.act hNp A) S →g region hNp A S' := ⟨fun z => ⟨T.site z.val, T.even _ z.2⟩, fun {a b} h => ?_⟩
  · exact ⟨hS _ hu, T.even _ hu', T.even _ hv', h.map f⟩
  obtain ⟨h₁, h₂, h₃⟩ := T.adj _ _ h.1.1 h.1.2
  refine ⟨⟨h₁, h₂⟩, ?_, hS _ h.2.2.1, hS _ h.2.2.2⟩
  have h' := h.2.1
  change T.act hNp A (cellAt hNp (_, _)) = true at h'
  rwa [act_cellAt, ← h₃] at h'

variable (hNp)

theorem act_bijective : Function.Bijective (T.act hNp) := by
  refine Finite.injective_iff_bijective.1 fun A B h => funext fun e => ?_
  obtain ⟨z, hz⟩ := T.cell_surj (e.1.val, e.2.val)
  have h' := congrFun h (cellAt hNp z)
  rwa [act_cellAt, act_cellAt, hz, cellAt, periodicCoordinate_nat, periodicCoordinate_nat] at h'

theorem clusterCount_le_act (A : RCConfig N N) : clusterCount hN hN true A ≤ clusterCount hN hN true (T.act hNp A) := by
  let s (u : RotatedVertex) : RotatedVertex := ⟨T.site u.val, T.even _ u.2⟩
  let p := proj hN hNp
  have hp (u : RotatedVertex) : p (s (faceLift (p u))) = p (s u) := by
    refine (proj_congr hN hNp).2 (T.site_mod _ _ ?_ ?_) <;>
      simp only [faceLift, p, liftedFaceVertex, periodicCoordinate_val] <;> exact Int.mod_modEq _ _
  let f : diamondOpenGraph hN hN true (T.act hNp A) →g diamondOpenGraph hN hN true A := ⟨fun v => p (s (faceLift v)), fun {a b} h => ?_⟩
  · refine Nat.card_le_card_of_surjective (SimpleGraph.ConnectedComponent.map f) fun c => c.ind fun v => ?_
    obtain ⟨w, hw, hw'⟩ := T.surj _ (faceLift v).2
    refine ⟨(diamondOpenGraph hN hN true _).connectedComponentMk (p ⟨w, hw⟩), congrArg _ ((hp ⟨w, hw⟩).trans ?_)⟩
    exact (congrArg p (Subtype.ext hw')).trans (faceLift_projects hN hN hNp hNp v)
  · obtain ⟨⟨e, he, h⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    have h₀ := edgeLift_adj e
    obtain ⟨h₁, h₂, h₃⟩ := T.adj _ _ h₀.1 h₀.2
    have h₄ : (diamondOpenGraph hN hN true A).Adj (p (s (edgeLift e false))) (p (s (edgeLift e true))) := by
      refine adj_proj hN hNp ⟨h₁, h₂⟩ ?_
      change A (cellAt hNp (_, _)) = true
      rw [h₃]
      exact (T.act_cellAt hNp A _).symm.trans ((congrArg _ (edgeLift_index hNp hNp e)).trans he)
    rw [← hp (edgeLift e false), ← hp (edgeLift e true), show p (edgeLift e false) = _ from edgeLift_projects hN hN hNp hNp e false,
      show p (edgeLift e true) = _ from edgeLift_projects hN hN hNp hNp e true] at h₄
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₄, h₄.symm]

theorem cell_bijective : Function.Bijective fun e : Fin N × Fin N => cellAt hNp (T.cell (e.1.val, e.2.val)) := by
  refine Finite.surjective_iff_bijective.1 fun e => ?_
  obtain ⟨z, hz⟩ := T.cell_surj (e.1.val, e.2.val)
  refine ⟨cellAt hNp z, ((cellAt_congr hNp).2 (T.cell_mod _ z ?_ ?_)).trans ?_⟩
  · simp only [cellAt, periodicCoordinate_val]; exact Int.mod_modEq _ _
  · simp only [cellAt, periodicCoordinate_val]; exact Int.mod_modEq _ _
  · rw [hz, cellAt, periodicCoordinate_nat, periodicCoordinate_nat]

theorem torusRCWeight_act (A : RCConfig N N) : torusRCWeight hN hN q (T.act hNp A) = torusRCWeight hN hN q A := by
  let e := Equiv.ofBijective _ (T.cell_bijective hNp)
  have ho (A : RCConfig N N) (b) : (univ.filter fun v => T.act hNp A v = b).card = (univ.filter fun v => A v = b).card :=
    card_equiv e fun v => by simp only [mem_filter, mem_univ, true_and]; rfl
  have hp := criticalParameter_pos q
  have hp' := criticalParameter_lt_one q
  have h (A : RCConfig N N) (_ : A ∈ univ) : torusRCWeight hN hN q A ≤ torusRCWeight hN hN q (T.act hNp A) := by
    unfold torusRCWeight openCount closedCount
    rw [ho, ho]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q.2 (T.clusterCount_le_act hN hNp A))
      (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.2 hp'.le) _))
  exact ((sum_eq_sum_iff_of_le h).1 ((T.act_bijective hNp).sum_comp (torusRCWeight hN hN q)).symm A (mem_univ _)).symm

theorem torusRCProbability_act (E : Set (RCConfig N N)) :
    torusRCProbability hN hN q {A | T.act hNp A ∈ E} = torusRCProbability hN hN q E := by
  rw [torusRCProbability_eq_sum, torusRCProbability_eq_sum]
  refine (sum_congr rfl fun A _ => ?_).trans ((T.act_bijective hNp).sum_comp _)
  by_cases h : T.act hNp A ∈ E <;> simp [Set.indicator, h, torusRCMass, torusRCWeight_act]

end TorusSymm

/-- The four functions theorem for the torus law; it contains positive association and the comparison of
boundary conditions. -/
theorem four_events {X Y V W : Set (RCConfig N N)} (h : ∀ A ∈ X, ∀ B ∈ Y, A ⊓ B ∈ V ∧ A ⊔ B ∈ W) :
    torusRCProbability hN hN q X * torusRCProbability hN hN q Y ≤
      torusRCProbability hN hN q V * torusRCProbability hN hN q W := by
  have hm A := (torusRCMass_pos hN hN q A).le
  have hi (E : Set (RCConfig N N)) : 0 ≤ E.indicator (torusRCMass hN hN q) := Set.indicator_nonneg fun A _ => hm A
  simp only [torusRCProbability_eq_sum]
  refine four_functions_theorem_univ _ _ _ _ (hi X) (hi Y) (hi V) (hi W) fun A B => ?_
  by_cases hA : A ∈ X
  · by_cases hB : B ∈ Y
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB, Set.indicator_of_mem (h A hA B hB).1,
        Set.indicator_of_mem (h A hA B hB).2]
      exact torusRCMass_lattice_condition hN hN q A B
    · rw [Set.indicator_of_notMem hB, mul_zero]
      exact mul_nonneg (hi V _) (hi W _)
  · rw [Set.indicator_of_notMem hA, zero_mul]
    exact mul_nonneg (hi V _) (hi W _)

/-- Increasing events which are likely when everything outside `S i` is closed can be added to any event which
is stable under openings in the sets `S i`. -/
theorem probability_mul_prod_le {ι : Type*} (s : Finset ι) (S : ι → Set (Fin N × Fin N)) (F : ι → Set (RCConfig N N))
    (hF : ∀ i, IsUpperSet (F i)) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbF : ∀ i, b i * torusRCProbability hN hN q {A | ∀ e ∉ S i, A e = false} ≤
      torusRCProbability hN hN q (F i ∩ {A | ∀ e ∉ S i, A e = false}))
    (B : Set (RCConfig N N)) (hB : ∀ i ∈ s, ∀ A ∈ B, ∀ A', A ≤ A' → (∀ e ∉ S i, A' e = A e) → A' ∈ B) :
    torusRCProbability hN hN q B * ∏ i ∈ s, b i ≤ torusRCProbability hN hN q {A | A ∈ B ∧ ∀ i ∈ s, A ∈ F i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₀ : 0 < torusRCProbability hN hN q {A | ∀ e ∉ S i, A e = false} :=
      (torusRCProbability_pos_iff hN hN q _).2 ⟨fun _ => false, fun _ _ => rfl⟩
    have h₁ := ih fun i hi => hB i (mem_insert_of_mem hi)
    have h₂ := four_events hN q (X := F i ∩ {A | ∀ e ∉ S i, A e = false}) (Y := {A | A ∈ B ∧ ∀ i ∈ s, A ∈ F i})
      (V := {A | ∀ e ∉ S i, A e = false}) (W := {A | A ∈ B ∧ ∀ j ∈ insert i s, A ∈ F j}) fun A hA A' hA' =>
        ⟨fun e he => by simp [hA.2 e he], hB i (mem_insert_self i s) A' hA'.1 _ le_sup_right fun e he => by simp [hA.2 e he],
          forall_mem_insert _ _ _ |>.2 ⟨hF i le_sup_left hA.1, fun j hj => hF j le_sup_right (hA'.2 j hj)⟩⟩
    rw [prod_insert hi]
    refine le_of_mul_le_mul_left ?_ h₀
    refine le_trans ?_ h₂
    refine le_trans ?_ (mul_le_mul (hbF i) h₁ (mul_nonneg (torusRCProbability_nonneg ..) (prod_nonneg fun _ _ => hb _))
      (torusRCProbability_nonneg ..))
    exact le_of_eq (by ring)

/-- A function on the sites of a square which is constant across one diagonal of each cell cannot separate
both pairs of opposite sides. -/
theorem square_dichotomy (h : ℕ → ℕ → ℤ) {n : ℕ} (hn : Odd n)
    (hc : ∀ x < n, ∀ y < n, h (x + 1) (y + 1) = h x y ∨ h x (y + 1) = h (x + 1) y)
    (hb : ∀ x ≤ n, Even x → h x 0 = 1) (ht : ∀ x ≤ n, Odd x → h x n = 0)
    (hl : ∀ y ≤ n, Odd y → h 0 y = 1) (hr : ∀ y ≤ n, Even y → h n y = 0) : False := by
  let V (x y : ℕ) : ℤ := -(-1) ^ (x + y) * (h x y * h (x + 1) y)
  let W (x y : ℕ) : ℤ := (-1) ^ (x + y) * (h x y * h x (y + 1))
  let U (x : ℕ) : ℤ := if Odd x then h x 0 else 0
  let Y (y : ℕ) : ℤ := if Even y then h 0 y else 0
  have h₁ : ∑ x ∈ range n, ∑ y ∈ range n, ((V x (y + 1) - V x y) + (W (x + 1) y - W x y)) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have := hc x (mem_range.1 hx) y (mem_range.1 hy)
    have e : V x (y + 1) - V x y + (W (x + 1) y - W x y) =
      (-1) ^ (x + y) * ((h (x + 1) (y + 1) - h x y) * (h x (y + 1) - h (x + 1) y)) := by simp only [V, W]; ring
    rcases this with h | h <;> rw [e, h] <;> ring
  simp only [sum_add_distrib] at h₁
  rw [sum_comm (f := fun x y => W (x + 1) y - W x y)] at h₁
  rw [sum_congr rfl (g := fun x => U (x + 1) - U x), sum_congr (s₁ := range n) (f := fun y => ∑ x ∈ range n, _) rfl
    (g := fun y => Y (y + 1) - Y y), sum_range_sub, sum_range_sub] at h₁
  · simp [U, Y, hn, Nat.not_even_iff_odd.2 hn, hr 0 (Nat.zero_le _), hb 0 (Nat.zero_le _)] at h₁
  · intro y hy
    rw [sum_range_sub (fun x => W x y)]
    have hy := mem_range.1 hy
    rcases Nat.even_or_odd y with h | h
    · simp [W, Y, h, hr y hy.le, hl (y + 1) hy, h.neg_one_pow, parity_simps]
    · simp [W, Y, Nat.not_even_iff_odd.2 h, hr (y + 1) hy, hl y hy.le h, h.neg_one_pow, parity_simps]
  · intro x hx
    rw [sum_range_sub]
    have hx := mem_range.1 hx
    rcases Nat.even_or_odd x with h | h
    · simp [V, U, Nat.not_odd_iff_even.2 h, hb x hx.le h, ht (x + 1) hx, h.neg_one_pow, parity_simps]
    · simp [V, U, h, hb (x + 1) hx, ht x hx.le, h.neg_one_pow, parity_simps]

/-- Vertical crossing of the square `[0, n]²`. -/
def squareCrossing (n : ℕ) : Set (RCConfig N N) :=
  {A | ∃ i j : ℤ, conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (i, 0) (j, n)}

theorem translatedDual_cellAt (A : RCConfig N N) (x y : ℤ) :
    translatedDualConfig A (cellAt hNp (x + 1, y)) = !A (cellAt hNp (x, y)) := by
  rw [← translatedDualConfig_apply_nxt]
  exact congrArg _ (Prod.ext (periodicCoordinate_add_one hNp x) rfl)

theorem squareCrossing_or_dual {n : ℕ} (hn : Odd n) (A : RCConfig N N) : A ∈ squareCrossing hNp n ∨
    ∃ y y', conn hNp (translatedDualConfig A) (Set.Icc 1 (n + 1 : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (1, y) (n + 1, y') := by
  classical
  by_contra! hA
  let h (x y : ℕ) : ℤ := if Even (x + y) then if ∃ i, conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (i, 0) (x, y) then 1 else 0
    else if ∃ z, conn hNp (translatedDualConfig A) (Set.Icc 1 (n + 1 : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (1, z) (x + 1, y) then 1 else 0
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  refine square_dichotomy h hn (fun x hx y hy => ?_) (fun x hx h' => ?_) (fun x hx h' => ?_) (fun y hy h' => ?_) fun y hy h' => ?_
  · have hx' : (x : ℤ) + 1 ≤ n := by exact_mod_cast hx
    have hy' : (y : ℤ) + 1 ≤ n := by exact_mod_cast hy
    have hd := translatedDual_cellAt hNp A (x + 1) (y + 1)
    have m₁ (z : ℤ) : max (z + 1) z = z + 1 := by omega
    have m₂ (z : ℤ) : max z (z + 1) = z + 1 := by omega
    rcases hs : A (cellAt hNp (x + 1, y + 1)) with _ | _ <;> rw [hs] at hd <;> rcases Nat.even_or_odd (x + y) with he | he
    · refine .inr ?_
      simp only [h, show ¬Even (x + (y + 1)) by grind, show ¬Even (x + 1 + y) by grind, ite_false]
      refine if_congr (exists_congr fun z => conn_step ?_ ?_ ?_ ?_ _) rfl rfl <;> push_cast <;>
        simp [m₁, m₂, hd] <;> omega
    · refine .inl ?_
      simp only [h, show ¬Even (x + 1 + (y + 1)) by grind, show ¬Even (x + y) by grind, ite_false]
      refine if_congr (exists_congr fun z => conn_step ?_ ?_ ?_ ?_ _) rfl rfl <;> push_cast <;>
        simp [m₁, m₂, hd] <;> omega
    · refine .inl ?_
      simp only [h, show Even (x + 1 + (y + 1)) by grind, he, ite_true]
      refine if_congr (exists_congr fun z => conn_step ?_ ?_ ?_ ?_ _) rfl rfl <;> push_cast <;>
        simp [m₁, m₂, hs] <;> omega
    · refine .inr ?_
      simp only [h, show Even (x + (y + 1)) by grind, show Even (x + 1 + y) by grind, ite_true]
      refine if_congr (exists_congr fun z => conn_step ?_ ?_ ?_ ?_ _) rfl rfl <;> push_cast <;>
        simp [m₁, m₂, hs] <;> omega
  · simp only [h, add_zero, h', ite_true]
    exact ite_eq_left ⟨x, conn_refl A ⟨⟨by omega, by omega⟩, by simp⟩ (by simpa using h')⟩
  · simp only [h, h'.add_odd hn, ite_true]
    exact ite_eq_right fun ⟨i, hi⟩ => hA.1 ⟨i, x, hi⟩
  · simp only [h, zero_add, Nat.not_even_iff_odd.2 h', ite_false]
    exact ite_eq_left ⟨y, conn_refl _ ⟨by simp, by simpa using hy⟩ (by simp only [Int.even_iff]; grind)⟩
  · simp only [h, Nat.not_even_iff_odd.2 (hn.add_even h'), ite_false]
    exact ite_eq_right fun ⟨z, hz⟩ => hA.2 z y hz

theorem squareCrossing_probability {n : ℕ} (hn : Odd n) :
    1 / (1 + q.val ^ 2) ≤ torusRCProbability hN hN q (squareCrossing hNp n) := by
  let H : Set (RCConfig N N) :=
    {A | ∃ y y', conn hNp A (Set.Icc 1 (n + 1 : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (1, y) (n + 1, y')}
  let σ : TorusSymm N := .refl (n + 1) (by exact_mod_cast hn.add_one)
  have h₁ : torusRCProbability hN hN q H ≤ torusRCProbability hN hN q (squareCrossing hNp n) := by
    rw [← TorusSymm.torusRCProbability_act hN hNp q .swap, ← TorusSymm.torusRCProbability_act hN hNp q σ]
    refine torusRCProbability_mono hN hN q fun A ⟨y, y', h⟩ => ⟨y', y, conn_symm (σ.conn_act (TorusSymm.conn_act _ h
      (S' := Set.Icc 0 (n : ℤ) ×ˢ Set.Icc 1 (n + 1 : ℤ)) (fun z hz => ⟨hz.2, hz.1⟩) rfl rfl) (fun z hz => ⟨hz.1, ?_⟩) ?_ ?_)⟩
    · have := hz.2
      simp only [σ, TorusSymm.refl, Set.mem_Icc] at this ⊢
      omega
    all_goals simp [σ, TorusSymm.refl, TorusSymm.swap]
  have h₂ := torusRCProbability_translatedDual_lower hN hN q H
  have h₃ : 1 ≤ torusRCProbability hN hN q (squareCrossing hNp n) +
      torusRCProbability hN hN q (translatedDualConfig ⁻¹' H) := by
    rw [← torusRCProbability_univ hN hN q]
    exact (torusRCProbability_mono hN hN q fun A _ => squareCrossing_or_dual hNp hn A).trans (MeasureTheory.measureReal_union_le _ _)
  have hq : 0 < q.val ^ 2 := pow_pos (zero_lt_one.trans_le q.2) _
  rw [div_le_iff₀ hq] at h₂
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- One of the blocks of even height `2 n` is crossed at a prescribed abscissa. -/
theorem exists_block {n : ℕ} (hn : Odd n) : ∃ i : ℤ, Even i ∧ 0 ≤ i ∧ i ≤ n ∧ (1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2 ≤
    torusRCProbability hN hN q {A | conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.univ) (i, 0) (i, 2 * n)} := by
  let I := Icc (0 : ℤ) n
  let E (p : ℤ × ℤ) : Set (RCConfig N N) := {A | conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.Icc 0 (n : ℤ)) (p.1, 0) (p.2, n)}
  obtain ⟨⟨i, j⟩, hij, h⟩ : ∃ p ∈ I ×ˢ I, 1 / ((1 + q.val ^ 2) * (n + 1) ^ 2) ≤ torusRCProbability hN hN q (E p) := by
    by_contra! h
    have h₁ : torusRCProbability hN hN q (squareCrossing hNp n) ≤ ∑ p ∈ I ×ˢ I, torusRCProbability hN hN q (E p) := by
      refine (torusRCProbability_mono hN hN q (F := ⋃ p ∈ I ×ˢ I, E p) ?_).trans
        (MeasureTheory.measureReal_biUnion_finset_le _ _)
      rintro A ⟨i, j, h⟩
      exact Set.mem_biUnion (x := (i, j)) (mem_coe.2 (mem_product.2 ⟨mem_Icc.2 h.1.1, mem_Icc.2 (conn_mem h).1⟩)) h
    have h₂ := sum_lt_sum_of_nonempty (by simp [I]) h
    rw [sum_const, card_product, Int.card_Icc, nsmul_eq_mul] at h₂
    have h₃ := squareCrossing_probability hN hNp q hn
    have : (((n : ℤ) + 1 - 0).toNat : ℝ) = n + 1 := by exact_mod_cast congrArg Nat.cast (show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega)
    push_cast at h₂
    rw [this] at h₂
    refine absurd (h₃.trans_lt (h₁.trans_lt (h₂.trans_eq ?_))) (lt_irrefl _)
    field_simp
  have h₁ := four_events hN q (X := E (i, j)) (Y := {A | (TorusSymm.refl (N := N) (2 * n) (even_two_mul _)).act hNp A ∈ E (i, j)})
    (V := Set.univ) (W := {A | conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.univ) (i, 0) (i, 2 * n)}) fun A hA B hB =>
      ⟨trivial, conn_trans (conn_mono le_sup_left (Set.prod_mono_right (Set.subset_univ _)) hA) (conn_symm (conn_mono le_sup_right
        (Set.Subset.refl _) (TorusSymm.conn_act _ hB (fun z hz => ⟨hz.1, trivial⟩) (by simp [TorusSymm.refl]) (by simp [TorusSymm.refl]; ring))))⟩
  rw [TorusSymm.torusRCProbability_act hN hNp, torusRCProbability_univ, one_mul, ← sq] at h₁
  have h₀ : (E (i, j)).Nonempty := (torusRCProbability_pos_iff hN hN q _).1 (lt_of_lt_of_le (by positivity) h)
  refine ⟨i, by simpa using h₀.some_mem.2.choose, (mem_Icc.1 (mem_product.1 hij).1).1, (mem_Icc.1 (mem_product.1 hij).1).2,
    (pow_le_pow_left₀ (by positivity) h 2).trans h₁⟩

/-- Chains of blocks in several vertical strips close up around the torus. -/
theorem exists_strip_chains {n : ℕ} (hn : Odd n) {k : ℕ} (hk : N = 2 * n * k) (r : ℕ) (a : ℕ → ℤ) (ha : ∀ s, Even (a s)) :
    ∃ i : ℤ, Even i ∧ 0 ≤ i ∧ i ≤ n ∧ ((1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2) ^ (r * k) ≤ torusRCProbability hN hN q
      {A | ∀ s < r, conn hNp A (Set.Icc (a s) (a s + n) ×ˢ Set.univ) (a s + i, 0) (a s + i, N)} := by
  obtain ⟨i, hi, hi₀, hin, h⟩ := exists_block hN hNp q hn
  refine ⟨i, hi, hi₀, hin, (pow_le_pow_left₀ (by positivity) h _).trans ?_⟩
  let T (p : ℕ × ℕ) : TorusSymm N := .shift (a p.1) (2 * (n * p.2)) (ha _) (even_two_mul _)
  have h₁ := probability_mul_prod_le hN q (range r ×ˢ range k) (fun _ => Set.univ)
    (fun p => {A | conn hNp A (Set.Icc (a p.1) (a p.1 + n) ×ˢ Set.univ) (a p.1 + i, 2 * (n * p.2)) (a p.1 + i, 2 * (n * (p.2 + 1)))})
    (fun p => isUpperSet_conn _ _ _) (fun _ => _) (fun _ => torusRCProbability_nonneg hN hN q
      {A | conn hNp A (Set.Icc 0 (n : ℤ) ×ˢ Set.univ) (i, 0) (i, 2 * n)}) (fun p => ?_) Set.univ fun _ _ _ _ _ _ _ => trivial
  · rw [torusRCProbability_univ, one_mul, prod_const, card_product, card_range, card_range] at h₁
    refine h₁.trans (torusRCProbability_mono hN hN q fun A hA s hs => ?_)
    have := conn_chain (S := Set.Icc (a s) (a s + n) ×ˢ Set.univ) (fun l : ℕ => (a s + i, 2 * ((n : ℤ) * l))) k ⟨Set.mem_Icc.2 (by constructor <;> linarith), trivial⟩
      (by simpa using (ha s).add hi) fun l hl => by
        simpa using hA.2 (s, l) (mem_product.2 ⟨mem_range.2 hs, mem_range.2 hl⟩)
    have hN' : (N : ℤ) = 2 * (n * k) := by exact_mod_cast hk.trans (mul_assoc ..)
    simpa [hN'] using this
  · simp only [Set.mem_univ, not_true_eq_false, false_imp_iff, implies_true, Set.ofPred_true, torusRCProbability_univ,
      mul_one, Set.inter_univ]
    rw [← (T p).torusRCProbability_act hN hNp]
    refine torusRCProbability_mono hN hN q fun A hA => (T p).conn_act hA (fun z hz => ⟨?_, trivial⟩) ?_ ?_
    · have := hz.1
      simp only [T, TorusSymm.shift, Set.mem_Icc] at this ⊢
      omega
    · simp [T, TorusSymm.shift, add_comm]
    · simp only [T, TorusSymm.shift, Prod.mk.injEq]
      constructor <;> ring

end PottsDiscontinuity.TorusRC
