module

public import PottsDiscontinuity.TorusRC.Eq315
public import PottsDiscontinuity.TorusExploration.Eq316

section
noncomputable section
namespace PottsDiscontinuity.TorusRC
open Torus CorrLength TorusExploration FK MeasureTheory Filter Topology Real Finset
open scoped Classical

-- Summing a potential difference around all the elementary plaquettes
-- gives the same sum round the boundary.
theorem perimeter (w h : ℕ) (f g : ℕ → ℕ → ℤ)
    (hc : ∀ i < w, ∀ j < h, f i (j+1) - f i j = g (i+1) j - g i j) :
    ∑ i ∈ range w, (f i h - f i 0) = ∑ j ∈ range h, (g w j - g 0 j) := by
  calc
    _ = ∑ i ∈ range w, ∑ j ∈ range h, (f i (j+1) - f i j) := sum_congr rfl fun i _ => (sum_range_sub (f i) _).symm
    _ = ∑ j ∈ range h, ∑ i ∈ range w, (g (i+1) j - g i j) := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => sum_congr rfl fun i hi => hc i (mem_range.mp hi) j (mem_range.mp hj)
    _ = _ := sum_congr rfl fun j _ => sum_range_sub (fun i => g i j) _

/-- The elementary Hex argument. Colour each vertex by the side reached
(left for even vertices, bottom for odd vertices). Orient each edge between
two coloured vertices from even to odd. Its circulation round each square
vanishes: two opposite vertices have identical colours. -/
theorem hex (w h : ℕ) (F : ℕ → ℕ → ℤ)
    (hor : ∀ i < w, ∀ j < h, F i j = F (i+1) (j+1) ∨ F (i+1) j = F i (j+1))
    (hl : ∀ j ≤ h, (0+j)%2 = 0 → F 0 j = 1)
    (hb : ∀ i ≤ w, (i+0)%2 ≠ 0 → F i 0 = 1)
    (hr : ∀ j ≤ h, (w+j)%2 = 0 → F w j = 0)
    (ht : ∀ i ≤ w, (i+h)%2 ≠ 0 → F i h = 0) : False := by
  let e i j z := if (i+j)%2 = 0 then F i j * z else -(F i j * z)
  have hp := perimeter w h (fun i j => e i j (F (i+1) j)) (fun i j => e i j (F i (j+1))) (by
    intro i hi j hj
    rcases hor i hi j hj with h|h <;>
      unfold e <;> split_ifs <;> first | omega | (rw [h] <;> ring))
  let p i := if (i+0)%2 = 0 then F i 0 else 0
  let d j := if (0+j)%2 = 0 then 0 else F 0 j
  have h₁ (i : ℕ) (hi : i ∈ range w) : e i h (F (i+1) h) - e i 0 (F (i+1) 0) = p (i+1) - p i := by
    have := hb i (mem_range.mp hi).le; have := hb (i+1) (mem_range.mp hi)
    have := ht i (mem_range.mp hi).le; have := ht (i+1) (mem_range.mp hi)
    unfold e p; grind
  have h₂ (j : ℕ) (hj : j ∈ range h) : e w j (F w (j+1)) - e 0 j (F 0 (j+1)) = d j - d (j+1) := by
    have := hl j (mem_range.mp hj).le; have := hl (j+1) (mem_range.mp hj)
    have := hr j (mem_range.mp hj).le; have := hr (j+1) (mem_range.mp hj)
    unfold e d; grind
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_range_sub, sum_range_sub'] at hp
  have := hl 0 (Nat.zero_le h); have := hr 0 (Nat.zero_le h); have := ht 0 (Nat.zero_le w)
  unfold p d at hp; grind

variable {N M : ℕ} {q : Set.Ici (1 : ℝ)}

def mid (R : ℕ) : RotatedVertex := ⟨(R,R), ⟨R,rfl⟩⟩
abbrev B (R : ℕ) := LiftedBoxVertex (mid R) R
abbrev G (R : ℕ) := liftedBoxGraph (mid R) R
variable {R n : ℕ}
abbrev X (z : B R) := z.val.val.1
abbrev Y (z : B R) := z.val.val.2
abbrev Conn (C : Configuration (G R)) := ActualConnected _ C
abbrev Adj (C : Configuration (G R)) := (openGraph _ C).Adj
lemma bounds (u : B R) : 0 ≤ X u ∧ X u ≤ 2 * R ∧ 0 ≤ Y u ∧ Y u ≤ 2 * R := by
  have h : |X u - R| ≤ R ∧ |Y u - R| ≤ R := u.property
  simp only [abs_le] at h; omega

def pt (R : ℕ) (x y : ℤ) (h : (x+y)%2 = 0) (hx : 0 ≤ x ∧ x ≤ 2*R)
    (hy : 0 ≤ y ∧ y ≤ 2*R) : B R :=
  ⟨⟨(x,y),Int.even_iff.mpr h⟩, by change |x-R| ≤ R ∧ |y-R| ≤ R; simp only [abs_le]; omega⟩

structure Pane (N M R : ℕ) : Prop where
  hN : Even N
  hM : Even M
  bigN : 4 ≤ N
  bigM : 4 ≤ M
  hn : 2*R < N
  hm : 2*R < M

namespace Pane
variable (W : Pane N M R)
def emb := liftedBoxProjection W.hN W.hM (by have := W.bigN; omega) (by have := W.bigM; omega)
  (mid R) R W.hn W.hm
abbrev H := fullDiamondGraph W.hN W.hM
lemma emb_le : (G R).map W.emb ≤ W.H := liftedBoxGraph_map_projection_le ..
def cfg (A : RCConfig N M) := embeddedConfigurationRestriction _ _ W.emb W.emb_le
  (torusRCConfigurationEquiv W.hN W.hM W.bigN W.bigM A)

include W in
lemma np : 0 < N := by have := W.bigN; omega
include W in
lemma mp : 0 < M := by have := W.bigM; omega
def idx (x y : ℤ) := (periodicCoordinate W.np x, periodicCoordinate W.mp y)

lemma edge (A : RCConfig N M) (u v : B R) :
    Adj (W.cfg A) u v ↔ (|X u - X v| = 1 ∧ |Y u - Y v| = 1) ∧
      A (W.idx (max (X u) (X v)) (max (Y u) (Y v))) := by
  let i := liftedEdgeIndex W.np W.mp u.val v.val
  have he (e : (G R).edgeSet) (h : e.val = s(u,v)) : e ∈ W.cfg A ↔ A i := by
    rw [cfg, mem_embeddedConfigurationRestriction, ← mem_torusRCConfigurationEquiv W.hN W.hM W.bigN W.bigM]
    apply iff_of_eq; congr 1
    apply Subtype.ext
    rw [embeddedEdgeEmbedding_coe, h]
    exact liftedFaceEndpoints_eq W.hN W.hM W.np W.mp u.val v.val
      ((G R).mem_edgeSet.mp (h ▸ e.property))
  rw [Adj, openGraph_adj]
  constructor
  · rintro ⟨e,he',h⟩
    exact ⟨(G R).mem_edgeSet.mp (h ▸ e.property), (he e h).mp he'⟩
  · rintro ⟨h,ha⟩
    exact ⟨⟨_,(G R).mem_edgeSet.mpr h⟩,(he _ rfl).mpr ha,rfl⟩

def vert (n : ℕ) (C : Configuration (G R)) : Prop :=
  ∃ u v, Even (Y u) ∧ Y v = Y u + 2*n ∧ Conn C u v

def horiz (w a n : ℕ) (C : Configuration (G R)) : Prop :=
  ∃ u v, X u = 0 ∧ X v = w ∧ a ≤ Y u ∧ Y u ≤ a + 2*n ∧ Conn C u v

def mark (C : Configuration (G R)) (p : B R → Prop) (v : B R) : ℤ :=
  if ∃ u, p u ∧ Conn C u v then 1 else 0

lemma mark_adj {C : Configuration (G R)} (p : B R → Prop) {u v} (h : Adj C u v) :
    mark C p u = mark C p v := by
  have h' : Conn C u v := h.reachable
  simp only [mark, Conn, ActualConnected]
  have he u' : (openGraph _ C).Reachable u' u ↔ (openGraph _ C).Reachable u' v :=
    ⟨fun h => h.trans h', fun h => h.trans h'.symm⟩
  simp [he]

lemma dual (A : RCConfig N M) (i j : ℤ) (h : ¬ A (W.idx i j)) :
    translatedDualConfig A (W.idx (i+1) j) := by
  simpa only [idx, periodicCoordinate_add_one, translatedDualConfig, shiftRCConfig, dualConfig,
    SixVertex.prv, SixVertex.nxt, Equiv.symm_apply_apply, Bool.not_eq_true, Bool.not_eq_true'] using h

lemma alternatives (A : RCConfig N M) (w a : ℕ) (hw : w + 1 ≤ 2*R) (ha : a + 2*n ≤ 2*R)
    (he : Even a) : horiz w a n (W.cfg A) ∨ vert n (W.cfg (translatedDualConfig A)) := by
  by_contra! hn
  obtain ⟨k,hk⟩ := he
  let U := W.cfg A
  let V := W.cfg (translatedDualConfig A)
  let P (v : B R) := X v = 0 ∧ a ≤ Y v ∧ Y v ≤ a + 2*n
  let Q (v : B R) := Y v = a
  let z (i j : ℕ) (hi : i ≤ w) (hj : j ≤ 2*n) :=
    pt R (i + ((i+j)%2)) (a + j) (by omega) (by omega) (by omega)
  let F (i j : ℕ) := if hi : i ≤ w then if hj : j ≤ 2*n then
    if (i+j)%2 = 0 then mark U P (z i j hi hj) else mark V Q (z i j hi hj)
    else 0 else 0
  apply hex w (2*n) F
  · intro i hi j hj
    let b := A (W.idx (i+1) (a+j+1))
    simp only [F, dite_eq_left, dite_eq_left, dite_eq_left, dite_eq_left]
    have dd := W.dual A (i+1) (a+j+1)
    split_ifs <;> try omega
    all_goals
      have hb : b ∨ translatedDualConfig A (W.idx (i+1+1) (a+j+1)) := or_iff_not_imp_left.mpr dd
      rcases hb with h|h
      all_goals first
        | (left; apply mark_adj; rw [edge]; dsimp [X,Y,z,pt,b] at *; simp only [abs_eq (by decide : (0:ℤ) ≤ 1)]; grind)
        | (right; apply mark_adj; rw [edge]; dsimp [X,Y,z,pt,b] at *; simp only [abs_eq (by decide : (0:ℤ) ≤ 1)]; grind)
  · intro j hj h
    simp only [F,dite_eq_left,dite_eq_left hj,h,ite_true]
    apply ite_eq_left; exact ⟨_,by dsimp [P,X,Y,z,pt]; omega,SimpleGraph.Reachable.refl _⟩
  · intro i hi h
    simp only [F,dite_eq_left hi,dite_eq_left,h,ite_false]
    apply ite_eq_left; exact ⟨_,by simp [Q,Y,z,pt],SimpleGraph.Reachable.refl _⟩
  · intro j hj h
    simp only [F,dite_eq_left le_rfl,dite_eq_left hj,h,ite_true]
    apply ite_eq_right; rintro ⟨u,⟨hu,ha,hb⟩,hC⟩
    exact hn.1 ⟨u,_,hu,by dsimp [X,z,pt]; omega,ha,hb,hC⟩
  · intro i hi h
    simp only [F,dite_eq_left hi,dite_eq_left le_rfl,h,ite_false]
    apply ite_eq_right; rintro ⟨u,hu,hC⟩
    unfold Q at hu
    exact hn.2 ⟨u,_,Int.even_iff.mpr (by omega),by simp [Y,z,pt,hu],hC⟩

end Pane

open SimpleGraph
lemma climb {α : Type*} {J : SimpleGraph α} (r : α → ℤ)
    (hs : ∀ u v, J.Adj u v → r v ≤ r u + 1) (a : ℤ) {u v}
    (w : J.Walk u v) (hu : r u ≤ a) (hv : a ≤ r v) :
    ∃ x, r x = a ∧ ∃ p : J.Walk u x, ∀ z ∈ p.support, r z ≤ a ∧ z ∈ w.support := by
  induction w with
  | nil => exact ⟨_, by omega, .nil, by simp [hu]⟩
  | @cons u y v h w ih =>
    by_cases hy : r y ≤ a
    · obtain ⟨x,hx,p,hp⟩ := ih hy hv
      refine ⟨x,hx,.cons h p, ?_⟩
      simp only [Walk.support_cons, List.mem_cons]; grind
    · exact ⟨u, by have := hs u y h; omega,.nil,by simp [hu]⟩

lemma clip {α : Type*} {J : SimpleGraph α} (r : α → ℤ)
    (hs : ∀ u v, J.Adj u v → |r u - r v| = 1) (a b : ℤ) {u v}
    (hab : a ≤ b) (hu : r u ≤ a) (hv : b ≤ r v) (h : J.Reachable u v) :
    ∃ x y, r x = a ∧ r y = b ∧ ∃ w : J.Walk x y, ∀ z ∈ w.support, a ≤ r z ∧ r z ≤ b := by
  have he u v h := abs_le.mp (hs u v h).le
  obtain ⟨y,hy,p,hp⟩ := climb r (by intro i j e; have := he i j e; omega) b h.some (by omega) hv
  obtain ⟨x,hx,q,hq⟩ := climb (fun i => -r i) (by intro i j e; have := he i j e; omega) (-a)
    p.reverse (by omega) (by omega)
  refine ⟨x,y,by omega,hy,q.reverse,?_⟩
  simp only [Walk.support_reverse, List.mem_reverse] at *
  grind

namespace Pane

lemma blocked {C : Configuration (G R)} {u v} {i j n : ℕ}
    (hu : (4*n*i:ℕ) ≤ Y u ∧ Y u ≤ (4*n*i:ℕ) + 2*n)
    (hv : (4*n*j:ℕ) ≤ Y v ∧ Y v ≤ (4*n*j:ℕ) + 2*n)
    (hne : i ≠ j) (hc : Conn C u v) : vert n C := by
  wlog h : i < j generalizing i j u v
  · exact this hv hu hne.symm hc.symm (by omega)
  have hstep := Nat.mul_le_mul_left (4*n) (show i+1 ≤ j by omega)
  rw [Nat.mul_add, mul_one] at hstep
  obtain ⟨x,y,hx,hy,p,_⟩ := clip Y
    (fun u v h => (show rotatedLattice.Adj u.val v.val from openGraph_le (G R) C h).2)
    ((4*n*i:ℕ)+2*n) ((4*n*i:ℕ)+4*n) (by omega) hu.2 (by omega) hc
  exact ⟨x,y,⟨2*n*i+n,by rw [hx]; push_cast; ring⟩,by omega,⟨p⟩⟩

lemma pack (W : Pane N M R) (A : RCConfig N M) (n k : ℕ) (hn : 2*n*k ≤ R) (hR : 0 < R)
    (ha : ¬ vert n (W.cfg A)) (hd : ¬ vert n (W.cfg (translatedDualConfig A))) :
    ∃ xy : Fin k → B R × B R,
      (∀ i, X (xy i).1 = 0 ∧ X (xy i).2 = ↑R ∧ Conn (W.cfg A) (xy i).1 (xy i).2) ∧
      ∀ i j, i ≠ j → ¬ Conn (W.cfg A) (xy i).1 (xy j).1 := by
  have hh (i : Fin k) : horiz R (4*n*i) n (W.cfg A) := by
    have := Nat.mul_le_mul_left (2*n) i.isLt
    exact (W.alternatives A R _ (by omega) (by nlinarith) ⟨2*n*i,by ring⟩).resolve_right hd
  unfold horiz at hh
  choose x y hx hy lo hi hp using hh
  refine ⟨fun i => (x i, y i),fun i => ⟨hx i,hy i,hp i⟩, fun i j h e => ha ?_⟩
  exact blocked ⟨lo i,hi i⟩ ⟨lo j,hi j⟩ (fun he => h (Fin.ext he)) e

end Pane

open FK.FiniteProbability FK.BoundaryCondition
section
variable {U : Type} [Finite U] (J : SimpleGraph U)
local instance : Fintype J.edgeSet := Fintype.ofFinite _

lemma count_mono {s t : BoundaryCondition U} (h : s.partition ≤ t.partition) (C : Configuration J) :
    componentCount J t C ≤ componentCount J s C := by
  apply Nat.card_le_card_of_surjective (Setoid.map_of_le
    (componentSetoid_mono_edges_boundary s t h C C le_rfl))
  rintro ⟨v⟩
  exact ⟨Quotient.mk _ v,rfl⟩

lemma count_loss (S : Set U) (C : Configuration J) :
    componentCount J (free ∅) C ≤ componentCount J (wired S) C + Nat.card S := by
  rw [componentCount_wired_eq_boundary_avoiding]
  let K := openGraph J C
  let A := {c : K.ConnectedComponent // ∀ x, K.connectedComponentMk x = c → x ∉ S}
  have h : Nat.card K.ConnectedComponent ≤ Nat.card A + Nat.card S := by
    rw [← Nat.card_sum]
    apply Nat.card_le_card_of_surjective
      (Sum.elim Subtype.val (fun x : S => K.connectedComponentMk x))
    intro c
    by_cases hc : ∀ x, K.connectedComponentMk x = c → x ∉ S
    · exact ⟨.inl ⟨c,hc⟩, rfl⟩
    push Not at hc
    obtain ⟨x,hx,hS⟩ := hc
    exact ⟨.inr ⟨x,hS⟩, hx⟩
  rw [componentCount, componentSetoid_free]
  exact h.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)

lemma bdy_event (θ : Parameters) (S : Set U) (ξ : BoundaryCondition U)
    (hξ : ξ.partition ≤ (wired S).partition) (E : Set (Configuration J)) :
    expectation (law J θ ξ) (E.indicator (fun _ => 1)) ≤
    θ.val ^ Nat.card S * (FK.measure J θ (free ∅) E).toReal := by
  have hb : (free ∅).partition ≤ ξ.partition := bot_le
  have hp := θ.property
  have hw (C) : FK.weight J θ ξ C ≤ FK.weight J θ (free ∅) C ∧
      FK.weight J θ (free ∅) C ≤ θ.val ^ Nat.card S * FK.weight J θ ξ C := by
    have h := (count_loss J S C).trans (Nat.add_le_add_right (count_mono J hξ C) _)
    have h1 := edgeParameter_pos θ
    have h2 := sub_pos.mpr (edgeParameter_lt_one θ)
    unfold FK.weight
    rw [mul_left_comm, mul_comm (θ.val ^ _), ← pow_add]
    exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (count_mono J hb C)) (by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp h) (by positivity)⟩
  have hZ : partitionFunction J θ (free ∅) ≤ θ.val ^ Nat.card S * partitionFunction J θ ξ := by
    unfold partitionFunction FiniteProbability.partition
    rw [mul_sum]; exact sum_le_sum fun C _ => (hw C).2
  rw [fk_measureReal_eq_expectation,expectation,expectation,mul_sum]
  apply sum_le_sum; intro C _
  by_cases hC : C ∈ E
  · simp only [Set.indicator_of_mem hC, law_apply, mul_one, ENNReal.toReal_ofReal (configurationProbability_pos ..).le]
    simp only [configurationProbability, ← mul_div_assoc] 
    rw [div_le_div_iff₀ (partitionFunction_pos ..) (partitionFunction_pos ..)]
    convert mul_le_mul (hw C).1 hZ (partitionFunction_pos ..).le (weight_pos ..).le using 1
    ring
  · simp [hC]

end

namespace Pane
variable (W : Pane N M R)
open TorusTopology

def rim (R : ℕ) : Set (B R) := {z | X z = 0 ∨ Y z = 0 ∨ X z = 2*R ∨ Y z = 2*R}

lemma shift {N : ℕ} (hp : 0 < N) {a b : ℤ} (h : periodicCoordinate hp a = periodicCoordinate hp b) (c : ℤ) :
    periodicCoordinate hp (c - b + a) = periodicCoordinate hp c := by
  have e : a % N = b % N := by simpa [periodicCoordinate_val] using congrArg (fun t => (t.val:ℤ)) h
  apply Fin.ext; apply Int.ofNat_inj.mp
  rw [periodicCoordinate_val, periodicCoordinate_val]
  have e' : Int.ModEq N a b := e
  simpa [Int.ModEq] using (e'.add_left (c-b))

lemma close : ∀ ⦃x : B R⦄, x ∉ rim R → ∀ ⦃y⦄, W.H.Adj (W.emb x) y →
    ∃ z, W.emb z = y ∧ (G R).Adj x z := by
  intro x hx y h
  have hu := bounds x
  simp only [rim,Set.mem_ofPred_eq,not_or] at hx
  obtain ⟨a,b,hab,ha,hb⟩ : ∃ a b : RotatedVertex, rotatedLattice.Adj a b ∧
      liftedFaceVertex W.hN W.hM W.np W.mp a = W.emb x ∧ liftedFaceVertex W.hN W.hM W.np W.mp b = y := by
    rw [H, fullDiamondGraph,diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨e,_,he⟩,_⟩ := h
    rcases Sym2.eq_iff.mp he with h|h
    · exact ⟨_,_,edgeLift_adj e,(edgeLift_projects ..).trans h.1.symm,(edgeLift_projects ..).trans h.2.symm⟩
    · exact ⟨_,_,(edgeLift_adj e).symm,(edgeLift_projects ..).trans h.1.symm,(edgeLift_projects ..).trans h.2.symm⟩
  have hx' : (X x + Y x)%2 = 0 := Int.even_iff.mp x.val.property
  have hp := Int.even_iff.mp a.property
  have hq := Int.even_iff.mp b.property
  change |a.val.1 - b.val.1| = 1 ∧ |a.val.2 - b.val.2| = 1 at hab
  simp only [abs_eq (by decide : (0:ℤ) ≤ 1)] at hab
  let z := pt R (b.val.1 - a.val.1 + X x) (b.val.2 - a.val.2 + Y x) (by omega) (by omega) (by omega)
  refine ⟨z, ?_, ?_⟩
  · rw [← hb]
    apply Subtype.ext; apply Prod.ext
    · exact shift W.np (congrArg (·.val.1) ha.symm) b.val.1
    · exact shift W.mp (congrArg (·.val.2) ha.symm) b.val.2
  · change |X x - X z| = 1 ∧ |Y x - Y z| = 1
    dsimp [z,X,Y,pt] at *; simp only [abs_eq (by decide : (0:ℤ) ≤ 1)]; omega

lemma card_box : Nat.card (B R) ≤ (2*R+1)^2 := by
  let f (z : B R) : Fin (2*R+1) × Fin (2*R+1) :=
    (⟨(X z).toNat, by have := bounds z; omega⟩,⟨(Y z).toNat, by have := bounds z; omega⟩)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at h
    have := bounds x; have := bounds y
    exact Subtype.ext (Subtype.ext (Prod.ext (show X x = X y by omega) (show Y x = Y y by omega)))
  simpa [pow_two] using Nat.card_le_card_of_injective f hi

lemma card_rim : Nat.card (rim R) ≤ 4*(2*R+1) := by
  let f (z : rim R) : Fin 4 × Fin (2*R+1) :=
    if X z.val = 0 then (0, ⟨(Y z.val).toNat, by have := bounds z.val; omega⟩)
    else if X z.val = 2*R then (1, ⟨(Y z.val).toNat, by have := bounds z.val; omega⟩)
    else (if Y z.val = 0 then 2 else 3, ⟨(X z.val).toNat, by have := bounds z.val; omega⟩)
  have hi : Function.Injective f := by
    intro x y h
    have hx := x.property; have hy := y.property
    have := bounds x.val; have := bounds y.val
    apply Subtype.ext
    suffices X x.val = X y.val ∧ Y x.val = Y y.val from Subtype.ext (Subtype.ext (Prod.ext this.1 this.2))
    simp only [rim, Set.mem_ofPred_eq] at hx hy
    unfold f at h
    split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega
  simpa using Nat.card_le_card_of_injective f hi

local instance {V : Type} [Finite V] (J : SimpleGraph V) : Fintype J.edgeSet := Fintype.ofFinite _
local instance {V : Type} [Finite V] (J : SimpleGraph V) (F : Configuration J) : Fintype (RemovedConfiguration J F) := Fintype.ofFinite _

lemma read (W : Pane N M R) (q : Set.Ici 1) (E : Set (Configuration (G R))) :
    torusRCProbability W.hN W.hM q {A | W.cfg A ∈ E} = expectation
      ((law W.H (torusRCBridgeParameters q) (free ∅)).map (embeddedConfigurationRestriction _ _ W.emb W.emb_le))
      (E.indicator fun _ => 1) := by
  let θ := torusRCBridgeParameters q
  let phi := embeddedConfigurationRestriction (G R) W.H W.emb W.emb_le
  rw [torusRCProbability_eq_fk_image W.hN W.hM W.bigN W.bigM]
  have hE : torusRCConfigurationEquiv W.hN W.hM W.bigN W.bigM '' {A | W.cfg A ∈ E} = phi ⁻¹' E :=
    Set.image_preimage_eq (phi ⁻¹' E) (torusRCConfigurationEquiv W.hN W.hM W.bigN W.bigM).surjective
  rw [hE,Measure.real,fk_measureReal_eq_expectation]
  have he : (phi ⁻¹' E).indicator (fun _ => (1:ℝ)) = fun x => E.indicator (fun _ => 1) (phi x) := rfl
  rw [he, expectation_map]

lemma box_upper (W : Pane N M R) (q : Set.Ici 1) (E : Set (Configuration (G R))) :
    torusRCProbability W.hN W.hM q {A | W.cfg A ∈ E} ≤ q.val^(4*(2*R+1)) *
      (FK.measure (G R) (torusRCBridgeParameters q) (free ∅) E).toReal := by
  rw [read, law_embeddedConfigurationRestriction_eq_bind_frozenMarginal, expectation_bind]
  refine (expectation_mono _ _ (fun _ => _) ?_).trans_eq (expectation_const ..)
  intro K
  have hk := isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior
    W.emb W.emb_le _ W.close (free ∅) (by simp [free]) K
  refine (bdy_event _ _ _ _ hk _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q.property card_rim) ENNReal.toReal_nonneg

def costly (W : Pane N M R) (q : Set.Ici (1:ℝ)) (n : ℕ) (t : ℝ) : Prop :=
  ∀ u v, Even (Y u) → Y v = Y u + 2*n → torusRCProbability W.hN W.hM q {A | Conn (W.cfg A) u v} < t

lemma free_lower (W : Pane N M R) (q : Set.Ici 1) (n : ℕ) (h : Even R) {t : ℝ} (ht : 0 < t) (hc : W.costly q n t) :
    liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) rotatedLatticeOrigin R
      rotatedLatticeOrigin (rotatedDiagonalSite n) ≤ t := by
  let θ := torusRCBridgeParameters q
  let u := liftedRecenter rotatedLatticeOrigin (mid R) rotatedLatticeOrigin
  let v := liftedRecenter rotatedLatticeOrigin (mid R) (rotatedDiagonalSite n)
  let E := liftedBoxFreeConnectionEvent (mid R) R u v
  rw [← liftedBoxFreeConnectionProbability_recenter]
  have hE := liftedBoxFreeConnectionEvent_upper (mid R) R u v
  refine le_trans (b := torusRCProbability W.hN W.hM q {A | W.cfg A ∈ E}) ?_ ?_
  swap
  · by_cases he : E.Nonempty
    · obtain ⟨_,hu,hv,_⟩ := he
      refine (torusRCProbability_mono _ _ _ ?_).trans (hc ⟨u,hu⟩ ⟨v,hv⟩ ?_ ?_).le
      · rintro A ⟨_,_,h⟩; exact h
      · obtain ⟨k,hk⟩ := h; exact ⟨k,by simp [Y,u,liftedRecenter,mid,rotatedLatticeOrigin,hk]⟩
      · simp [Y,u,v,liftedRecenter,mid,rotatedLatticeOrigin,rotatedDiagonalSite,add_comm]
    · simp [Set.not_nonempty_iff_eq_empty.mp he,ht.le]
  rw [read]
  apply embedded_free_marginal_comparison (G R) W.H W.emb W.emb_le θ ∅ ∅
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one)
  · intro A B hAB
    have ht : A ∈ E → B ∈ E := hE hAB
    simp only [Set.indicator]; grind

-- The comparison for horizontal connections turns the square through a right angle.
def swapRV : RotatedVertex ↪ RotatedVertex where
  toFun x := ⟨x.val.swap,by simpa [add_comm] using x.property⟩
  inj' := by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩; simp [Prod.ext_iff]; grind

def dia (μ : Measure LatticeConfiguration) (R : ℕ) :=
  μ.real (connectionEvent (0,0) (diagonalSite (2*R)))

lemma price (q : Set.Ici 1) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    {k : ℕ} (hk : 1 ≤ k) (x y : ℕ → B R)
    (hxy : ∀ i < k, X (x i) = 0 ∧ X (y i) = R) :
    (FK.measure (G R) (torusRCBridgeParameters q) (free ∅)
      (distinctConnections (G R) x y k)).toReal ≤ (√(dia μ R))^(k-1) := by
  let x' i := x (min i (k-1))
  let y' i := y (min i (k-1))
  have ee : distinctConnections (G R) x y k = distinctConnections _ x' y' k := by
    ext; simp only [distinctConnections,x',y',Set.mem_ofPred_eq]; grind
  rw [ee]
  apply distinctConnections_probability_le_pow _ _ _ _ _ (by positivity) _ _ hk
  intro j _ C _ hx hy
  let S := actualMultiClusterComplementSet (G R) (prefixSeeds x' j) C
  let f : S ↪ RotatedVertex := ((inducedVertexEmbedding S).trans
    (inducedVertexEmbedding {z | inLiftedBox R (mid R) z})).trans swapRV
  have hf : ((G R).induce S).map f ≤ rotatedLattice := by
    intro a b h
    rw [SimpleGraph.map_adj] at h
    obtain ⟨u,v,h,rfl,rfl⟩ := h
    exact ⟨h.2,h.1⟩
  apply le_sqrt_of_sq_le
  apply finiteFree_connectivity_sq_le_diagonal _ _ _ hμ f hf
  change X (y' j) - X (x' j) = _
  obtain ⟨h1,h2⟩ := hxy (min j (k-1)) (by omega)
  simp [x',y',h1,h2]

local instance (R : ℕ) : Fintype (B R) := Fintype.ofFinite _

def loss (q : Set.Ici (1:ℝ)) (μ : Measure LatticeConfiguration) (k R : ℕ) :=
  ((2*R+1 : ℕ)^4)^k * (q.val ^ (4*(2*R+1)) * (√(dia μ R))^(k-1))

lemma either_estimate (W : Pane N M R) (q : Set.Ici 1) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2*n*k ≤ R) (hR : 0 < R) :
    1 ≤ (1 + q.val^2) * torusRCProbability W.hN W.hM q {A | vert n (W.cfg A)} +
      loss q μ k R := by
  let P := torusRCProbability W.hN W.hM q
  let E := {A | vert n (W.cfg A)}
  let D := translatedDualConfig ⁻¹' E
  let U := (E ∪ D)ᶜ
  let seq (x : Fin k → B R × B R) (i : ℕ) := x ⟨min i (k-1),by omega⟩
  let J (x) := distinctConnections (G R) (fun i => (seq x i).1) (fun i => (seq x i).2) k
  let F x := {A | (∀ i, X (x i).1 = 0 ∧ X (x i).2 = R) ∧ W.cfg A ∈ J x}
  have cov : ∀ A ∈ U, ∃ x, A ∈ F x := by
    intro A hA
    obtain ⟨x,hx,hc⟩ := W.pack A n k hn hR (fun he => hA (.inl he)) (fun he => hA (.inr he))
    refine ⟨x,fun i => ⟨(hx i).1,(hx i).2.1⟩,fun i _ => (hx _).2.2,?_⟩
    intro i hi j hj e
    exact hc _ _ (by simp only [Ne,Fin.ext_iff]; omega)
  have hq : 0 < q.val := zero_lt_one.trans_le q.property
  have hU : P U ≤ loss q μ k R := by
    refine (torusRCProbability_le_sum_of_cover W.hN W.hM q U F cov).trans ?_
    let L := q.val ^ (4*(2*R+1)) * (√(dia μ R))^(k-1)
    have h (x) (_ : x ∈ univ) : P (F x) ≤ L := by
      by_cases hi : ∀ i, X (x i).1 = 0 ∧ X (x i).2 = R
      · refine (torusRCProbability_mono _ _ _ (show F x ⊆ {A | W.cfg A ∈ J x} from fun _ h => h.2)).trans ?_
        exact (W.box_upper q (J x)).trans (mul_le_mul_of_nonneg_left
          (price q μ hμ hk _ _ (fun i _ => hi _)) (by positivity))
      · have : F x = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hi h.1
        rw [this,show P ∅ = 0 by simp [P]]
        dsimp [L]; positivity
    refine (sum_le_sum h).trans ?_
    have hc : Fintype.card (B R) ≤ (2*R+1)^2 := by simpa [Nat.card_eq_fintype_card] using card_box
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ L by unfold L; positivity)
    simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_cast
    gcongr
    rw [show 4 = 2+2 by decide, pow_add]
    exact Nat.mul_le_mul hc hc
  have h : 1 ≤ P (E ∪ D) + P U := by
    rw [← torusRCProbability_univ, ← Set.union_compl_self]
    exact measureReal_union_le _ _
  have hd : P D ≤ P E * q.val^2 := (div_le_iff₀ (by positivity)).mp
    (torusRCProbability_translatedDual_lower W.hN W.hM q E)
  refine h.trans (add_le_add ?_ hU)
  have hh : P (E ∪ D) ≤ P E + P D := measureReal_union_le E D
  change P (E ∪ D) ≤ _ * P E
  linarith

lemma expensive (W : Pane N M R) (q : Set.Ici 1) (n : ℕ) {t : ℝ} (ht : 0 < t) (hc : W.costly q n t) :
    torusRCProbability W.hN W.hM q {A | vert n (W.cfg A)} ≤ (2*R+1:ℕ)^4 * t := by
  let F (x : B R × B R) := {A | Even (Y x.1) ∧ Y x.2 = Y x.1 + 2*n ∧ Conn (W.cfg A) x.1 x.2}
  refine (torusRCProbability_le_sum_of_cover _ _ _ _ F ?_).trans ?_
  · rintro A ⟨u,v,h⟩; exact ⟨(u,v),h⟩
  refine (sum_le_sum (g := fun _ => t) ?_).trans ?_
  · intro x _
    rcases (F x).eq_empty_or_nonempty with e|⟨A,hu,hv,_⟩
    · simp [e,ht.le]
    · exact (torusRCProbability_mono _ _ _ (fun _ h => h.2.2)).trans (hc _ _ hu hv).le
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ht.le
  simp only [card_univ,Nat.card_prod,← Nat.card_eq_fintype_card]
  norm_cast
  rw [show 4 = 2+2 by decide, pow_add]
  exact Nat.mul_le_mul card_box card_box

-- Any exponential price per unit height would hold, in particular, for the
-- two point function in the free limit. Then a fixed but sufficiently large
-- number of distinct horizontal connections pays more than the entire boundary
-- cost of freeing the square. This is impossible by the band decomposition.

lemma poly_decay (a k : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    Tendsto (fun n : ℕ => (a*n+1:ℕ)^k * r^n) atTop (𝓝 0) := by
  have h' := (tendsto_pow_const_mul_const_pow_of_lt_one k hr h).const_mul ((a+1:ℝ)^k)
  rw [mul_zero] at h'
  apply squeeze_zero' _ _ h'
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← mul_assoc, ← mul_pow]
  gcongr; norm_cast; rw [add_mul, one_mul]; omega

lemma inexpensive (q : Set.Ici 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ n R : ℕ, 0 < n ∧ ∀ {N M : ℕ} (W : Pane N M R), ¬W.costly q n (c^(2*n)) := by
  by_contra! h
  let θ := torusRCBridgeParameters q
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  let μ := ν.toMeasure
  have hμ := isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν
    ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1 (fun _ => (0,0)) id
      origin_latticeBox_nested origin_latticeBox_exhaustive)
  have hd (n : ℕ) (hn : 0 < n) : dia μ n ≤ c^(2*n) := by
    by_contra! hn'
    have hl : c^(2*n) < rotatedDiagonalConnectionProbability θ n := by
      rw [rotatedDiagonalConnectionProbability_eq]
      simpa only [dia,diagonalSite_even,μ,ν,ProbabilityMeasure.measureReal_eq_coe_coeFn] using hn'
    obtain ⟨R,hR⟩ := eventually_atTop.1
      (liftedBoxFreeDiagonalProbability_eventually_gt θ n _ (by positivity) hl)
    obtain ⟨N,M,W,hW⟩ := h n (R+R) hn
    exact (hR _ (Nat.le_add_right R R)).not_ge (W.free_lower q n ⟨R,rfl⟩ (by positivity) hW)
  have hq : 1 ≤ q.val := q.property
  have hq' : 0 < q.val := by linarith
  obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1).const_mul (q.val^12)
    |>.eventually (gt_mem_nhds (show q.val^12 * 0 < 1 by simp))).exists
  let k := b+1
  let r := q.val^12*c^b
  have hr : 0 < r := by unfold r; positivity
  have h1 := (poly_decay (4*k) 4 (sq_nonneg c) (pow_lt_one₀ hc.le hc1 two_ne_zero)).const_mul (1+q.val^2)
  have h2 := poly_decay (4*k) (4*k) (pow_pos hr (2*k)).le
    (pow_lt_one₀ hr.le (show r < 1 from hb) (by unfold k; positivity))
  obtain ⟨n,hn,hlt⟩ := ((eventually_gt_atTop 0).and ((h1.add h2).eventually
    (gt_mem_nhds (show (1+q.val^2)*0 + 0 < 1 by simp)))).exists
  let R := 2*n*k
  have hk : 1 ≤ k := Nat.succ_pos _
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨N,M,W,hW⟩ := h n R hn
  have e := W.either_estimate q μ hμ hk le_rfl hR
  have f := W.expensive q n (pow_pos hc _) hW
  refine hlt.not_ge (e.trans (add_le_add ?_ ?_))
  · rw [← pow_mul, show 4*k*n = 2*R by unfold R; ring]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  · have hs : √(dia μ R) ≤ c^R := sqrt_le_iff.mpr ⟨(pow_pos hc _).le,by rw [← pow_mul,mul_comm]; exact hd R hR⟩
    dsimp only [loss]
    rw [← pow_mul r, show 2*k*n=R by unfold R; ring,show 4*k*n=2*R by unfold R; ring, pow_mul _ 4 k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold r
    rw [mul_pow,show (c^b)^R=(c^R)^b by rw [← pow_mul,← pow_mul,mul_comm],← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ hq (by omega)) (pow_le_pow_left₀ (by positivity) hs b)
      (by positivity) (by positivity)

/-- Reflect at the endpoint and use FKG. No confinement of the walks in
the vertical direction is required until the final extraction of a subwalk. -/
lemma rectangles (q : Set.Ici 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ (N M : ℕ) (hN : Even N) (hM : Even M) (hn : 4 ≤ N) (hm : 4 ≤ M),
      3*m ≤ N → 3*m ≤ M → c^(2*m) ≤ torusRCProbability hN hM q {A |
      torusRCVerticalRectangleCrossing (by omega) (by omega) m A} := by
  obtain ⟨n,R,hn,hs⟩ := inexpensive q hc hc1
  filter_upwards [eventually_gt_atTop (max (2*n) R)] with m h
  intro N M hN hM hN4 hM4 hn' hm'
  let W : Pane N M R := ⟨hN,hM,hN4,hM4,by omega,by omega⟩
  let J (A) := liftedStripGraph W.np W.mp A 0 (3*m)
  let C (x y : RotatedVertex) := {A | (J A).Reachable x y}
  let P := torusRCProbability hN hM q
  have ref (x y) (t : ℤ) (ht : Even t) : P (C x y) ≤
      P (C (liftedHorizontalReflect t ht x) (liftedHorizontalReflect t ht y)) := by
    dsimp [P]
    rw [torusRCProbability_reflect hN hM W.np W.mp t ht]
    apply torusRCProbability_mono
    intro A ha
    exact SimpleGraph.Reachable.map (liftedReflectionStripHom W.np W.mp t ht A _ _) ha
  let S (d : ℕ) := ∃ x y : RotatedVertex, x.val.2 = 0 ∧ y.val.2 = d ∧ c^d ≤ P (C x y)
  have h0 : S (2*n) := by
    specialize hs W
    unfold costly at hs
    push Not at hs
    obtain ⟨x,y,hx,hy,hxy⟩ := hs
    have hty : Even (Y y) := by rw [Int.even_iff] at *; omega
    have hC : c^(2*n) ≤ P (C y.val x.val) := by
      apply hxy.trans (torusRCProbability_mono _ _ _ ?_)
      intro A ha
      let f : openGraph (G R) (W.cfg A) →g J A :=
        { toFun := Subtype.val
          map_rel' := by
            intro u v e
            obtain ⟨h₁,h₂⟩ := (W.edge A u v).mp e
            have := bounds u; have := bounds v
            exact ⟨h₁,h₂,show 0 ≤ X u ∧ X u ≤ 3*m by omega,show 0 ≤ X v ∧ X v ≤ 3*m by omega⟩ }
      exact SimpleGraph.Reachable.map f (SimpleGraph.Reachable.symm ha)
    refine ⟨_,_,sub_self (Y y),?_,hC.trans (ref _ _ _ hty)⟩
    change Y y - Y x = _; omega
  have mono (x y) : ∀ ⦃A B⦄, A ≤ B → A ∈ C x y → B ∈ C x y := fun _ _ h =>
    SimpleGraph.Reachable.mono (liftedStripGraph_mono _ _ _ _ h)
  have doubling (d : ℕ) (hd : S d) : S (2*d) := by
    obtain ⟨x,y,hx,hy,hp⟩ := hd
    let t := 2*d
    let ht : Even (t : ℤ) := ⟨d,by dsimp [t]; omega⟩
    have he : liftedHorizontalReflect t ht y = y := by
      apply Subtype.ext; dsimp [liftedHorizontalReflect,t]; ext <;> simp; omega
    have hq := ref x y _ ht
    rw [he] at hq
    refine ⟨x,liftedHorizontalReflect t ht x,hx,by simp [liftedHorizontalReflect,hx,t],?_⟩
    rw [two_mul,pow_add]
    refine (mul_le_mul hp (hp.trans hq) (pow_pos hc d).le ((pow_pos hc d).le.trans hp)).trans ?_
    apply (torusRCProbability_inter_ge_mul _ _ _ _ _ (mono ..) (mono ..)).trans
    apply torusRCProbability_mono
    exact fun A h => SimpleGraph.Reachable.trans h.1 (SimpleGraph.Reachable.symm h.2)
  have grow (k : ℕ) : ∃ d, S d ∧ min m (k+1) ≤ d ∧ d ≤ 2*m := by
    induction k with
    | zero => exact ⟨_,h0,by omega,by omega⟩
    | succ k ih =>
      obtain ⟨d,hS,hk,hd⟩ := ih
      by_cases m ≤ d
      · exact ⟨_,hS,by omega,hd⟩
      · exact ⟨_,doubling d hS,by omega,by omega⟩
  obtain ⟨d,⟨x,y,hx,hy,hp⟩,hm,hd⟩ := grow m
  apply (pow_le_pow_of_le_one hc.le hc1.le hd).trans (hp.trans ?_)
  apply torusRCProbability_mono
  intro A ha
  obtain ⟨u,v,hu,hv,w,hw⟩ := clip (fun x : RotatedVertex => x.val.2) (J := J A)
    (fun _ _ e => e.1.2) 0 m (by omega) hx.le (by omega) ha
  exact ⟨u,v,hu,hv,w,hw⟩

/-- A vertical barrier costs arbitrarily little on the logarithmic scale per
unit height. First allow a polynomial loss to fix the endpoints. Reflect
and concatenate those point-to-point connections, finishing with the
single-seam surgery, and use translated complementary duality. -/
lemma barrier_price (q : Set.Ici 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (N M : ℕ) (hN : Even N) (hM : Even M) (hn : 8*(n+1) ≤ N)
      (hnm : N/2 < M), torusRCSurgeryEnergy q^(2*n+N) * c^(3*M) / q.val^2 ≤
        torusRCProbability hN hM q (torusRCBarrier (by omega) (by omega) (n+1)) := by
  filter_upwards [rectangles q hc hc1, eventually_gt_atTop 0,
    (poly_decay 3 2 hc.le hc1).eventually (gt_mem_nhds zero_lt_one)] with n h hn hpoly
  intro N M hN hM hN8 hNM
  have hNp : 0 < N := by omega
  have hMp : 0 < M := by omega
  obtain ⟨⟨i,j⟩,hp⟩ := rectanglePair_probability_ge hN hM hNp hMp q n hn _
    (h N M hN hM (by omega) (by omega) (by omega) (by omega))
  have hi : c^(3*n) ≤ torusRCProbability hN hM q (rectanglePairConnection hNp hMp n i j) := by
    refine le_trans ((le_div_iff₀ (by positivity)).mpr ?_) hp
    push_cast at hpoly
    convert mul_le_mul_of_nonneg_left hpoly.le (pow_pos hc (2*n)).le using 1
    · rw [show 3*n=2*n+n by omega,pow_add]; ring
    · ring
  have hd := (pow_le_pow_left₀ (pow_pos hc _).le hi 2).trans
    (rectangleDouble_probability_ge_pair_sq hN hM hNp hMp q n i j)
  have hev := rectangleDoubleConnection_endpoint_even hNp hMp n i
    ((torusRCProbability_pos_iff hN hM q _).mp ((by positivity : 0 < (c^(3*n))^2).trans_le hd))
  refine le_trans ?_ (barrier_probability_ge_winding hN hM hNp hMp q (3*n+1) (n+1) (by omega))
  refine div_le_div_of_nonneg_right (le_trans ?_ (primalWinding_probability_ge_double hN hM
    (by omega) (by omega) hNp hMp q n hn (by omega) i hev)) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (pow_pos (torusRCSurgeryEnergy_pos q) _).le
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hd _)
  rw [← pow_mul, ← pow_mul]
  apply pow_le_pow_of_le_one hc.le hc1.le
  rw [← mul_assoc, show 3*n*2 = 3*(2*n) by ring,mul_assoc]
  gcongr
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)

end Pane

public theorem cheap_winding (q : Set.Ici 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (N : ℕ) (hN : Even N), 8 ∣ N → 8*n ≤ N →
      ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : Even M) (hNM : N/2 < M),
      C * c^(3*M) * liftedBoxFreeConnectionProbability (torusRCBridgeParameters q)
        rotatedLatticeOrigin (N/4) rotatedLatticeOrigin (rotatedDiagonalSite n) ^ (M/(2*n)) ≤
        torusRCProbability hN hM q {A | rcVerticalWinding hN hM ⟨0,by omega⟩ A = 1} := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Pane.barrier_price q hc hc1)
  filter_upwards [eventually_gt_atTop b] with n hn
  refine ⟨by omega, ?_⟩
  intro N hN hd hs
  let F := fkOpenEnergy (torusRCBridgeParameters q) ^ (2*(N/4+2*n))
  have hF : 0 < F := pow_pos (fkOpenEnergy_pos _) _
  have hq : 0 < q.val := zero_lt_one.trans_le q.property
  refine ⟨F*torusRCSurgeryEnergy q^(2*(n-1)+N) / q.val^2,
    div_pos (mul_pos hF (pow_pos (torusRCSurgeryEnergy_pos q) _)) (by positivity),?_⟩
  intro M hM hNM
  have h := hb (n-1) (by omega) N M hN hM (by omega) hNM
  change _ ≤ torusRCProbability hN hM q (torusRCBarrier (by omega) (by omega) (n-1+1)) at h
  rw [show n-1+1=n by omega] at h
  apply le_trans _ (torusRCU_one_probability_ge_chain hN hM (by omega) (by omega) (by omega)
    (by omega) hd q n (by omega) hs hNM)
  let : Fintype (liftedBoxGraph rotatedLatticeOrigin (N/4)).edgeSet := Fintype.ofFinite _
  have hb' : 0 ≤ liftedBoxFreeConnectionProbability (torusRCBridgeParameters q)
      rotatedLatticeOrigin (N/4) rotatedLatticeOrigin (rotatedDiagonalSite n) :=
    torusRCFiberEventProbability_nonneg ..
  convert mul_le_mul_of_nonneg_left h (mul_nonneg hF.le (pow_nonneg hb' (M/(2*n)))) using 1
  ring

end PottsDiscontinuity.TorusRC
