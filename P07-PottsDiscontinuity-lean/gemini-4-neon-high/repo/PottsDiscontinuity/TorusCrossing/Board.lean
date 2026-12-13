module

public import PottsDiscontinuity.FK.BoundaryPartitionLaw
public import PottsDiscontinuity.FK.ComponentMerge
public import PottsDiscontinuity.FK.IncreasingEvents
public import PottsDiscontinuity.FK.Isomorphism
public import PottsDiscontinuity.FK.Model
public import PottsDiscontinuity.FK.ProbabilityProduct
public import PottsDiscontinuity.FK.Wiring
public import PottsDiscontinuity.Frozen.Defs.RCCriticalParameter

@[expose] public section

namespace PottsDiscontinuity.TorusCrossing

open PottsDiscontinuity
open scoped Classical
attribute [local instance] FK.configurationMeasurableSpace

/-! ## 1. Checkerboard cells, medial edges, and `EndData` graphs -/

abbrev Cell := ℤ × ℤ
def IsPrimal (c : Cell) : Prop := (c.1 + c.2) % 2 = 0
instance (c : Cell) : Decidable (IsPrimal c) := by unfold IsPrimal; infer_instance

def primalEnds (m : Cell) : Cell × Cell :=
  if (m.1 + m.2) % 2 = 0 then (m, (m.1 - 1, m.2 - 1)) else ((m.1 - 1, m.2), (m.1, m.2 - 1))

def dualEnds (m : Cell) : Cell × Cell :=
  if (m.1 + m.2) % 2 = 0 then ((m.1 - 1, m.2), (m.1, m.2 - 1)) else (m, (m.1 - 1, m.2 - 1))

def corners (c : Cell) : Finset Cell :=
  {c, (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

lemma primalEnds_fst_primal (m : Cell) : IsPrimal (primalEnds m).1 := by unfold primalEnds IsPrimal; split_ifs <;> dsimp <;> omega
lemma primalEnds_snd_primal (m : Cell) : IsPrimal (primalEnds m).2 := by unfold primalEnds IsPrimal; split_ifs <;> dsimp <;> omega
lemma dualEnds_fst_not_primal (m : Cell) : ¬ IsPrimal (dualEnds m).1 := by unfold dualEnds IsPrimal; split_ifs <;> dsimp <;> omega
lemma dualEnds_snd_not_primal (m : Cell) : ¬ IsPrimal (dualEnds m).2 := by unfold dualEnds IsPrimal; split_ifs <;> dsimp <;> omega
lemma primalEnds_ne (m : Cell) : (primalEnds m).1 ≠ (primalEnds m).2 := by unfold primalEnds; split_ifs <;> (intro h; have := congrArg Prod.fst h; dsimp at this; omega)
lemma dualEnds_ne (m : Cell) : (dualEnds m).1 ≠ (dualEnds m).2 := by unfold dualEnds; split_ifs <;> (intro h; have := congrArg Prod.fst h; dsimp at this; omega)

lemma mem_primalEnds_iff (c m : Cell) (hc : IsPrimal c) :
    (c = (primalEnds m).1 ∨ c = (primalEnds m).2) ↔ m ∈ corners c := by
  unfold primalEnds corners IsPrimal at *; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  split_ifs <;> dsimp <;> omega

lemma mem_dualEnds_iff (z m : Cell) (hz : ¬ IsPrimal z) :
    (z = (dualEnds m).1 ∨ z = (dualEnds m).2) ↔ m ∈ corners z := by
  unfold dualEnds corners IsPrimal at *; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  split_ifs <;> dsimp <;> omega

lemma primalEnds_inj {m m' : Cell} (h : primalEnds m = primalEnds m' ∨ primalEnds m = (primalEnds m').swap) : m = m' := by
  unfold primalEnds at h; split_ifs at h <;> simp only [Prod.swap, Prod.ext_iff] at h <;> (rw [Prod.ext_iff]; omega)

lemma dualEnds_inj {m m' : Cell} (h : dualEnds m = dualEnds m' ∨ dualEnds m = (dualEnds m').swap) : m = m' := by
  unfold dualEnds at h; split_ifs at h <;> simp only [Prod.swap, Prod.ext_iff] at h <;> (rw [Prod.ext_iff]; omega)

structure EndData (ends : Cell → Cell × Cell) (P M : Finset Cell) : Prop where
  mem : ∀ m ∈ M, (ends m).1 ∈ P ∧ (ends m).2 ∈ P
  ne : ∀ m, (ends m).1 ≠ (ends m).2
  inj : ∀ m m', (ends m = ends m' ∨ ends m = (ends m').swap) → m = m'

def endGraph (ends : Cell → Cell × Cell) (P M : Finset Cell) : SimpleGraph P :=
  SimpleGraph.fromRel fun c d => ∃ m ∈ M, ends m = (c.1, d.1)

lemma endGraph_adj {ends : Cell → Cell × Cell} {P M : Finset Cell} (a b : P) :
    (endGraph ends P M).Adj a b ↔
      a ≠ b ∧ ((∃ m ∈ M, ends m = (a.1, b.1)) ∨ (∃ m ∈ M, ends m = (b.1, a.1))) :=
  SimpleGraph.fromRel_adj ..

def StepRel (ends : Cell → Cell × Cell) (A : Finset Cell) (x y : Cell) : Prop :=
  ∃ m ∈ A, ends m = (x, y) ∨ ends m = (y, x)

lemma stepRel_symm {ends : Cell → Cell × Cell} {A : Finset Cell} {x y : Cell}
    (h : StepRel ends A x y) : StepRel ends A y x := by rcases h with ⟨m, hm, h1 | h2⟩; exacts [⟨m, hm, .inr h1⟩, ⟨m, hm, .inl h2⟩]

lemma stepRel_mono {ends : Cell → Cell × Cell} {A B : Finset Cell} (h : A ⊆ B) {x y : Cell}
    (hxy : StepRel ends A x y) : StepRel ends B x y := by obtain ⟨m, hm, hm'⟩ := hxy; exact ⟨m, h hm, hm'⟩

lemma componentSetoid_le_of {V : Type*} {G : SimpleGraph V} {ξ : FK.BoundaryCondition V}
    {A : FK.Configuration G} {S : Setoid V}
    (hopen : ∀ a b, (FK.openGraph G A).Adj a b → S.r a b)
    (hbc : ∀ a b, ξ.partition.r a b → S.r a b) :
    FK.componentSetoid G ξ A ≤ S := by
  refine sup_le ?_ hbc
  rintro a b ⟨w⟩
  induction w with
  | nil => exact S.refl _
  | cons h _ ih => exact S.trans (hopen _ _ h) ih

section EndGraphProps
variable {ends : Cell → Cell × Cell} {P M : Finset Cell} (hD : EndData ends P M)
include hD

def endEdge (m : M) : (endGraph ends P M).edgeSet :=
  ⟨s(⟨(ends m.1).1, (hD.mem m.1 m.2).1⟩, ⟨(ends m.1).2, (hD.mem m.1 m.2).2⟩),
   (endGraph_adj _ _).2 ⟨fun h => hD.ne m.1 (congrArg Subtype.val h), Or.inl ⟨m.1, m.2, rfl⟩⟩⟩

noncomputable def endEdgeEquiv : M ≃ (endGraph ends P M).edgeSet :=
  Equiv.ofBijective (endEdge hD) ⟨by
    intro m₁ m₂ h
    have h' : s((ends m₁.1).1, (ends m₁.1).2) = s((ends m₂.1).1, (ends m₂.1).2) := by
      have := congrArg (fun e : (endGraph ends P M).edgeSet => e.1.map Subtype.val) h
      simpa [endEdge] using this
    rw [Sym2.eq_iff] at h'
    exact Subtype.ext (hD.inj m₁.1 m₂.1 (h'.imp (fun ⟨h1, h2⟩ => Prod.ext h1 h2) (fun ⟨h1, h2⟩ => Prod.ext h1 h2))), by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    rcases ((endGraph_adj a b).1 he).2 with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
      change s(⟨(ends m).1, _⟩, ⟨(ends m).2, _⟩) = s(a, b)
      rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩
    · refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
      change s(⟨(ends m).1, _⟩, ⟨(ends m).2, _⟩) = s(a, b)
      rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩⟩

noncomputable def cfgOf (A : Finset Cell) : FK.Configuration (endGraph ends P M) :=
  Finset.univ.filter fun e => ((endEdgeEquiv hD).symm e).1 ∈ A

noncomputable def openMedials (C : FK.Configuration (endGraph ends P M)) : Finset Cell :=
  M.filter fun m => ∃ hm : m ∈ M, endEdgeEquiv hD ⟨m, hm⟩ ∈ C

lemma mem_cfgOf (A : Finset Cell) (m : M) : endEdgeEquiv hD m ∈ cfgOf hD A ↔ m.1 ∈ A := by
  simp [cfgOf]

lemma openMedials_subset (C : FK.Configuration (endGraph ends P M)) : openMedials hD C ⊆ M :=
  Finset.filter_subset _ _

lemma mem_openMedials {C : FK.Configuration (endGraph ends P M)} {m : Cell} :
    m ∈ openMedials hD C ↔ ∃ hm : m ∈ M, endEdgeEquiv hD ⟨m, hm⟩ ∈ C := by
  simp [openMedials]

lemma openMedials_cfgOf (A : Finset Cell) (hA : A ⊆ M) : openMedials hD (cfgOf hD A) = A := by
  ext m; simp only [mem_openMedials, mem_cfgOf]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hA h, h⟩⟩

lemma cfgOf_openMedials (C : FK.Configuration (endGraph ends P M)) : cfgOf hD (openMedials hD C) = C := by
  ext e; obtain ⟨m, rfl⟩ := (endEdgeEquiv hD).surjective e
  simp [mem_cfgOf, mem_openMedials]

lemma card_cfgOf (A : Finset Cell) (hA : A ⊆ M) : (cfgOf hD A).card = A.card := by
  have : cfgOf hD A = (M.attach.filter fun m => m.1 ∈ A).map (endEdgeEquiv hD).toEmbedding := by
    ext e; obtain ⟨m, rfl⟩ := (endEdgeEquiv hD).surjective e
    rw [mem_cfgOf]; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, Equiv.toEmbedding_apply]
    exact ⟨fun hm => ⟨m, hm, rfl⟩, fun ⟨m', hm', h⟩ => (endEdgeEquiv hD).injective h ▸ hm'⟩
  have h2 : (M.attach.filter fun m => m.1 ∈ A).map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
    ext m; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hm => ⟨⟨m, hA hm⟩, hm, rfl⟩⟩
  calc (cfgOf hD A).card = (M.attach.filter fun m => m.1 ∈ A).card := by rw [this, Finset.card_map]
    _ = ((M.attach.filter fun m => m.1 ∈ A).map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
    _ = A.card := by rw [h2]

lemma card_endEdgeSet : Nat.card (endGraph ends P M).edgeSet = M.card := by
  rw [← Nat.card_congr (endEdgeEquiv hD)]; simp

lemma endGraph_adj_of_mem {m : Cell} (hm : m ∈ M) (u v : P) (hu : u.1 = (ends m).1) (hv : v.1 = (ends m).2) :
    (endGraph ends P M).Adj u v :=
  (endGraph_adj u v).2 ⟨fun h => hD.ne m (by rw [← hu, ← hv, h]), Or.inl ⟨m, hm, Prod.ext hu.symm hv.symm⟩⟩

lemma endEdgeEquiv_eq {m : Cell} (hm : m ∈ M) (u v : P) (hu : u.1 = (ends m).1) (hv : v.1 = (ends m).2) :
    endEdgeEquiv hD ⟨m, hm⟩ = ⟨s(u, v), endGraph_adj_of_mem hD hm u v hu hv⟩ := by
  apply Subtype.ext; rcases u with ⟨c, hc⟩; rcases v with ⟨d, hd⟩; dsimp at hu hv; subst hu hv; rfl

lemma cfgOf_insert (A : Finset Cell) {m : Cell} (hm : m ∈ M) :
    cfgOf hD (insert m A) = insert (endEdgeEquiv hD ⟨m, hm⟩) (cfgOf hD A) := by
  ext e; obtain ⟨m', rfl⟩ := (endEdgeEquiv hD).surjective e
  simp only [mem_cfgOf, Finset.mem_insert, (endEdgeEquiv hD).injective.eq_iff, Subtype.ext_iff]

lemma openGraph_adj_cfgOf {A : Finset Cell} {u v : P} :
    (FK.openGraph (endGraph ends P M) (cfgOf hD A)).Adj u v ↔
      u ≠ v ∧ StepRel ends (A ∩ M) u.1 v.1 := by
  rw [FK.openGraph_adj, FK.openEdges]
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨m, rfl⟩ := (endEdgeEquiv hD).surjective e
    have hmA : m.1 ∈ A := (mem_cfgOf hD A m).1 he
    have hsym : s((ends m.1).1, (ends m.1).2) = s(u.1, v.1) :=
      congrArg (Sym2.map Subtype.val) hval
    rw [Sym2.eq_iff] at hsym
    have hne : u ≠ v := fun h => hD.ne m.1 (by rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, h])
    exact ⟨hne, m.1, Finset.mem_inter.2 ⟨hmA, m.2⟩,
      hsym.imp (fun ⟨h1, h2⟩ => Prod.ext h1 h2) (fun ⟨h1, h2⟩ => Prod.ext h1 h2)⟩
  · rintro ⟨_, m, hm, h1 | h2⟩
    · obtain ⟨hmA, hmM⟩ := Finset.mem_inter.1 hm
      refine ⟨endEdgeEquiv hD ⟨m, hmM⟩, (mem_cfgOf hD A ⟨m, hmM⟩).2 hmA, ?_⟩
      rw [endEdgeEquiv_eq hD hmM u v (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm]
    · obtain ⟨hmA, hmM⟩ := Finset.mem_inter.1 hm
      refine ⟨endEdgeEquiv hD ⟨m, hmM⟩, (mem_cfgOf hD A ⟨m, hmM⟩).2 hmA, ?_⟩
      rw [endEdgeEquiv_eq hD hmM v u (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm]; exact Sym2.eq_swap

lemma actualConnected_cfgOf_iff {A : Finset Cell} (hA : A ⊆ M) {u v : P} :
    FK.ActualConnected (endGraph ends P M) (cfgOf hD A) u v ↔
      Relation.ReflTransGen (StepRel ends A) u.1 v.1 := by
  have hAM : A ∩ M = A := Finset.inter_eq_left.2 hA
  constructor
  · intro ⟨w⟩; induction w with
    | nil => exact .refl
    | cons hadj _ ih => exact .head (hAM ▸ (openGraph_adj_cfgOf hD).1 hadj).2 ih
  · intro h
    suffices ∀ x y : Cell, Relation.ReflTransGen (StepRel ends A) x y →
        ∀ (hx : x ∈ P) (hy : y ∈ P), FK.ActualConnected (endGraph ends P M) (cfgOf hD A) ⟨x, hx⟩ ⟨y, hy⟩ from
      this u.1 v.1 h u.2 v.2
    intro x y hxy; induction hxy with
    | refl => intro hx hy; exact .refl _
    | @tail b c _ hstep ih =>
      intro hx hc
      have hb : b ∈ P := by
        rcases hstep with ⟨m, hm, h1 | h2⟩
        · have hb1 : b = (ends m).1 := (congrArg Prod.fst h1).symm
          rw [hb1]; exact (hD.mem m (hA hm)).1
        · have hb2 : b = (ends m).2 := (congrArg Prod.snd h2).symm
          rw [hb2]; exact (hD.mem m (hA hm)).2
      have hne : (⟨b, hb⟩ : P) ≠ ⟨c, hc⟩ := fun h => by
        have hbc : b = c := congrArg Subtype.val h
        rcases hstep with ⟨m, _, h1 | h2⟩
        · exact hD.ne m (by rw [h1]; exact hbc)
        · exact hD.ne m (by rw [h2]; exact hbc.symm)
      have hadj : (FK.openGraph (endGraph ends P M) (cfgOf hD A)).Adj ⟨b, hb⟩ ⟨c, hc⟩ := by
        rw [openGraph_adj_cfgOf hD, hAM]; exact ⟨hne, hstep⟩
      exact (ih hx hb).trans hadj.reachable

end EndGraphProps

/-! ## 2. Rectangular board `Rect` and boundary conditions -/

structure Rect where
  x0 : ℤ
  y0 : ℤ
  w : ℕ
  h : ℕ

namespace Rect
variable (R : Rect)

def cells : Finset Cell := Finset.Icc R.x0 (R.x0 + R.w) ×ˢ Finset.Icc R.y0 (R.y0 + R.h)
def inner : Finset Cell := Finset.Icc (R.x0 + 1) (R.x0 + R.w) ×ˢ Finset.Icc (R.y0 + 1) (R.y0 + R.h)
def pcells : Finset Cell := R.cells.filter IsPrimal
def dcells : Finset Cell := R.cells.filter (fun c => ¬ IsPrimal c)

section MemLemmas
variable {R}
lemma mem_cells {c : Cell} : c ∈ R.cells ↔ R.x0 ≤ c.1 ∧ c.1 ≤ R.x0 + R.w ∧ R.y0 ≤ c.2 ∧ c.2 ≤ R.y0 + R.h := by
  unfold cells; simp only [Finset.mem_product, Finset.mem_Icc]; tauto
lemma mem_inner {m : Cell} : m ∈ R.inner ↔ R.x0 + 1 ≤ m.1 ∧ m.1 ≤ R.x0 + R.w ∧ R.y0 + 1 ≤ m.2 ∧ m.2 ≤ R.y0 + R.h := by
  unfold inner; simp only [Finset.mem_product, Finset.mem_Icc]; tauto
lemma mem_pcells {c : Cell} : c ∈ R.pcells ↔ c ∈ R.cells ∧ IsPrimal c := by unfold pcells; simp
lemma mem_dcells {c : Cell} : c ∈ R.dcells ↔ c ∈ R.cells ∧ ¬ IsPrimal c := by unfold dcells; simp
end MemLemmas

lemma pData : EndData primalEnds R.pcells R.inner where
  mem m hm := by
    rw [mem_inner] at hm
    refine ⟨mem_pcells.2 ⟨mem_cells.2 ?_, primalEnds_fst_primal m⟩,
      mem_pcells.2 ⟨mem_cells.2 ?_, primalEnds_snd_primal m⟩⟩ <;> (unfold primalEnds; split_ifs <;> dsimp <;> omega)
  ne := primalEnds_ne
  inj _ _ h := primalEnds_inj h

lemma dData : EndData dualEnds R.dcells R.inner where
  mem m hm := by
    rw [mem_inner] at hm
    refine ⟨mem_dcells.2 ⟨mem_cells.2 ?_, dualEnds_fst_not_primal m⟩,
      mem_dcells.2 ⟨mem_cells.2 ?_, dualEnds_snd_not_primal m⟩⟩ <;> (unfold dualEnds; split_ifs <;> dsimp <;> omega)
  ne := dualEnds_ne
  inj _ _ h := dualEnds_inj h

abbrev pG : SimpleGraph R.pcells := endGraph primalEnds R.pcells R.inner
abbrev dG : SimpleGraph R.dcells := endGraph dualEnds R.dcells R.inner

def sepRel (a b : R.pcells) : Prop :=
  a = b ∨ (a.1.2 = R.y0 ∧ b.1.2 = R.y0) ∨ (a.1.2 = R.y0 + R.h ∧ b.1.2 = R.y0 + R.h)

def sepBC : FK.BoundaryCondition R.pcells where
  boundary := {c | c.1.2 = R.y0 ∨ c.1.2 = R.y0 + R.h}
  partition := ⟨R.sepRel, ⟨fun _ => .inl rfl, by rintro a b (rfl | h | h); exacts [.inl rfl, .inr (.inl h.symm), .inr (.inr h.symm)],
    by rintro a b c (rfl | h | h) (rfl | h' | h') <;> simp_all [sepRel]⟩⟩
  supported := by rintro a b (rfl | h | h); exacts [.inl rfl, .inr ⟨.inl h.1, .inl h.2⟩, .inr ⟨.inr h.1, .inr h.2⟩]

def dualBC : FK.BoundaryCondition R.dcells :=
  FK.BoundaryCondition.wired {z | z.1.1 = R.x0 ∨ z.1.1 = R.x0 + R.w}

def togBC : FK.BoundaryCondition R.pcells :=
  FK.BoundaryCondition.wired {c | c.1.2 = R.y0 ∨ c.1.2 = R.y0 + R.h}

def crossP : Set (FK.Configuration R.pG) :=
  {C | ∃ u v : R.pcells, u.1.2 = R.y0 ∧ v.1.2 = R.y0 + R.h ∧ FK.ActualConnected R.pG C u v}

def crossD : Set (FK.Configuration R.dG) :=
  {D | ∃ z z' : R.dcells, z.1.1 = R.x0 ∧ z'.1.1 = R.x0 + R.w ∧ FK.ActualConnected R.dG D z z'}

lemma isUpperSet_crossP : IsUpperSet R.crossP := fun _ _ hAB ⟨u, v, hu, hv, h⟩ =>
  ⟨u, v, hu, hv, FK.actualConnected_mono hAB h⟩

end Rect

/-! ## 3. Planar `ZMod 2` cochains, Poincaré lemma, exclusion, existence, Euler, Hex -/

def cdeg (f : Cell → ZMod 2) (c : Cell) : ZMod 2 :=
  f c + f (c.1 + 1, c.2) + f (c.1, c.2 + 1) + f (c.1 + 1, c.2 + 1)

def ind (S : Finset Cell) (m : Cell) : ZMod 2 := if m ∈ S then 1 else 0

lemma cdeg_add (f g : Cell → ZMod 2) (c : Cell) : cdeg (fun m => f m + g m) c = cdeg f c + cdeg g c := by
  unfold cdeg; ring

lemma cdeg_ind_eq_sum (S : Finset Cell) (c : Cell) : cdeg (ind S) c = ∑ m ∈ corners c, ind S m := by
  unfold cdeg corners
  have h1 : c ≠ (c.1 + 1, c.2) ∧ c ≠ (c.1, c.2 + 1) ∧ c ≠ (c.1 + 1, c.2 + 1) ∧
      (c.1 + 1, c.2) ≠ (c.1, c.2 + 1) ∧ (c.1 + 1, c.2) ≠ (c.1 + 1, c.2 + 1) ∧
      (c.1, c.2 + 1) ≠ (c.1 + 1, c.2 + 1) := by simp [Prod.ext_iff]
  simp [Finset.sum_insert, h1]; ring

lemma cdeg_ind_singleton (m c : Cell) : cdeg (ind {m}) c = if m ∈ corners c then 1 else 0 := by
  rw [cdeg_ind_eq_sum]; unfold ind; simp [Finset.sum_ite_eq']

def rowSum (x0 : ℤ) (f : Cell → ZMod 2) (j i : ℤ) : ZMod 2 := ∑ a ∈ Finset.Icc (x0 + 1) i, f (a, j)
def leftDefect (x0 : ℤ) (f : Cell → ZMod 2) (k : ℤ) : ZMod 2 := if IsPrimal (x0, k) then cdeg f (x0, k) else 0
def leftCorr (x0 y0 : ℤ) (f : Cell → ZMod 2) (j : ℤ) : ZMod 2 := ∑ k ∈ Finset.Ico y0 j, leftDefect x0 f k
def leftPotential (x0 y0 : ℤ) (f : Cell → ZMod 2) (z : Cell) : ZMod 2 := rowSum x0 f z.2 z.1 + leftCorr x0 y0 f z.2

lemma rowSum_succ (x0 : ℤ) (f : Cell → ZMod 2) (j i : ℤ) (h : x0 ≤ i) :
    rowSum x0 f j (i + 1) = rowSum x0 f j i + f (i + 1, j) := by
  unfold rowSum
  rw [show Finset.Icc (x0 + 1) (i + 1) = insert (i + 1) (Finset.Icc (x0 + 1) i) by ext a; simp; omega,
    Finset.sum_insert (by simp)]; ring

lemma rowSum_of_le (x0 : ℤ) (f : Cell → ZMod 2) (j i : ℤ) (h : i ≤ x0) : rowSum x0 f j i = 0 := by
  unfold rowSum; rw [Finset.Icc_eq_empty (by omega)]; simp

lemma leftCorr_succ (x0 y0 : ℤ) (f : Cell → ZMod 2) (j : ℤ) (h : y0 ≤ j) :
    leftCorr x0 y0 f (j + 1) = leftCorr x0 y0 f j + leftDefect x0 f j := by
  unfold leftCorr
  rw [show Finset.Ico y0 (j + 1) = insert j (Finset.Ico y0 j) by ext a; simp; omega,
    Finset.sum_insert (by simp)]; ring

lemma rowSum_pair (x0 w : ℤ) (f : Cell → ZMod 2) (hx0 : ∀ m : Cell, m.1 ≤ x0 → f m = 0)
    (hdeg : ∀ c : Cell, IsPrimal c → x0 < c.1 → c.1 < x0 + w → cdeg f c = 0) (b : ℤ) :
    ∀ n : ℕ, (n : ℤ) ≤ w → (x0 + n + b) % 2 = 0 →
      rowSum x0 f b (x0 + n) + rowSum x0 f (b - 1) (x0 + n) = leftDefect x0 f (b - 1) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro hn hpar
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · have hnp : ¬ IsPrimal (x0, b - 1) := by unfold IsPrimal; dsimp; omega
      simp only [Nat.cast_zero, add_zero, leftDefect, hnp, ↓reduceIte, rowSum_of_le x0 f _ x0 le_rfl, zero_add]
    · have hp : IsPrimal (x0, b - 1) := by unfold IsPrimal; dsimp; omega
      have h1 := rowSum_succ x0 f b x0 le_rfl
      have h2 := rowSum_succ x0 f (b - 1) x0 le_rfl
      rw [rowSum_of_le x0 f b x0 le_rfl] at h1
      rw [rowSum_of_le x0 f (b - 1) x0 le_rfl] at h2
      simp only [Nat.cast_one, h1, h2, zero_add, leftDefect, hp, ↓reduceIte, cdeg,
        hx0 (x0, b - 1) le_rfl, sub_add_cancel, hx0 (x0, b) le_rfl]; ring
  · have ih2 := ih (n - 2) (by omega) (by omega) (by omega)
    have hs1 : rowSum x0 f b (x0 + n) = rowSum x0 f b (x0 + ↑(n - 2)) + f (x0 + n - 1, b) + f (x0 + n, b) := by
      have a1 := rowSum_succ x0 f b (x0 + ↑(n - 2)) (by omega)
      have a2 := rowSum_succ x0 f b (x0 + n - 1) (by omega)
      rw [show x0 + ↑(n - 2) + 1 = x0 + n - 1 by omega] at a1
      rw [show x0 + n - 1 + 1 = x0 + n by omega] at a2; rw [a2, a1]
    have hs2 : rowSum x0 f (b - 1) (x0 + n) = rowSum x0 f (b - 1) (x0 + ↑(n - 2)) + f (x0 + n - 1, b - 1) + f (x0 + n, b - 1) := by
      have a1 := rowSum_succ x0 f (b - 1) (x0 + ↑(n - 2)) (by omega)
      have a2 := rowSum_succ x0 f (b - 1) (x0 + n - 1) (by omega)
      rw [show x0 + ↑(n - 2) + 1 = x0 + n - 1 by omega] at a1
      rw [show x0 + n - 1 + 1 = x0 + n by omega] at a2; rw [a2, a1]
    have hc : cdeg f (x0 + n - 1, b - 1) = 0 := hdeg _ (by unfold IsPrimal; dsimp; omega) (by omega) (by omega)
    unfold cdeg at hc; simp only [sub_add_cancel] at hc
    rw [hs1, hs2, ← ih2]
    linear_combination hc

lemma leftPotential_dualEnds (x0 y0 w : ℤ) (f : Cell → ZMod 2)
    (hx0 : ∀ m : Cell, m.1 ≤ x0 → f m = 0)
    (hdeg : ∀ c : Cell, IsPrimal c → x0 < c.1 → c.1 < x0 + w → cdeg f c = 0)
    {m : Cell} (hm1 : x0 + 1 ≤ m.1) (hm2 : m.1 ≤ x0 + w) (hm3 : y0 + 1 ≤ m.2) :
    leftPotential x0 y0 f (dualEnds m).1 + leftPotential x0 y0 f (dualEnds m).2 = f m := by
  have hcorr : leftCorr x0 y0 f m.2 = leftCorr x0 y0 f (m.2 - 1) + leftDefect x0 f (m.2 - 1) := by
    have := leftCorr_succ x0 y0 f (m.2 - 1) (by omega); rwa [sub_add_cancel] at this
  have hr : rowSum x0 f m.2 m.1 = rowSum x0 f m.2 (m.1 - 1) + f m := by
    have := rowSum_succ x0 f m.2 (m.1 - 1) (by omega); rwa [sub_add_cancel] at this
  unfold dualEnds leftPotential
  split_ifs with hpar
  · dsimp only
    have hp := rowSum_pair x0 w f hx0 hdeg m.2 (m.1 - x0).toNat (by omega) (by omega)
    rw [show x0 + ↑(m.1 - x0).toNat = m.1 by omega] at hp
    rw [hcorr]; rw [hr] at hp
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc rowSum x0 f m.2 (m.1 - 1) + (leftCorr x0 y0 f (m.2 - 1) + leftDefect x0 f (m.2 - 1)) +
          (rowSum x0 f (m.2 - 1) m.1 + leftCorr x0 y0 f (m.2 - 1))
        = (rowSum x0 f m.2 (m.1 - 1) + rowSum x0 f (m.2 - 1) m.1) + leftDefect x0 f (m.2 - 1) +
          (leftCorr x0 y0 f (m.2 - 1) + leftCorr x0 y0 f (m.2 - 1)) := by ring
      _ = (rowSum x0 f m.2 (m.1 - 1) + rowSum x0 f (m.2 - 1) m.1) +
          (rowSum x0 f m.2 (m.1 - 1) + f m + rowSum x0 f (m.2 - 1) m.1) + 0 := by rw [← hp, h2]
      _ = (rowSum x0 f m.2 (m.1 - 1) + rowSum x0 f m.2 (m.1 - 1)) +
          (rowSum x0 f (m.2 - 1) m.1 + rowSum x0 f (m.2 - 1) m.1) + f m := by ring
      _ = f m := by rw [h2, h2]; ring
  · dsimp only
    have hp := rowSum_pair x0 w f hx0 hdeg m.2 (m.1 - 1 - x0).toNat (by omega) (by omega)
    rw [show x0 + ↑(m.1 - 1 - x0).toNat = m.1 - 1 by omega] at hp
    rw [hcorr, hr]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc rowSum x0 f m.2 (m.1 - 1) + f m + (leftCorr x0 y0 f (m.2 - 1) + leftDefect x0 f (m.2 - 1)) +
          (rowSum x0 f (m.2 - 1) (m.1 - 1) + leftCorr x0 y0 f (m.2 - 1))
        = (rowSum x0 f m.2 (m.1 - 1) + rowSum x0 f (m.2 - 1) (m.1 - 1)) +
          (rowSum x0 f m.2 (m.1 - 1) + rowSum x0 f (m.2 - 1) (m.1 - 1)) +
          (leftCorr x0 y0 f (m.2 - 1) + leftCorr x0 y0 f (m.2 - 1)) + f m := by rw [← hp]; ring
      _ = f m := by rw [h2, h2]; ring

/-- Handshaking lemma in `ZMod 2`: for any edge set `F` with endpoints in `V` and any `K ⊆ V`
that is closed under `F`-steps, the sum of `F`-degrees over `K` is `0` in `ZMod 2`. -/
lemma handshaking_zmod2 {ends : Cell → Cell × Cell} {V F K : Finset Cell}
    (hV : ∀ m ∈ F, (ends m).1 ∈ V ∧ (ends m).2 ∈ V)
    (hK : ∀ m ∈ F, (ends m).1 ∈ K ↔ (ends m).2 ∈ K)
    (hdeg : ∀ z ∈ K, ∀ m ∈ F, (z = (ends m).1 ∨ z = (ends m).2) ↔ m ∈ corners z)
    (hne : ∀ m ∈ F, (ends m).1 ≠ (ends m).2) :
    (∑ z ∈ K, ∑ m ∈ corners z, ind F m) = 0 := by
  have h1 : ∀ z ∈ K, ∑ m ∈ corners z, ind F m = ∑ m ∈ F,
      ((if z = (ends m).1 then (1 : ZMod 2) else 0) + (if z = (ends m).2 then 1 else 0)) := by
    intro z hz
    have hL : ∑ m ∈ corners z, ind F m = ∑ m ∈ F, if m ∈ corners z then (1 : ZMod 2) else 0 := by
      simp only [ind, ← Finset.sum_filter]; congr 1; ext m; simp [and_comm]
    rw [hL]; refine Finset.sum_congr rfl fun m hm => ?_
    simp only [← hdeg z hz m hm]
    by_cases h1 : z = (ends m).1 <;> by_cases h2 : z = (ends m).2
    · exact absurd (h1.symm.trans h2) (hne m hm)
    · rw [if_pos (.inl h1), if_pos h1, if_neg h2, add_zero]
    · rw [if_pos (.inr h2), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.sum_add_distrib]
  have hs : ∀ x : Cell, (∑ z ∈ K, if z = x then (1 : ZMod 2) else 0) = if x ∈ K then 1 else 0 := fun x => by
    simp [Finset.sum_ite_eq']
  rw [hs, hs]; simp only [hK m hm]; by_cases h : (ends m).2 ∈ K <;> simp [h]; decide

namespace Rect
variable (R : Rect)

/-- Horizontal zigzag collar just outside row `r` between `lo` and `hi`. -/
def collar (r lo hi : ℤ) : Finset Cell := (Finset.Icc (lo + 1) hi).image fun a => (a, r)

lemma mem_collar {r lo hi : ℤ} {m : Cell} : m ∈ collar r lo hi ↔ m.2 = r ∧ lo + 1 ≤ m.1 ∧ m.1 ≤ hi := by
  unfold collar; simp only [Finset.mem_image, Finset.mem_Icc, Prod.ext_iff]
  exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h2.symm, h1 ▸ ha.1, h1 ▸ ha.2⟩, fun ⟨h2, h1, h3⟩ => ⟨m.1, ⟨h1, h3⟩, rfl, h2.symm⟩⟩

lemma cdeg_collar (r lo hi : ℤ) (hlo : lo ≤ hi) :
    ∀ c : Cell, IsPrimal c → cdeg (ind (collar r lo hi)) c =
      (if c = (lo, if IsPrimal (lo, r) then r else r - 1) then 1 else 0) +
      (if c = (hi, if IsPrimal (hi, r) then r else r - 1) then 1 else 0) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hi = lo + k := ⟨(hi - lo).toNat, by omega⟩
  subst hk
  induction k with
  | zero =>
    intro c _
    have hem : collar r lo (lo + (0 : ℕ)) = ∅ := by ext m; simp [mem_collar]
    rw [hem]
    simp only [ind, Finset.notMem_empty, ↓reduceIte, cdeg, add_zero, Nat.cast_zero]
    by_cases h : c = (lo, if IsPrimal (lo, r) then r else r - 1)
    · simp only [h, ↓reduceIte]; decide
    · simp only [h, ↓reduceIte, add_zero]
  | succ k ih =>
    intro c hc
    have hsplit : collar r lo (lo + ↑(k + 1)) = insert (lo + ↑(k + 1), r) (collar r lo (lo + k)) := by
      ext m; simp only [mem_collar, Finset.mem_insert, Prod.ext_iff]; omega
    have hnot : (lo + ↑(k + 1), r) ∉ collar r lo (lo + k) := by simp [mem_collar]
    have hind : ind (collar r lo (lo + ↑(k + 1))) = fun m => ind (collar r lo (lo + k)) m + ind {(lo + ↑(k + 1), r)} m := by
      funext m; rw [hsplit]; unfold ind
      by_cases h1 : m = (lo + ↑(k + 1), r)
      · subst h1; simp only [Finset.mem_insert_self, ↓reduceIte, hnot, Finset.mem_singleton, zero_add]
      · simp only [Finset.mem_insert, h1, false_or, Finset.mem_singleton, ↓reduceIte, add_zero]
    rw [hind, cdeg_add, ih (by omega) c hc, cdeg_ind_singleton]
    simp only [← mem_primalEnds_iff c _ hc]
    let pA : Cell := (lo + k, if IsPrimal (lo + k, r) then r else r - 1)
    let pB : Cell := (lo + ↑(k + 1), if IsPrimal (lo + ↑(k + 1), r) then r else r - 1)
    have hend : (c = (primalEnds (lo + ↑(k + 1), r)).1 ∨ c = (primalEnds (lo + ↑(k + 1), r)).2) ↔ (c = pA ∨ c = pB) := by
      dsimp [pA, pB]; unfold primalEnds IsPrimal; push_cast
      by_cases hp : (lo + (↑k + 1) + r) % 2 = 0
      · have hp' : ¬ (lo + ↑k + r) % 2 = 0 := by omega
        simp only [hp, hp', ↓reduceIte, Prod.ext_iff]; omega
      · have hp' : (lo + ↑k + r) % 2 = 0 := by omega
        simp only [hp, hp', ↓reduceIte, Prod.ext_iff]; omega
    have hne : pA ≠ pB := fun h => by have := congrArg Prod.fst h; dsimp [pA, pB] at this; omega
    have hstep : (if c = (primalEnds (lo + ↑(k + 1), r)).1 ∨ c = (primalEnds (lo + ↑(k + 1), r)).2 then (1 : ZMod 2) else 0) =
        (if c = pA then 1 else 0) + (if c = pB then 1 else 0) := by
      simp only [hend]; by_cases h1 : c = pA <;> by_cases h2 : c = pB <;> simp [h1, h2, hne, hne.symm]
    rw [hstep]
    generalize (if c = (lo, if IsPrimal (lo, r) then r else r - 1) then (1 : ZMod 2) else 0) = a
    generalize (if c = pA then (1 : ZMod 2) else 0) = b
    generalize (if c = pB then (1 : ZMod 2) else 0) = d
    revert a b d; decide

/-- Exclusion: if `u, v` are connected in `(pG, sepBC, A₀)`, then the dual endpoints of `m ∉ A₀`
are NOT connected in `(dG, dualBC, inner \ insert m A₀)`. -/
lemma exclusion {A₀ : Finset Cell} (hA₀ : A₀ ⊆ R.inner) {m : Cell} (hm : m ∈ R.inner) (hmA : m ∉ A₀)
    (u v : R.pcells) (hu : u.1 = (primalEnds m).1) (hv : v.1 = (primalEnds m).2)
    (u' v' : R.dcells) (hu' : u'.1 = (dualEnds m).1) (hv' : v'.1 = (dualEnds m).2)
    (hrel : (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u v) :
    ¬ (FK.componentSetoid R.dG R.dualBC (cfgOf R.dData (R.inner \ insert m A₀))).r u' v' := by
  let colAll := collar R.y0 R.x0 (R.x0 + R.w) ∪ collar (R.y0 + R.h + 1) R.x0 (R.x0 + R.w)
  let rel : R.pcells → R.pcells → Prop := fun a b =>
    ∃ f : Cell → ZMod 2, (∀ x, f x ≠ 0 → x ∈ A₀ ∨ x ∈ colAll) ∧
      ∀ c, IsPrimal c → cdeg f c = (if c = a.1 then 1 else 0) + (if c = b.1 then 1 else 0)
  let hrelS : Setoid R.pcells := ⟨rel, ⟨
    fun a => ⟨fun _ => 0, fun _ h => absurd rfl h, fun c _ => by
      unfold cdeg; dsimp; by_cases h : c = a.1 <;> simp [h]; decide⟩,
    fun ⟨f, hf, hd⟩ => ⟨f, hf, fun c hc => by rw [hd c hc, add_comm]⟩,
    fun ⟨f, hf, hd⟩ ⟨g, hg, hd'⟩ => ⟨fun x => f x + g x,
      fun x hx => if h1 : f x = 0 then hg x (by simpa [h1] using hx) else hf x h1,
      fun c hc => by rw [cdeg_add, hd c hc, hd' c hc]; generalize (if c = _ then (1 : ZMod 2) else 0) = a₁
                     generalize (if c = _ then (1 : ZMod 2) else 0) = a₂; generalize (if c = _ then (1 : ZMod 2) else 0) = a₃
                     revert a₁ a₂ a₃; decide⟩⟩⟩
  have hle : FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀) ≤ hrelS :=
    componentSetoid_le_of (fun a b hopen => by
      obtain ⟨_, m', hm', h12⟩ := (openGraph_adj_cfgOf R.pData).1 hopen
      refine ⟨ind {m'}, fun x hx => Or.inl (by simp [ind] at hx; exact hx ▸ (Finset.mem_inter.1 hm').1), fun c hc => ?_⟩
      rw [cdeg_ind_singleton]; simp only [← mem_primalEnds_iff c m' hc]
      have hab : a.1 ≠ b.1 := by rcases h12 with h | h <;> (intro he; exact primalEnds_ne m' (by rw [h]; first | exact he | exact he.symm))
      have hiff : (c = (primalEnds m').1 ∨ c = (primalEnds m').2) ↔ (c = a.1 ∨ c = b.1) := by
        rcases h12 with h | h <;> rw [h] <;> tauto
      simp only [hiff]; by_cases hca : c = a.1 <;> by_cases hcb : c = b.1 <;> simp [hca, hcb, hab, hab.symm]) (fun a b hbc => by
      rcases hbc with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hrelS.refl _
      · have hax := mem_cells.1 (mem_pcells.1 a.2).1; have hbx := mem_cells.1 (mem_pcells.1 b.2).1
        wlog hle' : a.1.1 ≤ b.1.1 generalizing a b
        · exact hrelS.symm (this b a hb ha hbx hax (by omega))
        refine ⟨ind (collar R.y0 a.1.1 b.1.1), fun x hx => Or.inr (Finset.mem_union_left _ ?_), fun c hc => ?_⟩
        · simp only [ind, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, mem_collar] at hx ⊢; omega
        · have hap : IsPrimal (a.1.1, R.y0) := ha ▸ (mem_pcells.1 a.2).2
          have hbp : IsPrimal (b.1.1, R.y0) := hb ▸ (mem_pcells.1 b.2).2
          simpa [hap, hbp, Prod.ext_iff, ha, hb] using cdeg_collar R.y0 a.1.1 b.1.1 hle' c hc
      · have hax := mem_cells.1 (mem_pcells.1 a.2).1; have hbx := mem_cells.1 (mem_pcells.1 b.2).1
        wlog hle' : a.1.1 ≤ b.1.1 generalizing a b
        · exact hrelS.symm (this b a hb ha hbx hax (by omega))
        refine ⟨ind (collar (R.y0 + R.h + 1) a.1.1 b.1.1), fun x hx => Or.inr (Finset.mem_union_right _ ?_), fun c hc => ?_⟩
        · simp only [ind, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, mem_collar] at hx ⊢; omega
        · have hap : IsPrimal (a.1.1, R.y0 + R.h + 1 - 1) := by rw [add_sub_cancel_right, ← ha]; exact (mem_pcells.1 a.2).2
          have hbp : IsPrimal (b.1.1, R.y0 + R.h + 1 - 1) := by rw [add_sub_cancel_right, ← hb]; exact (mem_pcells.1 b.2).2
          have hna : ¬ IsPrimal (a.1.1, R.y0 + R.h + 1) := by unfold IsPrimal at *; dsimp at *; omega
          have hnb : ¬ IsPrimal (b.1.1, R.y0 + R.h + 1) := by unfold IsPrimal at *; dsimp at *; omega
          simpa [hna, hnb, Prod.ext_iff, ha, hb] using cdeg_collar (R.y0 + R.h + 1) a.1.1 b.1.1 hle' c hc)
  obtain ⟨f, hf, hdegf⟩ := hle hrel
  let g : Cell → ZMod 2 := fun x => f x + ind {m} x
  have hgx0 : ∀ x : Cell, x.1 ≤ R.x0 → g x = 0 := fun x hx => by
    have hm' := mem_inner.1 hm
    have hfx : f x = 0 := by
      by_contra hne; rcases hf x hne with hxA | hxC
      · have := mem_inner.1 (hA₀ hxA); omega
      · simp only [colAll, Finset.mem_union, mem_collar] at hxC; omega
    have hmx : ind {m} x = 0 := by simp [ind]; intro h; subst h; omega
    simp [g, hfx, hmx]
  have hgxw : ∀ x : Cell, R.x0 + R.w < x.1 → g x = 0 := fun x hx => by
    have hm' := mem_inner.1 hm
    have hfx : f x = 0 := by
      by_contra hne; rcases hf x hne with hxA | hxC
      · have := mem_inner.1 (hA₀ hxA); omega
      · simp only [colAll, Finset.mem_union, mem_collar] at hxC; omega
    have hmx : ind {m} x = 0 := by simp [ind]; intro h; subst h; omega
    simp [g, hfx, hmx]
  have hdegg : ∀ c : Cell, IsPrimal c → cdeg g c = 0 := fun c hc => by
    rw [show g = fun x => f x + ind {m} x from rfl, cdeg_add, hdegf c hc, cdeg_ind_singleton]
    simp only [← mem_primalEnds_iff c m hc, ← hu, ← hv]
    have huv : u.1 ≠ v.1 := by rw [hu, hv]; exact primalEnds_ne m
    have huv' : u ≠ v := fun h => huv (congrArg Subtype.val h)
    by_cases hcu : c = u.1 <;> by_cases hcv : c = v.1 <;> simp [hcu, hcv, huv, huv.symm, huv', huv'.symm]
    · exact absurd (hcu.symm.trans hcv) huv
    · decide
    · decide
  have hgdef : ∀ k : ℤ, leftDefect R.x0 g k = 0 := fun k => by
    unfold leftDefect; split_ifs with h; exact hdegg _ h; rfl
  have hgcorr : ∀ j : ℤ, leftCorr R.x0 R.y0 g j = 0 := fun j =>
    Finset.sum_eq_zero fun k _ => hgdef k
  have hpot : ∀ z : Cell, leftPotential R.x0 R.y0 g z = rowSum R.x0 g z.2 z.1 := fun z => by
    simp [leftPotential, hgcorr]
  have hstep : ∀ x ∈ R.inner, rowSum R.x0 g (dualEnds x).1.2 (dualEnds x).1.1 +
      rowSum R.x0 g (dualEnds x).2.2 (dualEnds x).2.1 = g x := fun x hx => by
    have hx' := mem_inner.1 hx
    simpa [hpot] using leftPotential_dualEnds R.x0 R.y0 R.w g hgx0 (fun c hc _ _ => hdegg c hc) hx'.1 hx'.2.1 hx'.2.2.1
  have hgm : g m = 1 := by
    have hfm : f m = 0 := by
      by_contra hne; rcases hf m hne with hmA' | hmC
      · exact hmA hmA'
      · have hm' := mem_inner.1 hm; simp only [colAll, Finset.mem_union, mem_collar] at hmC; omega
    simp [g, hfm, ind]
  have hgzero : ∀ x ∈ R.inner \ insert m A₀, g x = 0 := fun x hx => by
    obtain ⟨hxi, hxn⟩ := Finset.mem_sdiff.1 hx
    have hxm : x ≠ m := fun h => hxn (Finset.mem_insert.2 (.inl h))
    have hxA : x ∉ A₀ := fun h => hxn (Finset.mem_insert.2 (.inr h))
    have hfx : f x = 0 := by
      by_contra hne; rcases hf x hne with h1 | h2
      · exact hxA h1
      · have hxi' := mem_inner.1 hxi; simp only [colAll, Finset.mem_union, mem_collar] at h2; omega
    simp [g, hfx, ind, hxm]
  -- Show `rowSum R.x0 g z.2 z.1 = 0` on BOTH left (`x = x0`) and right (`x = x0 + w`) columns:
  have hleft : ∀ j : ℤ, rowSum R.x0 g j R.x0 = 0 := fun j => rowSum_of_le R.x0 g j R.x0 le_rfl
  have hright : ∀ j : ℤ, rowSum R.x0 g j (R.x0 + R.w) = 0 := by
    have hbelow : ∀ j : ℤ, j < R.y0 → rowSum R.x0 g j (R.x0 + R.w) = 0 := fun j hj => by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hfa : f (a, j) = 0 := by
        by_contra hne; rcases hf (a, j) hne with h1 | h2
        · have := mem_inner.1 (hA₀ h1); omega
        · simp only [colAll, Finset.mem_union, mem_collar] at h2; omega
      have hma : ind {m} (a, j) = 0 := by
        have hm' := mem_inner.1 hm; simp [ind, Prod.ext_iff]; intro _ h2; omega
      simp [g, hfa, hma]
    have hstepR : ∀ j : ℤ, rowSum R.x0 g j (R.x0 + R.w) = rowSum R.x0 g (j - 1) (R.x0 + R.w) := fun j => by
      have hp1 : rowSum R.x0 g j (R.x0 + R.w + 1) = rowSum R.x0 g j (R.x0 + R.w) := by
        rw [rowSum_succ R.x0 g j (R.x0 + R.w) (by omega), hgxw _ (by omega), add_zero]
      have hp2 : rowSum R.x0 g (j - 1) (R.x0 + R.w + 1) = rowSum R.x0 g (j - 1) (R.x0 + R.w) := by
        rw [rowSum_succ R.x0 g (j - 1) (R.x0 + R.w) (by omega), hgxw _ (by omega), add_zero]
      by_cases hpar : (R.x0 + (R.w : ℤ) + j) % 2 = 0
      · have h := rowSum_pair R.x0 R.w g hgx0 (fun c hc _ _ => hdegg c hc) j R.w le_rfl hpar
        rw [hgdef] at h
        have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact h2 _ _ h
      · have h := rowSum_pair R.x0 (R.w + 1) g hgx0 (fun c hc _ _ => hdegg c hc) j (R.w + 1) (by omega) (by push_cast; omega)
        rw [hgdef, Nat.cast_add, Nat.cast_one, ← add_assoc, hp1, hp2] at h
        have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact h2 _ _ h
    intro j
    by_cases hj : j < R.y0
    · exact hbelow j hj
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = (R.y0 - 1) + k := ⟨(j - (R.y0 - 1)).toNat, by omega⟩
      subst hk; clear hj; induction k with
      | zero => simpa using hbelow (R.y0 - 1) (by omega)
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc, hstepR, add_sub_cancel_right]; exact ih
  -- Therefore `rowSum R.x0 g z.2 z.1` is invariant under `FK.componentSetoid R.dG R.dualBC (cfgOf R.dData (R.inner \ insert m A₀))`!
  let eqS : Setoid R.dcells := Setoid.ker fun z : R.dcells => rowSum R.x0 g z.1.2 z.1.1
  have hleD : FK.componentSetoid R.dG R.dualBC (cfgOf R.dData (R.inner \ insert m A₀)) ≤ eqS :=
    componentSetoid_le_of (fun a b hopen => by
      obtain ⟨_, x, hx, h12⟩ := (openGraph_adj_cfgOf R.dData).1 hopen
      have hxs : x ∈ R.inner \ insert m A₀ := (Finset.mem_inter.1 hx).1
      have hxi : x ∈ R.inner := (Finset.mem_inter.1 hx).2
      have h0 := (hstep x hxi).trans (hgzero x hxs)
      have h2 : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
      rcases h12 with h | h
      · rw [h] at h0; exact h2 _ _ h0
      · rw [h] at h0; exact (h2 _ _ h0).symm) (fun a b hbc => by
      rcases hbc with rfl | ⟨ha, hb⟩
      · rfl
      · change rowSum R.x0 g a.1.2 a.1.1 = rowSum R.x0 g b.1.2 b.1.1
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hleft, hright])
  intro hrelD
  have heq : rowSum R.x0 g u'.1.2 u'.1.1 = rowSum R.x0 g v'.1.2 v'.1.1 := hleD hrelD
  have h1 := (hstep m hm).trans hgm
  rw [← hu', ← hv', heq] at h1
  have h2 : ∀ p : ZMod 2, p + p ≠ 1 := by decide
  exact h2 _ h1

/-- Cut of `W ⊆ R.pcells` in `R.inner` has zero `ZMod 2`-degree at every dual cell `z`
strictly between columns `x0` and `x0 + w`, provided `W` respects `sepBC` on rows `y0` and `y0 + h`. -/
lemma cdeg_primalCut_eq_zero {W : Finset Cell} (hsep : ∀ a b : R.pcells, R.sepRel a b → (a.1 ∈ W ↔ b.1 ∈ W))
    {z : Cell} (hz : z ∈ R.dcells) (hz1 : R.x0 < z.1) (hz2 : z.1 < R.x0 + R.w) :
    (∑ m ∈ corners z, ind (R.inner.filter fun m => ((primalEnds m).1 ∈ W) ≠ ((primalEnds m).2 ∈ W)) m) = 0 := by
  let F := R.inner.filter fun m => ((primalEnds m).1 ∈ W) ≠ ((primalEnds m).2 ∈ W)
  have hzc := mem_cells.1 (mem_dcells.1 hz).1
  have hzd : ¬ IsPrimal z := (mem_dcells.1 hz).2
  have hterm : ∀ m ∈ corners z, ind F m =
      if m ∈ R.inner then (if (primalEnds m).1 ∈ W then 1 else 0) + (if (primalEnds m).2 ∈ W then 1 else 0) else 0 := by
    intro m _; unfold ind F; simp only [Finset.mem_filter]
    by_cases hm : m ∈ R.inner
    · by_cases h1 : (primalEnds m).1 ∈ W <;> by_cases h2 : (primalEnds m).2 ∈ W <;> simp [hm, h1, h2]; decide
    · simp [hm]
  have hsum4 : ∀ f : Cell → ZMod 2, (∑ m ∈ corners z, f m) =
      f z + f (z.1 + 1, z.2) + f (z.1, z.2 + 1) + f (z.1 + 1, z.2 + 1) := fun f => by
    unfold corners
    have hne : z ≠ (z.1 + 1, z.2) ∧ z ≠ (z.1, z.2 + 1) ∧ z ≠ (z.1 + 1, z.2 + 1) ∧
        (z.1 + 1, z.2) ≠ (z.1, z.2 + 1) ∧ (z.1 + 1, z.2) ≠ (z.1 + 1, z.2 + 1) ∧
        (z.1, z.2 + 1) ≠ (z.1 + 1, z.2 + 1) := by simp [Prod.ext_iff]
    simp [Finset.sum_insert, hne]; ring
  rw [Finset.sum_congr rfl hterm, hsum4]
  have hp : ∀ c : Cell, c ∈ R.cells → IsPrimal c → c ∈ R.pcells := fun c h1 h2 => mem_pcells.2 ⟨h1, h2⟩
  have hpar : (z.1 + z.2) % 2 ≠ 0 := hzd
  -- Check the 4 corners: `(z.1, z.2)` has `(x+y)%2 ≠ 0`, `(z.1+1, z.2)` has `%2 = 0`, `(z.1, z.2+1)` has `%2 = 0`, `(z.1+1, z.2+1)` has `%2 ≠ 0`:
  have hE1 : primalEnds z = ((z.1 - 1, z.2), (z.1, z.2 - 1)) := by unfold primalEnds; rw [if_neg hpar]
  have hE2 : primalEnds (z.1 + 1, z.2) = ((z.1 + 1, z.2), (z.1, z.2 - 1)) := by
    unfold primalEnds; rw [if_pos (by dsimp; omega)]; ext <;> dsimp <;> omega
  have hE3 : primalEnds (z.1, z.2 + 1) = ((z.1, z.2 + 1), (z.1 - 1, z.2)) := by
    unfold primalEnds; rw [if_pos (by dsimp; omega)]; ext <;> dsimp <;> omega
  have hE4 : primalEnds (z.1 + 1, z.2 + 1) = ((z.1, z.2 + 1), (z.1 + 1, z.2)) := by
    unfold primalEnds; rw [if_neg (by dsimp; omega)]; ext <;> dsimp <;> omega
  rw [hE1, hE2, hE3, hE4]
  have hm1 : z ∈ R.inner ↔ R.y0 + 1 ≤ z.2 := by rw [mem_inner]; omega
  have hm2 : (z.1 + 1, z.2) ∈ R.inner ↔ R.y0 + 1 ≤ z.2 := by rw [mem_inner]; dsimp; omega
  have hm3 : (z.1, z.2 + 1) ∈ R.inner ↔ z.2 + 1 ≤ R.y0 + R.h := by rw [mem_inner]; dsimp; omega
  have hm4 : (z.1 + 1, z.2 + 1) ∈ R.inner ↔ z.2 + 1 ≤ R.y0 + R.h := by rw [mem_inner]; dsimp; omega
  simp only [hm1, hm2, hm3, hm4]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  by_cases hbot : R.y0 + 1 ≤ z.2 <;> by_cases htop : z.2 + 1 ≤ R.y0 + R.h
  · simp only [hbot, htop, ↓reduceIte]
    generalize (if (z.1 - 1, z.2) ∈ W then (1 : ZMod 2) else 0) = a
    generalize (if (z.1, z.2 - 1) ∈ W then (1 : ZMod 2) else 0) = b
    generalize (if (z.1 + 1, z.2) ∈ W then (1 : ZMod 2) else 0) = c
    generalize (if (z.1, z.2 + 1) ∈ W then (1 : ZMod 2) else 0) = d
    revert a b c d; decide
  · -- `z.2 = R.y0 + R.h`: top row! `(z.1 - 1, z.2)` and `(z.1 + 1, z.2)` are both on top row `R.y0 + R.h`
    have hzy : z.2 = R.y0 + R.h := by omega
    have heq : ((z.1 - 1, z.2) ∈ W) ↔ ((z.1 + 1, z.2) ∈ W) :=
      hsep ⟨(z.1 - 1, z.2), mem_pcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal; dsimp; omega⟩⟩
        ⟨(z.1 + 1, z.2), mem_pcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal; dsimp; omega⟩⟩
        (Or.inr (Or.inr ⟨hzy, hzy⟩))
    simp only [hbot, htop, ↓reduceIte, heq]
    generalize (if (z.1 + 1, z.2) ∈ W then (1 : ZMod 2) else 0) = a
    generalize (if (z.1, z.2 - 1) ∈ W then (1 : ZMod 2) else 0) = b
    revert a b; decide
  · -- `z.2 = R.y0`: bottom row! `(z.1 - 1, z.2)` and `(z.1 + 1, z.2)` are both on bottom row `R.y0`
    have hzy : z.2 = R.y0 := by omega
    have heq : ((z.1 - 1, z.2) ∈ W) ↔ ((z.1 + 1, z.2) ∈ W) :=
      hsep ⟨(z.1 - 1, z.2), mem_pcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal; dsimp; omega⟩⟩
        ⟨(z.1 + 1, z.2), mem_pcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal; dsimp; omega⟩⟩
        (Or.inr (Or.inl ⟨hzy, hzy⟩))
    simp only [hbot, htop, ↓reduceIte, heq]
    generalize (if (z.1 + 1, z.2) ∈ W then (1 : ZMod 2) else 0) = a
    generalize (if (z.1, z.2 + 1) ∈ W then (1 : ZMod 2) else 0) = b
    revert a b; decide
  · simp [hbot, htop]

/-- Existence: if `u, v` are NOT connected in `(pG, sepBC, A₀)`, then the dual endpoints `u', v'`
of `m` ARE connected in `(dG, dualBC, inner \ insert m A₀)`. -/
lemma existence {A₀ : Finset Cell} (hA₀ : A₀ ⊆ R.inner) {m : Cell} (hm : m ∈ R.inner)
    (u v : R.pcells) (hu : u.1 = (primalEnds m).1) (hv : v.1 = (primalEnds m).2)
    (u' v' : R.dcells) (hu' : u'.1 = (dualEnds m).1) (hv' : v'.1 = (dualEnds m).2)
    (hnrel : ¬ (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u v) :
    (FK.componentSetoid R.dG R.dualBC (cfgOf R.dData (R.inner \ insert m A₀))).r u' v' := by
  let W : Finset Cell := R.pcells.filter fun x => ∃ hx : x ∈ R.pcells,
    (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u ⟨x, hx⟩
  let Ccut := R.inner.filter fun x => ((primalEnds x).1 ∈ W) ≠ ((primalEnds x).2 ∈ W)
  let F := Ccut.erase m
  have hsepW : ∀ a b : R.pcells, R.sepRel a b → (a.1 ∈ W ↔ b.1 ∈ W) := fun a b hab => by
    have hbc := FK.boundary_component R.pG R.sepBC (cfgOf R.pData A₀) hab
    have ha' : a.1 ∈ W ↔ (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u a := by
      simp only [W, Finset.mem_filter, a.2, true_and, exists_true_left]
    have hb' : b.1 ∈ W ↔ (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u b := by
      simp only [W, Finset.mem_filter, b.2, true_and, exists_true_left]
    rw [ha', hb']
    exact ⟨fun h => (FK.componentSetoid _ _ _).trans h hbc, fun h => (FK.componentSetoid _ _ _).trans h ((FK.componentSetoid _ _ _).symm hbc)⟩
  have hmC : m ∈ Ccut := by
    refine Finset.mem_filter.2 ⟨hm, ?_⟩
    have huW : (primalEnds m).1 ∈ W := by
      rw [← hu]; exact Finset.mem_filter.2 ⟨u.2, u.2, (FK.componentSetoid _ _ _).refl u⟩
    have hvW : (primalEnds m).2 ∉ W := by
      rw [← hv]; simp only [W, Finset.mem_filter, v.2, true_and, not_exists]; intro _ h; exact hnrel h
    simp [huW, hvW]
  have hFsub : F ⊆ R.inner \ insert m A₀ := fun x hx => by
    obtain ⟨hxm, hxC⟩ := Finset.mem_erase.1 hx
    obtain ⟨hxi, hdiff⟩ := Finset.mem_filter.1 hxC
    refine Finset.mem_sdiff.2 ⟨hxi, fun hxins => ?_⟩
    rcases Finset.mem_insert.1 hxins with rfl | hxA
    · exact hxm rfl
    · have hmem := R.pData.mem x hxi
      have hadj : (FK.openGraph R.pG (cfgOf R.pData A₀)).Adj ⟨(primalEnds x).1, hmem.1⟩ ⟨(primalEnds x).2, hmem.2⟩ :=
        (openGraph_adj_cfgOf R.pData).2 ⟨fun h => primalEnds_ne x (congrArg Subtype.val h),
          x, Finset.mem_inter.2 ⟨hxA, hxi⟩, Or.inl rfl⟩
      have hconn := FK.actualConnected_component R.pG R.sepBC (cfgOf R.pData A₀) hadj.reachable
      have hiff : (primalEnds x).1 ∈ W ↔ (primalEnds x).2 ∈ W := by
        simp only [W, Finset.mem_filter, hmem.1, hmem.2, true_and, exists_true_left]
        exact ⟨fun h => (FK.componentSetoid _ _ _).trans h hconn, fun h => (FK.componentSetoid _ _ _).trans h ((FK.componentSetoid _ _ _).symm hconn)⟩
      exact hdiff (propext hiff)
  have hdegF : ∀ z ∈ R.dcells, R.x0 < z.1 → z.1 < R.x0 + R.w →
      (∑ x ∈ corners z, ind F x) = (if z = u'.1 then 1 else 0) + (if z = v'.1 then 1 else 0) := by
    intro z hz hz1 hz2
    have h0 := R.cdeg_primalCut_eq_zero hsepW hz hz1 hz2
    have hdiff : ∀ x ∈ corners z, ind F x + ind {m} x = ind Ccut x := fun x _ => by
      unfold ind F; by_cases hxm : x = m
      · subst hxm; simp [hmC]
      · simp [hxm]
    have hsum : (∑ x ∈ corners z, ind F x) + (∑ x ∈ corners z, ind {m} x) = 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdiff]; exact h0
    have hsm : (∑ x ∈ corners z, ind {m} x) = (if z = u'.1 then 1 else 0) + (if z = v'.1 then 1 else 0) := by
      rw [← cdeg_ind_eq_sum, cdeg_ind_singleton]
      simp only [← mem_dualEnds_iff z m (mem_dcells.1 hz).2, ← hu', ← hv']
      have huv' : u'.1 ≠ v'.1 := by rw [hu', hv']; exact dualEnds_ne m
      by_cases h1 : z = u'.1 <;> by_cases h2 : z = v'.1
      · exact absurd (h1.symm.trans h2) huv'
      · rw [if_pos (.inl h1), if_pos h1, if_neg h2, add_zero]
      · rw [if_pos (.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
    rw [hsm] at hsum
    have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact h2 _ _ hsum
  -- Handshaking on the connected component `K` of `u'` in `(dG, dualBC, F)` (or its complement `R.dcells \ K`):
  let S := FK.componentSetoid R.dG R.dualBC (cfgOf R.dData F)
  have hmono : S ≤ FK.componentSetoid R.dG R.dualBC (cfgOf R.dData (R.inner \ insert m A₀)) :=
    componentSetoid_le_of (fun a b hopen => by
      obtain ⟨hne, x, hx, h12⟩ := (openGraph_adj_cfgOf R.dData).1 hopen
      exact FK.actualConnected_component _ _ _
        ((openGraph_adj_cfgOf R.dData).2 ⟨hne, x, Finset.mem_inter.2 ⟨hFsub (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx).2⟩, h12⟩).reachable)
      (fun a b hbc => FK.boundary_component _ _ _ hbc)
  suffices hSuv : S.r u' v' from hmono hSuv
  by_contra hnot
  let K : Finset Cell := R.dcells.filter fun z => ∃ hz : z ∈ R.dcells, S.r u' ⟨z, hz⟩
  have hKclosed : ∀ x ∈ F, (dualEnds x).1 ∈ K ↔ (dualEnds x).2 ∈ K := fun x hx => by
    have hxi : x ∈ R.inner := (Finset.mem_sdiff.1 (hFsub hx)).1
    have hmem := R.dData.mem x hxi
    have hadj : (FK.openGraph R.dG (cfgOf R.dData F)).Adj ⟨(dualEnds x).1, hmem.1⟩ ⟨(dualEnds x).2, hmem.2⟩ :=
      (openGraph_adj_cfgOf R.dData).2 ⟨fun h => dualEnds_ne x (congrArg Subtype.val h),
        x, Finset.mem_inter.2 ⟨hx, hxi⟩, Or.inl rfl⟩
    have hconn : S.r ⟨(dualEnds x).1, hmem.1⟩ ⟨(dualEnds x).2, hmem.2⟩ := FK.actualConnected_component R.dG R.dualBC (cfgOf R.dData F) hadj.reachable
    simp only [K, Finset.mem_filter, hmem.1, hmem.2, true_and, exists_true_left]
    exact ⟨fun h => S.trans h hconn, fun h => S.trans h (S.symm hconn)⟩
  have hFinner : ∀ x ∈ F, x ∈ R.inner := fun x hx => (Finset.mem_sdiff.1 (hFsub hx)).1
  have hV : ∀ x ∈ F, (dualEnds x).1 ∈ R.dcells ∧ (dualEnds x).2 ∈ R.dcells := fun x hx => R.dData.mem x (hFinner x hx)
  have huK : u'.1 ∈ K := Finset.mem_filter.2 ⟨u'.2, u'.2, S.refl u'⟩
  have hvK : v'.1 ∉ K := by simp only [K, Finset.mem_filter, v'.2, true_and, not_exists]; intro _ h; exact hnot h
  -- Either `K` avoids the left/right columns, or `R.dcells \ K` avoids them (since `dualBC` wires all left & right dual cells together!)
  by_cases hbd : ∃ z ∈ K, z.1 = R.x0 ∨ z.1 = R.x0 + R.w
  · -- Then ALL left/right dual cells are in `K`, so `K' = R.dcells \ K` has NO left/right cells and contains `v'` (unique odd vertex!)
    let K' := R.dcells \ K
    have hK'closed : ∀ x ∈ F, (dualEnds x).1 ∈ K' ↔ (dualEnds x).2 ∈ K' := fun x hx => by
      simp only [K', Finset.mem_sdiff, (hV x hx).1, (hV x hx).2, true_and, not_iff_not]; exact hKclosed x hx
    have hhs := handshaking_zmod2 hV hK'closed (fun z hz x _ => mem_dualEnds_iff z x (mem_dcells.1 (Finset.mem_sdiff.1 hz).1).2)
      (fun x _ => dualEnds_ne x)
    have hsum : (∑ z ∈ K', ∑ x ∈ corners z, ind F x) = 1 := by
      have hterm : ∀ z ∈ K', (∑ x ∈ corners z, ind F x) = if z = v'.1 then 1 else 0 := fun z hz => by
        obtain ⟨hzd, hznK⟩ := Finset.mem_sdiff.1 hz
        have hzc := mem_cells.1 (mem_dcells.1 hzd).1
        have hnotbd : ¬ (z.1 = R.x0 ∨ z.1 = R.x0 + R.w) := fun hzb => by
          obtain ⟨z₀, hz₀K, hz₀b⟩ := hbd
          obtain ⟨hz₀d, _, hSz₀⟩ := Finset.mem_filter.1 hz₀K
          have hwire : S.r ⟨z₀, hz₀d⟩ ⟨z, hzd⟩ := FK.boundary_component R.dG R.dualBC (cfgOf R.dData F) (Or.inr ⟨hz₀b, hzb⟩)
          exact hznK (Finset.mem_filter.2 ⟨hzd, hzd, S.trans hSz₀ hwire⟩)
        have hzu : z ≠ u'.1 := fun h => hznK (h ▸ huK)
        rw [hdegF z hzd (by omega) (by omega), if_neg hzu, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [K', v'.2, hvK]
    rw [hsum] at hhs; exact one_ne_zero hhs
  · -- `K` has NO left/right cells, so `u'` is the UNIQUE odd vertex in `K`!
    have hhs := handshaking_zmod2 hV hKclosed (fun z hz x _ => mem_dualEnds_iff z x (mem_dcells.1 (Finset.mem_filter.1 hz).1).2)
      (fun x _ => dualEnds_ne x)
    have hsum : (∑ z ∈ K, ∑ x ∈ corners z, ind F x) = 1 := by
      have hterm : ∀ z ∈ K, (∑ x ∈ corners z, ind F x) = if z = u'.1 then 1 else 0 := fun z hz => by
        have hzd : z ∈ R.dcells := (Finset.mem_filter.1 hz).1
        have hzc := mem_cells.1 (mem_dcells.1 hzd).1
        have hnotbd : ¬ (z.1 = R.x0 ∨ z.1 = R.x0 + R.w) := fun hzb => hbd ⟨z, hz, hzb⟩
        have hzv : z ≠ v'.1 := fun h => hvK (h ▸ hz)
        rw [hdegF z hzd (by omega) (by omega), if_neg hzv, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [huK]
    rw [hsum] at hhs; exact one_ne_zero hhs

/-- Hex theorem: if there is no vertical primal crossing, there is a horizontal dual crossing. -/
lemma hex (hh : 0 < R.h) (hw : 0 < R.w) (C : FK.Configuration R.pG) (hC : C ∉ R.crossP) :
    cfgOf R.dData (R.inner \ openMedials R.pData C) ∈ R.crossD := by
  let A := openMedials R.pData C
  have hAC : cfgOf R.pData A = C := cfgOf_openMedials R.pData C
  let W : Finset Cell := R.pcells.filter fun x => ∃ hx : x ∈ R.pcells,
    ∃ b : R.pcells, b.1.2 = R.y0 ∧ FK.ActualConnected R.pG C b ⟨x, hx⟩
  let F := R.inner.filter fun m => ((primalEnds m).1 ∈ W) ≠ ((primalEnds m).2 ∈ W)
  have hbotW : ∀ b : R.pcells, b.1.2 = R.y0 → b.1 ∈ W := fun b hb =>
    Finset.mem_filter.2 ⟨b.2, b.2, b, hb, .refl _⟩
  have htopW : ∀ t : R.pcells, t.1.2 = R.y0 + R.h → t.1 ∉ W := fun t ht htW => by
    obtain ⟨_, _, b, hb, hconn⟩ := Finset.mem_filter.1 htW
    exact hC ⟨b, t, hb, ht, hconn⟩
  have hsepW : ∀ a b : R.pcells, R.sepRel a b → (a.1 ∈ W ↔ b.1 ∈ W) := by
    rintro a b (rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rfl
    · simp [hbotW a ha, hbotW b hb]
    · simp [htopW a ha, htopW b hb]
  have hFsub : F ⊆ R.inner \ A := fun m hm => by
    obtain ⟨hmi, hdiff⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_sdiff.2 ⟨hmi, fun hmA => ?_⟩
    have hmem := R.pData.mem m hmi
    have hadj : (FK.openGraph R.pG C).Adj ⟨(primalEnds m).1, hmem.1⟩ ⟨(primalEnds m).2, hmem.2⟩ := by
      rw [← hAC]; exact (openGraph_adj_cfgOf R.pData).2 ⟨fun h => primalEnds_ne m (congrArg Subtype.val h),
        m, Finset.mem_inter.2 ⟨hmA, hmi⟩, Or.inl rfl⟩
    have hiff : (primalEnds m).1 ∈ W ↔ (primalEnds m).2 ∈ W := by
      simp only [W, Finset.mem_filter, hmem.1, hmem.2, true_and, exists_true_left]
      exact ⟨fun ⟨b, hb, hc⟩ => ⟨b, hb, hc.trans hadj.reachable⟩, fun ⟨b, hb, hc⟩ => ⟨b, hb, hc.trans hadj.symm.reachable⟩⟩
    exact hdiff (propext hiff)
  -- Sum of `F`-degrees on the left column `x = x0` is `1` (telescoping along the zigzag `(x0+1, y0+1..y0+h)`):
  have hleftSum : (∑ z ∈ R.dcells.filter (fun z => z.1 = R.x0), ∑ m ∈ corners z, ind F m) = 1 := by
    let Mleft := (Finset.Icc (R.y0 + 1) (R.y0 + R.h)).image fun b => (R.x0 + 1, b)
    have hbi : (∑ z ∈ R.dcells.filter (fun z => z.1 = R.x0), ∑ m ∈ corners z, ind F m) =
        ∑ m ∈ Mleft, ind F m := by
      have h1 : ∀ z ∈ R.dcells.filter (fun z => z.1 = R.x0),
          (∑ m ∈ corners z, ind F m) = ∑ m ∈ Mleft, if m ∈ corners z then ind F m else 0 := fun z hz => by
        obtain ⟨hzd, hzx⟩ := Finset.mem_filter.1 hz
        have hzc := mem_cells.1 (mem_dcells.1 hzd).1
        rw [← Finset.sum_filter]
        refine (Finset.sum_subset (fun m hm => (Finset.mem_filter.1 hm).2) fun m hm hnot => ?_).symm
        by_contra hne; unfold ind at hne
        have hmF : m ∈ F := by by_contra h; simp [h] at hne
        have hmi := mem_inner.1 (Finset.mem_filter.1 hmF).1
        have hmc : m ∈ corners z := hm
        unfold corners at hmc; simp only [Finset.mem_insert, Finset.mem_singleton] at hmc
        refine hnot (Finset.mem_filter.2 ⟨?_, hm⟩)
        unfold Mleft; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨m.2, ⟨by omega, by omega⟩, by ext <;> rcases hmc with rfl | rfl | rfl | rfl <;> dsimp at hmi ⊢ <;> omega⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
      have hbi' := Finset.mem_Icc.1 hb
      -- Unique `z ∈ dcells` with `z.1 = R.x0` having `(R.x0 + 1, b) ∈ corners z`:
      let z0 : Cell := if (R.x0 + 1 + b) % 2 = 0 then (R.x0, b) else (R.x0, b - 1)
      have hz0 : z0 ∈ R.dcells.filter (fun z => z.1 = R.x0) := by
        refine Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 ?_, ?_⟩, ?_⟩
        · dsimp [z0]; split_ifs <;> dsimp <;> omega
        · dsimp [z0]; split_ifs <;> (unfold IsPrimal; dsimp; omega)
        · dsimp [z0]; split_ifs <;> rfl
      have huniq : ∀ z ∈ R.dcells.filter (fun z => z.1 = R.x0), ((R.x0 + 1, b) ∈ corners z ↔ z = z0) := fun z hz => by
        obtain ⟨hzd, hzx⟩ := Finset.mem_filter.1 hz
        have hnp : ¬ IsPrimal z := (mem_dcells.1 hzd).2
        unfold corners IsPrimal at *; dsimp [z0]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        split_ifs <;> dsimp <;> omega
      have hsumz : (∑ z ∈ R.dcells.filter (fun z => z.1 = R.x0), if (R.x0 + 1, b) ∈ corners z then ind F (R.x0 + 1, b) else 0) =
          ∑ z ∈ R.dcells.filter (fun z => z.1 = R.x0), if z = z0 then ind F (R.x0 + 1, b) else 0 :=
        Finset.sum_congr rfl fun z hz => by simp only [huniq z hz]
      rw [hsumz, Finset.sum_ite_eq' (R.dcells.filter fun z => z.1 = R.x0) z0 (fun _ => ind F (R.x0 + 1, b))]
      exact ite_eq_left_iff.2 fun h => absurd hz0 h
    rw [hbi]
    -- Evaluate `∑ m ∈ Mleft, ind F m` by telescoping!
    rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
    let p : ℤ → Cell := fun k => if (R.x0 + k) % 2 = 0 then (R.x0, k) else (R.x0 + 1, k)
    have htele : ∀ b ∈ Finset.Icc (R.y0 + 1) (R.y0 + R.h),
        ind F (R.x0 + 1, b) = (if p b ∈ W then (1 : ZMod 2) else 0) + (if p (b - 1) ∈ W then 1 else 0) := fun b hb => by
      have hb' := Finset.mem_Icc.1 hb
      have hmi : (R.x0 + 1, b) ∈ R.inner := mem_inner.2 (by dsimp; omega)
      unfold ind F; simp only [Finset.mem_filter, hmi, true_and]
      have hend : primalEnds (R.x0 + 1, b) = (p b, p (b - 1)) ∨ primalEnds (R.x0 + 1, b) = (p (b - 1), p b) := by
        unfold primalEnds p; by_cases h : (R.x0 + 1 + b) % 2 = 0
        · left; have h1 : ¬ (R.x0 + b) % 2 = 0 := by omega
          have h2 : (R.x0 + (b - 1)) % 2 = 0 := by omega
          simp only [h, h1, h2, ↓reduceIte]; ext <;> dsimp <;> omega
        · left; have h1 : (R.x0 + b) % 2 = 0 := by omega
          have h2 : ¬ (R.x0 + (b - 1)) % 2 = 0 := by omega
          simp only [h, h1, h2, ↓reduceIte]; ext <;> dsimp <;> omega
      rcases hend with he | he <;> rw [he] <;>
        (by_cases h1 : p b ∈ W <;> by_cases h2 : p (b - 1) ∈ W <;> simp [h1, h2]; decide)
    rw [Finset.sum_congr rfl htele]
    -- Induction on `R.h` for telescoping sum over `Icc (R.y0 + 1) (R.y0 + k)`:
    have hsumT : ∀ k : ℕ, (∑ b ∈ Finset.Icc (R.y0 + 1) (R.y0 + k),
        ((if p b ∈ W then (1 : ZMod 2) else 0) + (if p (b - 1) ∈ W then 1 else 0))) =
        (if p (R.y0 + k) ∈ W then (1 : ZMod 2) else 0) + (if p R.y0 ∈ W then 1 else 0) := by
      intro k; induction k with
      | zero =>
        rw [Finset.Icc_eq_empty (by omega : ¬ R.y0 + 1 ≤ R.y0 + (0 : ℕ)), Finset.sum_empty]
        simp only [Nat.cast_zero, add_zero]
        by_cases h : p R.y0 ∈ W <;> simp [h]; decide
      | succ k ih =>
        rw [show Finset.Icc (R.y0 + 1) (R.y0 + ↑(k + 1)) = insert (R.y0 + ↑(k + 1)) (Finset.Icc (R.y0 + 1) (R.y0 + k)) by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        have hsub : R.y0 + ↑(k + 1) - 1 = R.y0 + k := by omega
        rw [hsub]
        generalize (if p (R.y0 + ↑(k + 1)) ∈ W then (1 : ZMod 2) else 0) = a
        generalize (if p (R.y0 + k) ∈ W then (1 : ZMod 2) else 0) = b
        generalize (if p R.y0 ∈ W then (1 : ZMod 2) else 0) = c
        revert a b c; decide
    rw [hsumT R.h]
    have hp0 : p R.y0 ∈ W := hbotW ⟨p R.y0, mem_pcells.2 ⟨mem_cells.2 (by dsimp [p]; split_ifs <;> dsimp <;> omega),
      by unfold IsPrimal; dsimp [p]; split_ifs <;> dsimp <;> omega⟩⟩ (by dsimp [p]; split_ifs <;> rfl)
    have hph : p (R.y0 + R.h) ∉ W := htopW ⟨p (R.y0 + R.h), mem_pcells.2 ⟨mem_cells.2 (by dsimp [p]; split_ifs <;> dsimp <;> omega),
      by unfold IsPrimal; dsimp [p]; split_ifs <;> dsimp <;> omega⟩⟩ (by dsimp [p]; split_ifs <;> rfl)
    simp [hp0, hph]
  -- Handshaking on `L` = all dual cells reachable from the left column in `F`:
  let L : Finset Cell := R.dcells.filter fun z => ∃ z0 ∈ R.dcells, z0.1 = R.x0 ∧ Relation.ReflTransGen (StepRel dualEnds F) z0 z
  have hLclosed : ∀ m ∈ F, (dualEnds m).1 ∈ L ↔ (dualEnds m).2 ∈ L := fun m hm => by
    have hmem := R.dData.mem m (Finset.mem_filter.1 hm).1
    simp only [L, Finset.mem_filter, hmem.1, hmem.2, true_and]
    exact ⟨fun ⟨z0, hz0, hz0x, hr⟩ => ⟨z0, hz0, hz0x, hr.tail ⟨m, hm, .inl rfl⟩⟩,
           fun ⟨z0, hz0, hz0x, hr⟩ => ⟨z0, hz0, hz0x, hr.tail ⟨m, hm, .inr rfl⟩⟩⟩
  have hhs := handshaking_zmod2 (fun m hm => R.dData.mem m (Finset.mem_filter.1 hm).1) hLclosed
    (fun z hz m _ => mem_dualEnds_iff z m (mem_dcells.1 (Finset.mem_filter.1 hz).1).2) (fun m _ => dualEnds_ne m)
  by_contra hnoCross
  -- If no right-column dual cell is in `L`, then every `z ∈ L` has `z.1 = R.x0` or `R.x0 < z.1 < R.x0 + R.w`, so `∑_{z ∈ L} deg_F z = 1 ≠ 0`!
  have hnoR : ∀ z ∈ L, z.1 ≠ R.x0 + R.w := fun z hz hzr => by
    obtain ⟨hzd, z0, hz0d, hz0x, hr⟩ := Finset.mem_filter.1 hz
    exact hnoCross ⟨⟨z0, hz0d⟩, ⟨z, hzd⟩, hz0x, hzr,
      (actualConnected_cfgOf_iff R.dData Finset.sdiff_subset).2
        (Relation.ReflTransGen.mono (fun _ _ h => stepRel_mono hFsub h) _ _ hr)⟩
  have hsplit : (∑ z ∈ L, ∑ m ∈ corners z, ind F m) =
      (∑ z ∈ R.dcells.filter (fun z => z.1 = R.x0), ∑ m ∈ corners z, ind F m) := by
    have hsub : R.dcells.filter (fun z => z.1 = R.x0) ⊆ L := fun z hz => by
      obtain ⟨hzd, hzx⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzd, z, hzd, hzx, .refl⟩
    refine (Finset.sum_subset hsub fun z hzL hnot => ?_).symm
    have hzd := (Finset.mem_filter.1 hzL).1
    have hzc := mem_cells.1 (mem_dcells.1 hzd).1
    have hzx : z.1 ≠ R.x0 := fun h => hnot (Finset.mem_filter.2 ⟨hzd, h⟩)
    exact R.cdeg_primalCut_eq_zero hsepW hzd (by omega) (by have := hnoR z hzL; omega)
  rw [hsplit, hleftSum] at hhs; exact one_ne_zero hhs

/-! ## 4. Euler relation, self-duality, rotation, wiring comparison, and `crossing_ge` -/

noncomputable def kP (A : Finset Cell) : ℕ := FK.componentCount R.pG R.sepBC (cfgOf R.pData A)
noncomputable def kD (A : Finset Cell) : ℕ := FK.componentCount R.dG R.dualBC (cfgOf R.dData (R.inner \ A))

lemma euler (A : Finset Cell) (hA : A ⊆ R.inner) :
    (R.kD A : ℤ) - R.kP A - A.card = (R.kD ∅ : ℤ) - R.kP ∅ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert m A₀ hmA ih =>
    have hA₀ : A₀ ⊆ R.inner := fun x hx => hA (Finset.mem_insert_of_mem hx)
    have hm : m ∈ R.inner := hA (Finset.mem_insert_self _ _)
    have hmem := R.pData.mem m hm; have hmem' := R.dData.mem m hm
    let u : R.pcells := ⟨(primalEnds m).1, hmem.1⟩; let v : R.pcells := ⟨(primalEnds m).2, hmem.2⟩
    let u' : R.dcells := ⟨(dualEnds m).1, hmem'.1⟩; let v' : R.dcells := ⟨(dualEnds m).2, hmem'.2⟩
    have hD₁ : insert m (R.inner \ insert m A₀) = R.inner \ A₀ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]; by_cases h : x = m <;> simp [h, hm, hmA]
    have hcard : (insert m A₀).card = A₀.card + 1 := Finset.card_insert_of_notMem hmA
    have hstep : (R.kD (insert m A₀) : ℤ) - R.kP (insert m A₀) - (insert m A₀).card =
        R.kD A₀ - R.kP A₀ - A₀.card := by
      by_cases hrelP : (FK.componentSetoid R.pG R.sepBC (cfgOf R.pData A₀)).r u v
      · have hP : R.kP (insert m A₀) = R.kP A₀ := by
          unfold kP; rw [cfgOf_insert R.pData A₀ hm, endEdgeEquiv_eq R.pData hm u v rfl rfl]
          exact FK.componentCount_insert_eq_of_related R.sepBC _ (endGraph_adj_of_mem R.pData hm u v rfl rfl) hrelP
        have hnD := R.exclusion hA₀ hm hmA u v rfl rfl u' v' rfl rfl hrelP
        have hD : R.kD A₀ + 1 = R.kD (insert m A₀) := by
          unfold kD; rw [← hD₁, cfgOf_insert R.dData _ hm, endEdgeEquiv_eq R.dData hm u' v' rfl rfl]
          exact FK.componentCount_insert_of_not_related R.dualBC _ (endGraph_adj_of_mem R.dData hm u' v' rfl rfl) hnD
        rw [hcard]; push_cast; omega
      · have hP : R.kP (insert m A₀) + 1 = R.kP A₀ := by
          unfold kP; rw [cfgOf_insert R.pData A₀ hm, endEdgeEquiv_eq R.pData hm u v rfl rfl]
          exact FK.componentCount_insert_of_not_related R.sepBC _ (endGraph_adj_of_mem R.pData hm u v rfl rfl) hrelP
        have hrelD := R.existence hA₀ hm u v rfl rfl u' v' rfl rfl hrelP
        have hD : R.kD A₀ = R.kD (insert m A₀) := by
          unfold kD; rw [← hD₁, cfgOf_insert R.dData _ hm, endEdgeEquiv_eq R.dData hm u' v' rfl rfl]
          exact FK.componentCount_insert_eq_of_related R.dualBC _ (endGraph_adj_of_mem R.dData hm u' v' rfl rfl) hrelD
        rw [hcard]; push_cast; omega
    rw [hstep, ih hA₀]

end Rect

noncomputable def critParams (q : Set.Ici (1 : ℝ)) : FK.Parameters where
  val := q.val
  property := q.property
  edgeProbability := ⟨(rcCriticalParameter q).val,
    div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one q.property)) (by positivity),
    (div_lt_one (by positivity)).2 (by linarith [Real.sqrt_nonneg q.val])⟩

namespace Rect
variable (R : Rect)

noncomputable def dualEquiv : FK.Configuration R.pG ≃ FK.Configuration R.dG where
  toFun C := cfgOf R.dData (R.inner \ openMedials R.pData C)
  invFun D := cfgOf R.pData (R.inner \ openMedials R.dData D)
  left_inv C := by dsimp; rw [openMedials_cfgOf R.dData _ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self (openMedials_subset R.pData C), cfgOf_openMedials]
  right_inv D := by dsimp; rw [openMedials_cfgOf R.pData _ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self (openMedials_subset R.dData D), cfgOf_openMedials]

lemma measure_preimage_dualEquiv (q : Set.Ici (1 : ℝ)) (S : Set (FK.Configuration R.dG)) :
    FK.measure R.pG (critParams q) R.sepBC (R.dualEquiv ⁻¹' S) =
      FK.measure R.dG (critParams q) R.dualBC S := by
  let : Fintype R.pG.edgeSet := Fintype.ofFinite _
  let : Fintype R.dG.edgeSet := Fintype.ofFinite _
  have hweight : ∀ C : FK.Configuration R.pG,
      FK.weight R.pG (critParams q) R.sepBC C * FK.weight R.dG (critParams q) R.dualBC (cfgOf R.dData R.inner) =
      FK.weight R.pG (critParams q) R.sepBC (cfgOf R.pData ∅) * FK.weight R.dG (critParams q) R.dualBC (R.dualEquiv C) := fun C => by
    let A := openMedials R.pData C
    have hA : A ⊆ R.inner := openMedials_subset R.pData C
    have hE := R.euler A hA
    have hq : 0 < q.val := lt_of_lt_of_le zero_lt_one q.property
    set s := Real.sqrt q.val
    have hss : s ^ 2 = q.val := Real.sq_sqrt hq.le
    set p := FK.edgeParameter (critParams q); set t := 1 - p
    have hp : p = s * t := by change Real.sqrt q.val / (1 + Real.sqrt q.val) = s * (1 - Real.sqrt q.val / (1 + Real.sqrt q.val)); field_simp; ring
    have hcard : A.card ≤ R.inner.card := Finset.card_le_card hA
    obtain ⟨b, hb⟩ : ∃ b, R.inner.card = A.card + b := ⟨R.inner.card - A.card, by omega⟩
    have hnat : R.kD A + R.kP ∅ = R.kP A + A.card + R.kD ∅ := by omega
    unfold kP kD at hnat; rw [Finset.sdiff_empty] at hnat
    show FK.weight R.pG (critParams q) R.sepBC C * _ = _
    conv_lhs => rw [← cfgOf_openMedials R.pData C]
    unfold dualEquiv FK.weight
    simp only [Equiv.coe_fn_mk]
    rw [card_endEdgeSet R.pData, card_endEdgeSet R.dData, card_cfgOf R.pData A hA,
      card_cfgOf R.pData ∅ (Finset.empty_subset _), card_cfgOf R.dData _ Finset.sdiff_subset,
      card_cfgOf R.dData R.inner (Finset.Subset.refl _), Finset.card_sdiff_of_subset hA]
    simp only [Finset.card_empty, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, one_mul]
    rw [show (critParams q).val = q.val from rfl, hb, show A.card + b - A.card = b by omega,
      show A.card + b - b = A.card by omega]
    change p ^ A.card * t ^ b * q.val ^ _ * (p ^ (A.card + b) * q.val ^ _) =
      t ^ (A.card + b) * q.val ^ _ * (p ^ b * t ^ A.card * q.val ^ _)
    rw [hp, ← hss]
    set kPA := FK.componentCount R.pG R.sepBC (cfgOf R.pData A)
    set kP0 := FK.componentCount R.pG R.sepBC (cfgOf R.pData ∅)
    set kDA := FK.componentCount R.dG R.dualBC (cfgOf R.dData (R.inner \ A))
    set kD0 := FK.componentCount R.dG R.dualBC (cfgOf R.dData R.inner)
    have hpow : (s ^ 2) ^ kP0 * (s ^ 2) ^ kDA = (s ^ 2) ^ kPA * (s ^ 2) ^ kD0 * s ^ (2 * A.card) := by
      rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    calc (s * t) ^ A.card * t ^ b * (s ^ 2) ^ kPA * ((s * t) ^ (A.card + b) * (s ^ 2) ^ kD0)
        = (s ^ 2) ^ kPA * (s ^ 2) ^ kD0 * s ^ (2 * A.card) * (t ^ (A.card + b) * (s * t) ^ b * t ^ A.card) := by ring
      _ = t ^ (A.card + b) * (s ^ 2) ^ kP0 * ((s * t) ^ b * t ^ A.card * (s ^ 2) ^ kDA) := by rw [← hpow]; ring
  have hZ : FK.partitionFunction R.pG (critParams q) R.sepBC * FK.weight R.dG (critParams q) R.dualBC (cfgOf R.dData R.inner) =
      FK.weight R.pG (critParams q) R.sepBC (cfgOf R.pData ∅) * FK.partitionFunction R.dG (critParams q) R.dualBC := by
    unfold FK.partitionFunction FK.FiniteProbability.partition
    rw [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp R.dualEquiv]
    exact Finset.sum_congr rfl fun C _ => hweight C
  have hprob : ∀ C, FK.configurationProbability R.pG (critParams q) R.sepBC C =
      FK.configurationProbability R.dG (critParams q) R.dualBC (R.dualEquiv C) := fun C => by
    unfold FK.configurationProbability
    have hZP := (FK.partitionFunction_pos R.pG (critParams q) R.sepBC).ne'
    have hZD := (FK.partitionFunction_pos R.dG (critParams q) R.dualBC).ne'
    have hwP := (FK.weight_pos R.pG (critParams q) R.sepBC (cfgOf R.pData ∅)).ne'
    have hwD := (FK.weight_pos R.dG (critParams q) R.dualBC (cfgOf R.dData R.inner)).ne'
    rw [div_eq_div_iff hZP hZD]
    have h1 := hweight C
    have h2 := hZ
    exact mul_right_cancel₀ hwD (by
      linear_combination FK.partitionFunction R.dG (critParams q) R.dualBC * h1 -
        FK.weight R.dG (critParams q) R.dualBC (R.dualEquiv C) * h2)
  have hlaw : PMF.map R.dualEquiv (FK.law R.pG (critParams q) R.sepBC) = FK.law R.dG (critParams q) R.dualBC := by
    ext D; simp only [PMF.map_apply, FK.law_apply, tsum_fintype]
    rw [Finset.sum_eq_single (R.dualEquiv.symm D)]
    · simp [hprob]
    · intro C _ hne
      have hne' : D ≠ R.dualEquiv C := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      simp [hne']
    · simp
  change (FK.law R.pG (critParams q) R.sepBC).toMeasure (R.dualEquiv ⁻¹' S) = (FK.law R.dG (critParams q) R.dualBC).toMeasure S
  rw [← hlaw, ← PMF.toMeasure_map _ _ measurable_from_top,
    MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

/-- Quarter turn of an odd square maps `dG` isomorphically onto `pG`, sending `dualBC` to `togBC` and `crossD` to `crossP`. -/
def rot (c : Cell) : Cell := (R.x0 + (c.2 - R.y0), R.y0 + R.w - (c.1 - R.x0))
def rotInv (c : Cell) : Cell := (R.x0 + R.w - (c.2 - R.y0), R.y0 + (c.1 - R.x0))
def rotMed (m : Cell) : Cell := (R.x0 + (m.2 - R.y0), R.y0 + R.w + 1 - (m.1 - R.x0))
def rotMedInv (m : Cell) : Cell := (R.x0 + R.w + 1 - (m.2 - R.y0), R.y0 + (m.1 - R.x0))

def rotIso (hsq : R.w = R.h) (hodd : R.w % 2 = 1) : R.dG ≃g R.pG where
  toFun z := ⟨R.rot z.1, by
    have hz := mem_cells.1 (mem_dcells.1 z.2).1; have hzd := (mem_dcells.1 z.2).2
    have hw : (R.w : ℤ) = R.h := by exact_mod_cast hsq
    exact mem_pcells.2 ⟨mem_cells.2 (by dsimp [rot]; omega), by unfold IsPrimal at *; dsimp [rot]; omega⟩⟩
  invFun c := ⟨R.rotInv c.1, by
    have hc := mem_cells.1 (mem_pcells.1 c.2).1; have hcp := (mem_pcells.1 c.2).2
    have hw : (R.w : ℤ) = R.h := by exact_mod_cast hsq
    exact mem_dcells.2 ⟨mem_cells.2 (by dsimp [rotInv]; omega), by unfold IsPrimal at *; dsimp [rotInv]; omega⟩⟩
  left_inv z := Subtype.ext (by ext <;> dsimp [rot, rotInv] <;> ring)
  right_inv c := Subtype.ext (by ext <;> dsimp [rot, rotInv] <;> ring)
  map_rel_iff' := by
    intro a b; have hw : (R.w : ℤ) = R.h := by exact_mod_cast hsq
    have hrot : ∀ m : Cell, (R.rot (dualEnds m).1 = (primalEnds (R.rotMed m)).1 ∧ R.rot (dualEnds m).2 = (primalEnds (R.rotMed m)).2) ∨
        (R.rot (dualEnds m).1 = (primalEnds (R.rotMed m)).2 ∧ R.rot (dualEnds m).2 = (primalEnds (R.rotMed m)).1) := fun m => by
      unfold rot rotMed dualEnds primalEnds; split_ifs <;> simp only [Prod.ext_iff, true_and] at * <;> omega
    have hmed : ∀ m ∈ R.inner, R.rotMed m ∈ R.inner := fun m hm => by rw [mem_inner] at hm ⊢; dsimp [rotMed]; omega
    have hmedInv : ∀ m ∈ R.inner, R.rotMedInv m ∈ R.inner := fun m hm => by rw [mem_inner] at hm ⊢; dsimp [rotMedInv]; omega
    have hrr : ∀ m, R.rotMed (R.rotMedInv m) = m := fun m => by ext <;> dsimp [rotMed, rotMedInv] <;> ring
    have hri : ∀ c, R.rotInv (R.rot c) = c := fun c => by ext <;> dsimp [rot, rotInv] <;> ring
    have hinj : Function.Injective R.rot := fun x y h => by rw [← hri x, ← hri y, h]
    constructor
    · rintro ⟨hne, ⟨m', hm', he⟩ | ⟨m', hm', he⟩⟩
      · refine ⟨fun h => hne (Subtype.ext (congrArg R.rot (congrArg Subtype.val h))), ?_⟩
        have hm := hmedInv m' hm'; have hr := hrot (R.rotMedInv m'); rw [hrr] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨R.rotMedInv m', hm, Prod.ext (hinj (h1.trans (congrArg Prod.fst he))) (hinj (h2.trans (congrArg Prod.snd he)))⟩
        · right; exact ⟨R.rotMedInv m', hm, Prod.ext (hinj (h1.trans (congrArg Prod.snd he))) (hinj (h2.trans (congrArg Prod.fst he)))⟩
      · refine ⟨fun h => hne (Subtype.ext (congrArg R.rot (congrArg Subtype.val h))), ?_⟩
        have hm := hmedInv m' hm'; have hr := hrot (R.rotMedInv m'); rw [hrr] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨R.rotMedInv m', hm, Prod.ext (hinj (h1.trans (congrArg Prod.fst he))) (hinj (h2.trans (congrArg Prod.snd he)))⟩
        · left; exact ⟨R.rotMedInv m', hm, Prod.ext (hinj (h1.trans (congrArg Prod.snd he))) (hinj (h2.trans (congrArg Prod.fst he)))⟩
    · rintro ⟨hne, ⟨m, hm, he⟩ | ⟨m, hm, he⟩⟩
      · refine ⟨fun h => hne (Subtype.ext (hinj (congrArg Subtype.val h))), ?_⟩
        rcases hrot m with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨R.rotMed m, hmed m hm, Prod.ext (h1.symm.trans (congrArg R.rot (congrArg Prod.fst he))) (h2.symm.trans (congrArg R.rot (congrArg Prod.snd he)))⟩
        · right; exact ⟨R.rotMed m, hmed m hm, Prod.ext (h2.symm.trans (congrArg R.rot (congrArg Prod.snd he))) (h1.symm.trans (congrArg R.rot (congrArg Prod.fst he)))⟩
      · refine ⟨fun h => hne (Subtype.ext (hinj (congrArg Subtype.val h))), ?_⟩
        rcases hrot m with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨R.rotMed m, hmed m hm, Prod.ext (h1.symm.trans (congrArg R.rot (congrArg Prod.fst he))) (h2.symm.trans (congrArg R.rot (congrArg Prod.snd he)))⟩
        · left; exact ⟨R.rotMed m, hmed m hm, Prod.ext (h2.symm.trans (congrArg R.rot (congrArg Prod.snd he))) (h1.symm.trans (congrArg R.rot (congrArg Prod.fst he)))⟩

/-- **Mixed-boundary square crossing**: for an odd square board at `p_c(q)` with bottom and top
rows wired separately and sides free, `P(crossP) ≥ 1 / (1 + q)`. -/
theorem crossing_ge (q : Set.Ici (1 : ℝ)) (hs : R.w = R.h) (hodd : R.w % 2 = 1) (hw : 0 < R.w) :
    1 / (1 + q.val) ≤ (FK.measure R.pG (critParams q) R.sepBC R.crossP).toReal := by
  let : Fintype R.pG.edgeSet := Fintype.ofFinite _
  let : Fintype R.dG.edgeSet := Fintype.ofFinite _
  have hh : 0 < R.h := hs ▸ hw
  have hq : 0 < q.val := lt_of_lt_of_le zero_lt_one q.property
  have hwi : (R.w : ℤ) = R.h := by exact_mod_cast hs
  -- Step 1: `FK.measure dG dualBC crossD = FK.measure pG togBC crossP` via `rotIso`
  have hrotM : FK.measure R.dG (critParams q) R.dualBC R.crossD = FK.measure R.pG (critParams q) R.togBC R.crossP := by
    have hpart : (FK.boundaryConditionIso (R.rotIso hs hodd) R.dualBC).partition = R.togBC.partition := by
      apply Setoid.ext; intro a b
      have key : ∀ c : R.pcells, (((R.rotIso hs hodd).symm c).1.1 = R.x0 ∨ ((R.rotIso hs hodd).symm c).1.1 = R.x0 + R.w) ↔
          (c.1.2 = R.y0 ∨ c.1.2 = R.y0 + R.h) := fun c => by
        change (R.rotInv c.1).1 = R.x0 ∨ (R.rotInv c.1).1 = R.x0 + R.w ↔ c.1.2 = R.y0 ∨ c.1.2 = R.y0 + R.h
        unfold rotInv; dsimp; omega
      change ((R.rotIso hs hodd).symm a = (R.rotIso hs hodd).symm b ∨
          ((((R.rotIso hs hodd).symm a).1.1 = R.x0 ∨ ((R.rotIso hs hodd).symm a).1.1 = R.x0 + R.w) ∧
           (((R.rotIso hs hodd).symm b).1.1 = R.x0 ∨ ((R.rotIso hs hodd).symm b).1.1 = R.x0 + R.w))) ↔ _
      constructor
      · rintro (h | ⟨h1, h2⟩); exacts [.inl ((R.rotIso hs hodd).symm.injective h), .inr ⟨(key a).1 h1, (key b).1 h2⟩]
      · rintro (h | ⟨h1, h2⟩); exacts [.inl (congrArg _ h), .inr ⟨(key a).2 h1, (key b).2 h2⟩]
    have hpre : R.crossD = (FK.configurationIso (R.rotIso hs hodd)) ⁻¹' R.crossP := by
      ext D; simp only [Set.mem_preimage, crossD, crossP, Set.mem_ofPred_eq]; constructor
      · rintro ⟨z, z', hz, hz', h⟩
        refine ⟨R.rotIso hs hodd z', R.rotIso hs hodd z, ?_, ?_, (FK.actualConnected_configurationIso _ _ _ _).2 h.symm⟩ <;>
        · change (R.rot _).2 = _; unfold rot; dsimp; omega
      · rintro ⟨u, v, hu, hv, h⟩
        refine ⟨(R.rotIso hs hodd).symm v, (R.rotIso hs hodd).symm u, ?_, ?_, ?_⟩
        · change (R.rotInv _).1 = _; unfold rotInv; dsimp; omega
        · change (R.rotInv _).1 = _; unfold rotInv; dsimp; omega
        · have := (FK.actualConnected_configurationIso (R.rotIso hs hodd) D ((R.rotIso hs hodd).symm v) ((R.rotIso hs hodd).symm u)).1
          rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at this; exact this h.symm
    have hlaw := FK.law_configurationIso_map (critParams q) (R.rotIso hs hodd) R.dualBC
    rw [FK.law_eq_of_boundary_partition_eq (critParams q) _ R.togBC hpart] at hlaw
    have hmap := congrArg PMF.toMeasure hlaw
    rw [← PMF.toMeasure_map _ _ measurable_from_top] at hmap
    rw [hpre]; change (FK.law R.dG (critParams q) R.dualBC).toMeasure _ = _
    rw [← MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
    exact congrArg (fun μ : MeasureTheory.Measure (FK.Configuration R.pG) => μ R.crossP) hmap
  -- Step 2: 1-step wiring comparison `measure pG togBC crossP ≤ q * measure pG sepBC crossP`
  let b₀ : R.pcells := ⟨if IsPrimal (R.x0, R.y0) then (R.x0, R.y0) else (R.x0 + 1, R.y0),
    mem_pcells.2 ⟨mem_cells.2 (by split_ifs <;> dsimp <;> omega), by split_ifs with h; exact h; unfold IsPrimal at *; dsimp at *; omega⟩⟩
  let t₀ : R.pcells := ⟨if IsPrimal (R.x0, R.y0 + R.h) then (R.x0, R.y0 + R.h) else (R.x0 + 1, R.y0 + R.h),
    mem_pcells.2 ⟨mem_cells.2 (by split_ifs <;> dsimp <;> omega), by split_ifs with h; exact h; unfold IsPrimal at *; dsimp at *; omega⟩⟩
  have hb₀ : b₀.1.2 = R.y0 := by dsimp [b₀]; split_ifs <;> rfl
  have ht₀ : t₀.1.2 = R.y0 + R.h := by dsimp [t₀]; split_ifs <;> rfl
  have hstep : ∀ A : FK.Configuration R.pG,
      FK.componentCount R.pG R.sepBC A ≤ FK.componentCount R.pG R.togBC A + 1 := fun A => by
    let S := FK.componentSetoid R.pG R.sepBC A
    let T := FK.componentSetoid R.pG R.togBC A
    let W : Setoid R.pcells := ⟨fun x y => S.r x y ∨ ((S.r x b₀ ∨ S.r x t₀) ∧ (S.r y b₀ ∨ S.r y t₀)),
      ⟨fun x => .inl (S.refl x), by rintro x y (h | ⟨h1, h2⟩); exacts [.inl (S.symm h), .inr ⟨h2, h1⟩],
       by rintro x y z (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
          · exact .inl (S.trans h1 h3)
          · exact .inr ⟨h3.imp (S.trans h1) (S.trans h1), h4⟩
          · exact .inr ⟨h1, h2.imp (S.trans (S.symm h3)) (S.trans (S.symm h3))⟩
          · exact .inr ⟨h1, h4⟩⟩⟩
    have hTW : T ≤ W := componentSetoid_le_of
      (fun a b hopen => .inl (FK.actualConnected_component R.pG R.sepBC A hopen.reachable))
      (fun a b hbc => by
        rcases hbc with rfl | ⟨ha, hb⟩
        · exact .inl (S.refl _)
        · refine .inr ⟨?_, ?_⟩
          · rcases ha with ha | ha; exacts [.inl (FK.boundary_component _ _ _ (.inr (.inl ⟨ha, hb₀⟩))), .inr (FK.boundary_component _ _ _ (.inr (.inr ⟨ha, ht₀⟩)))]
          · rcases hb with hb | hb; exacts [.inl (FK.boundary_component _ _ _ (.inr (.inl ⟨hb, hb₀⟩))), .inr (FK.boundary_component _ _ _ (.inr (.inr ⟨hb, ht₀⟩)))])
    have h1 : Nat.card (Quotient S) ≤ Nat.card (Quotient W) + 1 := by
      let qmap : Quotient S → Quotient W := Quotient.lift (Quotient.mk W) fun a b h => Quotient.sound (.inl h)
      have hsurj : Function.Surjective qmap := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨⟦x⟧, rfl⟩
      by_cases hbt : S.r b₀ t₀
      · have hinj : Function.Injective qmap := fun q₁ q₂ h => by
          obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
          refine Quotient.sound ?_; rcases Quotient.exact h with h' | ⟨ha, hb⟩
          · exact h'
          · rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact S.trans ha (S.symm hb)
            · exact S.trans (S.trans ha hbt) (S.symm hb)
            · exact S.trans (S.trans ha (S.symm hbt)) (S.symm hb)
            · exact S.trans ha (S.symm hb)
        rw [Nat.card_congr (Equiv.ofBijective qmap ⟨hinj, hsurj⟩)]; omega
      · -- Only the fiber of `⟦b₀⟧_W` has 2 elements (`⟦b₀⟧_S` and `⟦t₀⟧_S`); all other fibers are singletons!
        let f : Quotient S → Option (Quotient W) := fun x => if x = ⟦t₀⟧ then none else some (qmap x)
        have hf : Function.Injective f := fun q₁ q₂ h => by
          by_cases h1 : q₁ = ⟦t₀⟧ <;> by_cases h2 : q₂ = ⟦t₀⟧
          · exact h1.trans h2.symm
          · simp [f, h1, h2] at h
          · simp [f, h1, h2] at h
          · simp only [f, h1, h2, ↓reduceIte, Option.some.injEq] at h
            obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
            refine Quotient.sound ?_; rcases Quotient.exact h with h' | ⟨ha, hb⟩
            · exact h'
            · rcases ha with ha | ha
              · rcases hb with hb | hb; exact S.trans ha (S.symm hb); exact absurd (Quotient.sound hb) h2
              · exact absurd (Quotient.sound ha) h1
        have hle := Nat.card_le_card_of_injective f hf
        let : Fintype (Quotient S) := Fintype.ofFinite _
        let : Fintype (Quotient W) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at hle
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact hle
    have h2 : Nat.card (Quotient W) ≤ Nat.card (Quotient T) :=
      Nat.card_le_card_of_surjective (Quotient.lift (Quotient.mk W) fun a b h => Quotient.sound (hTW h))
        (fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨⟦x⟧, rfl⟩)
    dsimp [S, T] at h1 h2; unfold FK.componentCount; omega
  have heqC : ∀ A ∈ R.crossP, FK.componentCount R.pG R.togBC A = FK.componentCount R.pG R.sepBC A := fun A ⟨u, v, hu, hv, hc⟩ => by
    let S := FK.componentSetoid R.pG R.sepBC A
    have hbt : S.r b₀ t₀ := S.trans (FK.boundary_component _ _ _ (.inr (.inl ⟨hb₀, hu⟩)))
      (S.trans (FK.actualConnected_component _ _ _ hc) (FK.boundary_component _ _ _ (.inr (.inr ⟨hv, ht₀⟩))))
    have hST : FK.componentSetoid R.pG R.togBC A = S := le_antisymm
      (componentSetoid_le_of (fun _ _ hopen => FK.actualConnected_component _ _ _ hopen.reachable)
        (fun x y hbc => by
          rcases hbc with rfl | ⟨ha, hb⟩
          · exact S.refl _
          · have h1 : S.r x b₀ := by rcases ha with ha | ha; exact FK.boundary_component _ _ _ (.inr (.inl ⟨ha, hb₀⟩)); exact S.trans (FK.boundary_component _ _ _ (.inr (.inr ⟨ha, ht₀⟩))) (S.symm hbt)
            have h2 : S.r y b₀ := by rcases hb with hb | hb; exact FK.boundary_component _ _ _ (.inr (.inl ⟨hb, hb₀⟩)); exact S.trans (FK.boundary_component _ _ _ (.inr (.inr ⟨hb, ht₀⟩))) (S.symm hbt)
            exact S.trans h1 (S.symm h2)))
      (componentSetoid_le_of (fun _ _ hopen => FK.actualConnected_component _ _ _ hopen.reachable)
        (fun _ _ hbc => by
          rcases hbc with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (FK.componentSetoid _ _ _).refl _
          · exact FK.boundary_component _ _ _ (.inr ⟨.inl ha, .inl hb⟩)
          · exact FK.boundary_component _ _ _ (.inr ⟨.inr ha, .inr hb⟩)))
    unfold FK.componentCount; rw [hST]
  have hwire : (FK.measure R.pG (critParams q) R.togBC R.crossP).toReal ≤
      q.val * (FK.measure R.pG (critParams q) R.sepBC R.crossP).toReal := by
    have hw : ∀ A, FK.weight R.pG (critParams q) R.sepBC A ≤ q.val * FK.weight R.pG (critParams q) R.togBC A := fun A => by
      unfold FK.weight
      rw [show (critParams q).val = q.val from rfl]
      have h1 : q.val ^ FK.componentCount R.pG R.sepBC A ≤ q.val ^ (FK.componentCount R.pG R.togBC A + 1) :=
        pow_le_pow_right₀ q.property (hstep A)
      rw [pow_succ] at h1
      have hnn : 0 ≤ FK.edgeParameter (critParams q) ^ A.card * (1 - FK.edgeParameter (critParams q)) ^ (Nat.card R.pG.edgeSet - A.card) :=
        mul_nonneg (pow_nonneg (FK.edgeParameter_pos _).le _) (pow_nonneg (FK.one_sub_edgeParameter_pos _).le _)
      nlinarith
    have hZ : FK.partitionFunction R.pG (critParams q) R.sepBC ≤ q.val * FK.partitionFunction R.pG (critParams q) R.togBC := by
      unfold FK.partitionFunction FK.FiniteProbability.partition; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun A _ => hw A
    rw [FK.measure_toReal_eq_indicator_sum, FK.measure_toReal_eq_indicator_sum]
    have hkey : ∀ A, FK.configurationProbability R.pG (critParams q) R.togBC A * R.crossP.indicator (fun _ => (1 : ℝ)) A =
        (FK.partitionFunction R.pG (critParams q) R.sepBC / FK.partitionFunction R.pG (critParams q) R.togBC) *
          (FK.configurationProbability R.pG (critParams q) R.sepBC A * R.crossP.indicator (fun _ => (1 : ℝ)) A) := fun A => by
      by_cases hA : A ∈ R.crossP
      · simp only [Set.indicator_of_mem hA, mul_one]; unfold FK.configurationProbability FK.weight; rw [heqC A hA]
        field_simp [(FK.partitionFunction_pos R.pG (critParams q) R.sepBC).ne', (FK.partitionFunction_pos R.pG (critParams q) R.togBC).ne']
      · simp [Set.indicator_of_notMem hA]
    simp_rw [hkey]; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (FK.partitionFunction_pos R.pG (critParams q) R.togBC)).2 hZ)
      (Finset.sum_nonneg fun A _ => mul_nonneg (FK.configurationProbability_pos _ _ _ A).le (Set.indicator_nonneg (fun _ _ => zero_le_one) A))
  -- Step 3: Combine `1 - x = P(crossPᶜ) ≤ P(dualEquiv⁻¹' crossD) = P_dual(crossD) = P_tog(crossP) ≤ q * x`!
  set x := (FK.measure R.pG (critParams q) R.sepBC R.crossP).toReal
  have h1 : (FK.measure R.pG (critParams q) R.sepBC R.crossPᶜ).toReal = 1 - x := by
    have := MeasureTheory.measureReal_compl (μ := FK.measure R.pG (critParams q) R.sepBC) (s := R.crossP) MeasurableSpace.measurableSet_top
    simpa [MeasureTheory.Measure.real] using this
  have h2 : (FK.measure R.pG (critParams q) R.sepBC R.crossPᶜ).toReal ≤
      (FK.measure R.pG (critParams q) R.sepBC (R.dualEquiv ⁻¹' R.crossD)).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono fun C hC => R.hex hh hw C hC)
  rw [R.measure_preimage_dualEquiv q, hrotM] at h2
  rw [h1] at h2
  have h4 : 1 - x ≤ q.val * x := h2.trans hwire
  rw [div_le_iff₀ (by linarith)]; nlinarith

end Rect
end PottsDiscontinuity.TorusCrossing

