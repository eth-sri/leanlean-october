module

public import RequestProject.OrderUniversalDeck
public import RequestProject.ChamberZConnected
public import RequestProject.OrderThreeNormalization

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.PresModel
open Comb
/-!
# The generators of a presentation as loops of the poset model

This file constructs the first half of the marked comparison between a presentation and the
poset model `FiniteChains.PresModel.PresPos` of its presentation complex: the homomorphism

    `alphaHom : PresGroup ρ →* π₁(orderCx (PresPos w), ptBase)`

carrying the class of a generator to the loop of that generator.  What has to be proved for it
to exist is that the loop read off a relator word is null-homotopic in the model
(`FiniteChains.PresModel.htpy_wordLoop_nil`), and this is proved, not assumed: the attaching
circle of the relator is carried onto that loop by the cylinder (naturality homotopy
`FiniteChains.Comb.htpy_loop_mapPath_le`), and the attaching circle itself dies under the cone
point of the two-cell (`FiniteChains.Comb.htpy_nil_of_pathIn_le`).

Injectivity of `alphaHom` is proved in `RequestProject/PresPosetReading.lean` by constructing a
left inverse.
-/

variable {α J : Type u} (w : J → List (α × Bool))

/-! ### The attaching circle as a path -/

theorem isPath_circPath (j : J) : ∀ {m : ℕ}, m ≤ (w j).length →
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circPath w j m)
      (TCirc.pt w j 0 CPos.cor) (TCirc.pt w j (m % (w j).length) CPos.cor) := by
  intro m
  induction m with
  | zero =>
      aesop
  | succ m ih =>
      intro hm
      have hlt : m < _ := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hprev := ih (le_of_lt hlt)
      rw [(Nat.mod_eq_of_lt hlt)] at hprev
      exact isPath_append_iff.mpr ⟨_, hprev, by
        rw [segAt]
        aesop⟩

/-! ### The attaching circle lies under the two-cell -/

theorem pathIn_mapPath_segAt (j : J) {k : ℕ} (hk : k < (w j).length) :
    PathIn (fun x : PresPos w => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (segAt w j k)) := by
  rw [segAt, dif_pos hk]
  intro e he
  simp only [mapPath, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨g, hg, rfl⟩ := he
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨iCirc_le_apexOf w CPos.cor hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgR hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cor (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hk)), iCirc_le_apexOf w CPos.cedgR hk⟩

theorem pathIn_mapPath_circPath (j : J) : ∀ {m : ℕ}, m ≤ (w j).length →
    PathIn (fun x : PresPos w => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (circPath w j m)) := by
  intro m
  induction m <;> grind [PathIn, mapPath, circPath, pathIn_mapPath_segAt]

/-! ### The attaching circle is carried onto the loop of its word -/

theorem mapPath_segAt (j : J) {k : ℕ} (hk : k < (w j).length) :
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (segAt w j k)
      = letterLoop w (w j)[k] := by
  have hmid : iRose w (aFun w (TCirc.pt w j k CPos.cmid))
      = iRose w (Rose.mid (w j)[k].1) := by simp_all [aFun]
  have hL : iRose w (aFun w (TCirc.pt w j k CPos.cedgL))
      = iRose w (Rose.edg (w j)[k].1 (!(w j)[k].2)) := by simp_all [aFun]
  have hR : iRose w (aFun w (TCirc.pt w j k CPos.cedgR))
      = iRose w (Rose.edg (w j)[k].1 (w j)[k].2) := by simp_all [aFun]
  rw [segAt, dif_pos hk]
  show [ordPos ((iRose_aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
      ordPos ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))]
    = _
  rcases hpair : _[k] with ⟨i, b⟩
  cases b <;> aesop

theorem mapPath_circPath (j : J) : ∀ {m : ℕ}, m ≤ (w j).length →
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (circPath w j m)
      = wordLoop w ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by
        simp
      grind [mapPath, circPath, mapPath_segAt, wordLoop]

/-! ### The loop of a relator word is null-homotopic in the model -/

/-! ### The comparison homomorphism -/

/-- The class of the loop of a word. -/
def wordClass (l : List (α × Bool)) : Pi1 (orderCx (PresPos w)) (ptBase w) :=
  Pi1.mk ⟨wordLoop w l, isPath_wordLoop w l⟩

/-- The class of the loop of a generator. -/
def genClass (i : α) : Pi1 (orderCx (PresPos w)) (ptBase w) :=
  Pi1.mk ⟨genLoop w i, isPath_genLoop w i⟩

/-- The homomorphism of the free group into the fundamental group of the model. -/
def alphaFree : FreeGroup α →* Pi1 (orderCx (PresPos w)) (ptBase w) :=
  FreeGroup.lift (genClass w)

theorem alphaFree_of (i : α) : alphaFree w (FreeGroup.of i) = genClass w i := by
  rfl

theorem alphaFree_mk (l : List (α × Bool)) : alphaFree w (FreeGroup.mk l) = wordClass w l := by
  induction l with
  | nil =>
      rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih]
      cases b <;> rfl

/-- **The relators die in the model.** -/
theorem alphaFree_relator (j : J) : alphaFree w (FreeGroup.mk (w j)) = 1 := by
  rw [alphaFree_mk]
  exact Quotient.sound (by
    by_cases h0 : 0 < (w j).length
    case neg =>
      rw [(List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0))]
      exact Htpy.refl _
    case pos =>
    set u : TCirc w := TCirc.pt w j 0 CPos.cor with hu
    have hloop : IsPath _ (orderCx _).tgt (circLoop w j) u u :=
      (by
        have h := isPath_circPath w j (le_refl _)
        aesop)
    have hfg  := iCirc_le_iRose_aFun w
    have hnat := htpy_loop_mapPath_le (iCirc_monotone w) (iRose_aFun_monotone w) hfg hloop
    rw [(by
      have h := mapPath_circPath w j (le_refl _)
      aesop : mapPath _
        _ = _)] at hnat
    have h2  := htpy_ordNeg_ordPos (hfg u)
    refine hnat.trans (((htpy_nil_of_pathIn_le _ (isPath_mapPath _ hloop)
        (pathIn_mapPath_circPath w j (le_refl _))).congr_append (isPath_ordNeg _) (isPath_ordPos _)).trans ?_)
    trivial)

/-! ### The model of a presentation -/

/-- A word representing each relator of the presentation `ρ`. -/
def presWords (ρ : J → FreeGroup α) : J → List (α × Bool) := fun j => Quot.out (ρ j)

theorem mk_presWords (ρ : J → FreeGroup α) (j : J) :
    FreeGroup.mk (presWords ρ j) = ρ j := Quot.out_eq _

/-- **The poset model of the presentation complex of `ρ`.** -/
abbrev presModelPos (ρ : J → FreeGroup α) : Type u := PresPos (presWords ρ)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
/-!
# The reading homomorphism of the poset model, and injectivity of the comparison

This file constructs the second half of the marked comparison of a presentation with the poset
model of its presentation complex: a **reading homomorphism**

    `reading : π₁(orderCx (PresPos w), ptBase) →* G`

for any group `G` with a chosen image `gen i` of every generator, provided every relator word
evaluates to `1` in `G`.  It is the monodromy (`FiniteChains.Comb.OrdCocycle.monodromy`) of an
explicit cocycle on the model:

* on the rose, the cocycle reads the generator off the second half of its subdivided loop;
* on the mapping cylinder it is pulled back along the retraction onto the rose;
* over the cone point of a relator it is trivialised by the prefix products of the relator word,
  which is consistent exactly because the whole word evaluates to `1`.

Composed with the comparison homomorphism of `RequestProject/PresPosetAlpha.lean` for
`G = PresGroup ρ` this gives a left inverse of `alphaHom`, hence **`alphaHom` is injective**:
the presentation group embeds in the fundamental group of the model, marked by the generators.
-/

variable {α J : Type u} (w : J → List (α × Bool)) {G : Type v} [Group G] (gen : α → G)

/-! ### The values of letters and words -/

/-- The value of a letter. -/
def letterVal (p : α × Bool) : G := if p.2 then gen p.1 else (gen p.1)⁻¹

/-- The value of a word. -/
def wordVal (l : List (α × Bool)) : G := FreeGroup.lift gen (FreeGroup.mk l)

@[simp] theorem wordVal_nil : wordVal (gen := gen) [] = 1 := by
  rfl

theorem wordVal_append (l l' : List (α × Bool)) :
    wordVal gen (l ++ l') = wordVal gen l * wordVal gen l' := by
  simp [wordVal]

theorem wordVal_single (p : α × Bool) : wordVal gen [p] = letterVal gen p := by
  simp [wordVal, letterVal]

/-! ### The cocycle of the rose -/

/-- The cocycle of the subdivided rose: the generator is read off the second half of its loop. -/
def roseVal : Rose α → Rose α → G
  | Rose.base, Rose.edg i b => if b then (gen i)⁻¹ else 1
  | _, _ => 1

@[simp] theorem roseVal_base_edg (i : α) (b : Bool) :
    roseVal gen Rose.base (Rose.edg i b) = if b then (gen i)⁻¹ else 1 := rfl

@[simp] theorem roseVal_mid_edg (i i' : α) (b : Bool) :
    roseVal gen (Rose.mid i) (Rose.edg i' b) = 1 := rfl

@[simp] theorem roseVal_self (x : Rose α) : roseVal gen x x = 1 := by
  cases x <;> rfl

/-- The cocycle of the rose. -/
def roseCoc : OrdCocycle (Rose α) G where
  val := roseVal gen
  comp := by
    intro a b c hab hbc
    cases b with
    | base =>
        cases a with
        | base => simp
        | mid i => exact hab.elim
        | edg i b => exact hab.elim
    | mid i =>
        cases a with
        | base => exact hab.elim
        | mid i' =>
            simp [roseVal]
        | edg i' b => exact hab.elim
    | edg i bb =>
        cases c with
        | base => exact hbc.elim
        | mid i' => exact hbc.elim
        | edg i' b' =>
            obtain ⟨hi, hb⟩ := hbc <;> simp_all

/-- The cocycle of the mapping cylinder: the cocycle of the rose read through the retraction. -/
def cylCoc : OrdCocycle (CylBase w) G :=
  (roseCoc gen).comap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))

/-! ### The trivialisation over a two-cell -/

/-- The prefix product of the first `k` letters of the relator `j`. -/
def prefixVal (j : J) (k : ℕ) : G := wordVal gen ((w j).take k)

@[simp] theorem prefixVal_zero (j : J) : prefixVal w gen j 0 = 1 := by
  rfl

/-- The value of the trivialisation at a point of a circle. -/
def trivVal (j : J) (k : ℕ) (t : CPos) : G :=
  match t with
  | CPos.cor => (prefixVal w gen j k)⁻¹
  | _ => (roseVal gen Rose.base (aFun w (j, k, CPos.cedgL)))⁻¹ * (prefixVal w gen j k)⁻¹

/-- The trivialisation of the cocycle under the cone point of the relator `j`. -/
def trivFun (_j : J) : CylBase w → G :=
  Sum.elim (fun _ => 1) (fun x => trivVal w gen x.1 x.2.1 x.2.2)

/-- **The cocycle of the model.**  The hypothesis is that every relator word evaluates to `1`,
which is what makes the trivialisation over a two-cell consistent. -/
def presCoc (hrel : ∀ j : J, wordVal gen (w j) = 1) : OrdCocycle (PresPos w) G :=
  (cylCoc w gen).coneAdj (trivFun w gen) (by
    rintro t p q hpq ⟨r, hr, hqr⟩
    obtain ⟨k0, t0, hk0, rfl⟩ := hr
    cases q with
    | inl y => exact hqr.elim
    | inr y =>
        cases p with
        | inl x => exact hpq.elim
        | inr x => exact (by
          rcases hpq with rfl | hlt
          · simp
          obtain ⟨j, k, t⟩ := x
          obtain ⟨j', k', t'⟩ := y
          obtain ⟨hj, hk', hcase⟩ := hlt
          subst hj
          obtain ⟨p, hp⟩ := exists_get_of_lt w hk'
          have hL  := aFun_cedgL_of_get w hp
          have hR  := aFun_cedgR_of_get w hp
          have hM  := aFun_cmid_of_get w hp
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · -- corner ≤ left half
            simp [trivVal]
          · -- midpoint ≤ left half
            aesop
          · -- midpoint ≤ right half
            aesop
          · -- the corner in front of the next letter ≤ right half: here the letter is read
            show _
                * (_
                  * _) = _⁻¹
            rw [(by
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk') with hlt | heq
              · rw [TCirc.csucc, Nat.mod_eq_of_lt hlt]
              simp_all [TCirc.csucc, prefixVal] : prefixVal w gen j (TCirc.csucc w j k') = prefixVal w gen j (k' + 1)), (by
                have hsplit : (w j).take (k' + 1) = (w j).take k' ++ [(w j)[k']] := by
                  simp
                grind [prefixVal, wordVal_append, wordVal_single] : prefixVal w gen j (k' + 1) = prefixVal w gen j k' * letterVal gen (w j)[k']), hL, letterVal]
            aesop : roseVal gen (aFun w x) (aFun w y) * trivVal w gen y.1 y.2.1 y.2.2
      = trivVal w gen x.1 x.2.1 x.2.2))

/-! ### The reading homomorphism -/

/-- **The reading homomorphism** of the model: the monodromy of the cocycle. -/
def reading (hrel : ∀ j : J, wordVal gen (w j) = 1) :
    Pi1 (orderCx (PresPos w)) (ptBase w) →* G :=
  (presCoc w gen hrel).monodromy (ptBase w)

/-- **The reading homomorphism reads the generators.** -/
theorem reading_genClass (hrel : ∀ j : J, wordVal gen (w j) = 1) (i : α) :
    reading w gen hrel (genClass w i) = gen i := by
  show roseVal gen Rose.base (Rose.edg i false) *
      ((roseVal gen (Rose.mid i) (Rose.edg i false))⁻¹ *
        (roseVal gen (Rose.mid i) (Rose.edg i true) *
          ((roseVal gen Rose.base (Rose.edg i true))⁻¹ * 1))) = gen i
  simp

/-! ### Injectivity of the comparison -/

end FiniteChains.PresModel
namespace FiniteChains.Davis
open RACG Mirror Comb PresModel BlockFamily
/-!
# The block of the article: its spine, its marked presentation, its loops and its fillings

`RequestProject/SubstOneWayQuotient.lean` reduces the injectivity of the structural homomorphism
`FiniteChains.BlockFamily.substHomF` of the actual substitution to a marked homomorphism of each
substituted block into the fundamental group of the quotient `Q = Z/Γ` of the model of modified
chambers.  This file constructs that homomorphism **for the block itself**, and constructs the
block presentation it is defined on **from the geometry of the block**, not as data.

The block is the truncated cube complex

    `M = C(L) ∖ (the all-positive vertex)`,

which inside the quotient is the poset `FiniteChains.Davis.QOld A` of retained cubes; the
boundary of the chamber — the cut surface — is the subposet of the cubes `(σ, 0)` of a nonempty
simplex `σ`, that is, the image of `FiniteChains.Davis.posQCube`.  Everything is read off the
two-dimensional order complex of that poset:

* `FiniteChains.Davis.spineGens` — the **internal generators** `Z` of the block: the edges of
  the block outside a spanning tree of its one-skeleton (the generators of the presentation
  carried by the two-dimensional spine of the block);
* `FiniteChains.Davis.spineBeta` — the **relators** `β_m` of the marked presentation
  `B_q = ⟨s_h, t_h, Z ∣ β_m⟩`: one relator for every two-cell of the block, and one *marking
  relator* for every distinguished generator `s_h`, which says that `s_h` is the word spelled by
  the corresponding loop of the cut surface inside the block;
* `FiniteChains.Davis.blockToQ` — the **geometric loops**: the homomorphism which carries the
  class of a loop of the block to its class in `Q`, conjugated to the base point of the copy of
  the base along the fixed path through the cylinder;
* `FiniteChains.Davis.blockToQ_surfLoop` — the **cylinder computation**: the class in `Q` of a
  loop of the cut surface, read through the block, equals the class of its image under the
  attaching map, read through the base copy.  This is the naturality homotopy of the mapping
  cylinder, and it is what makes the marking relators die;
* `FiniteChains.Davis.injective_substHomF_of_spine` — **the application**: for the marked
  presentation just constructed, the structural homomorphism of the actual simultaneous
  substitution is injective.  The relators of the block are filled by the two-cells of the block
  (`FiniteChains.Comb.SpanningTree.freeToPi1_treeRel`) and the marking relators by the cylinder;
  the only remaining input is the attaching map itself, through the hypothesis that it reads the
  prescribed old word `u_h` along the chosen loop of the cut surface.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- The retained cubes of `C(L)` form a poset: the face order of the cubes. -/
instance : PartialOrder (QOld A) := Subtype.partialOrder _

/-! ### The cut surface inside the block -/

/-- The cube `(σ, 0)` of a nonempty simplex `σ`: a cell of the cut surface, that is, of the part
of the block which is glued to the copy of the base. -/
def posQCube (σ : NeSpx A) : QOld A :=
  ⟨⟨σ.1, 0, σ.2.2, fun _ _ => rfl⟩, fun h => (Finset.nonempty_iff_ne_empty.mp σ.2.1) h.1⟩

omit [Fintype V] in
theorem posQCube_monotone : Monotone (posQCube (A := A)) := fun _ _ h => ⟨h, fun _ _ => rfl⟩

/-- The cut surface as a cellular map into the block. -/
def surfCx (A : CommRel V) : Hom (orderCx (NeSpx A)) (orderCx (QOld A)) :=
  orderCxMap posQCube posQCube_monotone

section Block

variable {X : Type u} [Preorder X] {att : NeSpx A →o X}

/-- The block inside the quotient `Q`: a retained cube is a cell of `Q`. -/
def qOldIncl (c : QOld A) : Qpos A X att := qOld c.1 c.2

omit [Fintype V] in
theorem qOldIncl_monotone : Monotone (qOldIncl (X := X) (att := att)) := fun _ _ h => h

omit [Fintype V] in
/-- **The defining relation of the cylinder**: the image of a cell of the cut surface under the
attaching map lies below that cell. -/
theorem qNew_att_le_qOldIncl (σ : NeSpx A) :
    (qNew (A := A) (att := att) (att σ)) ≤ qOldIncl (posQCube σ) :=
  ⟨rfl, σ.2.1, le_refl _⟩

end Block

/-! ### The block inside the quotient, based at the base point of the copy of the base -/

section Spine

variable {α J : Type u} (ρ : J → FreeGroup α) (att : NeSpx A →o presModelPos ρ) (σ₀ : NeSpx A)
  (cb : List ((orderCx (presModelPos ρ)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))

end Spine

/-! ### The marked presentation of the block and the application -/

section Application

variable {α J : Type u} (ρ : J → FreeGroup α) (att : NeSpx A →o presModelPos ρ) (σ₀ : NeSpx A)
  (cb : List ((orderCx (presModelPos ρ)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))
  {Su : Type u}

end Application

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb PresModel BlockFamily
/-!
# From a surface filling to the hypothesis `hfill` of the substitution

`RequestProject/BlockSpinePres.lean` reads the marked presentation `B = ⟨s_h, t_h, Z ∣ β_m⟩` of
the block off the two-dimensional spine of the block, and
`RequestProject/BlockSpineSubst.lean` deduces the injectivity of the structural homomorphism
`FiniteChains.BlockFamily.substHomF` of the simultaneous substitution — but only under the
hypothesis `hfill`, the hypothesis (B1) which says that the replaced relator dies in the
substituted presentation.

This file **derives** `hfill` from geometry: from a *filling of the surface relator inside the
cut surface of the block*.  The replaced relator is the surface word

    `∏_h [u_h, v_h]`

(the product of the commutators of the prescribed old words, over a list of pairs of
distinguished generators), and the geometric input is that the corresponding product of
commutators of the chosen loops of the cut surface is trivial in the fundamental group of the
cut surface — which is exactly what the polygon of the closed surface of genus `q` provides,
its boundary being that product of commutators.

* `FiniteChains.Davis.commWord` — the product of commutators over a list of pairs;
* `FiniteChains.Davis.mem_relSub_spineBeta_commWord` — the surface word in the distinguished
  generators is a consequence of the relators of the block, once its loops bound in the cut
  surface;
* `FiniteChains.Davis.filledF_of_surface_filling` — hence the replaced relator is a consequence
  of the substituted presentation: the hypothesis (B1);
* `FiniteChains.Davis.injective_substHomF_of_surface` — the application with `hfill`
  discharged: the only remaining inputs are the reading of the prescribed words by the
  attaching map and the filling of the surface relator.
-/

/-! ### Products of commutators -/

/-- The product of the commutators `[f x, f y]` over a list of pairs `(x, y)`. -/
def commWord {ι : Type*} {G : Type*} [Group G] (f : ι → G) (ps : List (ι × ι)) : G :=
  (ps.map fun p => f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹).prod

@[simp] theorem commWord_nil {ι : Type*} {G : Type*} [Group G] (f : ι → G) :
    commWord f [] = 1 := rfl

theorem commWord_cons {ι : Type*} {G : Type*} [Group G] (f : ι → G) (p : ι × ι)
    (ps : List (ι × ι)) :
    commWord f (p :: ps) = (f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹) * commWord f ps := by
  rfl

/-- A homomorphism carries the product of commutators to the product of commutators of the
images. -/
theorem map_commWord {ι : Type*} {G H : Type*} [Group G] [Group H] (φ : G →* H) (f : ι → G)
    (ps : List (ι × ι)) : φ (commWord f ps) = commWord (fun i => φ (f i)) ps := by
  induction ps <;> grind [commWord]

theorem commWord_congr {ι : Type*} {G : Type*} [Group G] {f g : ι → G} (h : ∀ i, f i = g i)
    (ps : List (ι × ι)) : commWord f ps = commWord g ps := by
  simp_all [commWord]

/-! ### Two general facts about normal closures -/

/-- A homomorphism carries a normal closure into any normal closure containing the images of the
generators. -/
theorem map_mem_normalClosure {G H : Type*} [Group G] [Group H] (φ : G →* H) {S : Set G}
    {N : Set H} (hS : ∀ g ∈ S, φ g ∈ Subgroup.normalClosure N) {x : G}
    (hx : x ∈ Subgroup.normalClosure S) : φ x ∈ Subgroup.normalClosure N := (Subgroup.normalClosure_le_normal (fun g hg => hS g hg) : Subgroup.normalClosure S ≤ (Subgroup.normalClosure N).comap φ) hx

/-! ### The surface word is a consequence of the block relators -/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The hypothesis (B1), derived -/

/-! ### The application -/

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# The block is connected, so it carries a spanning tree

Every cube lies above a vertex cube `(∅, ξ)` with `ξ ≠ 0`, and two vertex cubes are joined by
flipping their signs one coordinate at a time through the edge cubes `({v}, ξ)`, keeping one
coordinate equal to `1` so that the removed vertex `(∅, 0)` is never met.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- **A vertex cube**: the cube `(∅, ξ)` of a nonzero sign vector. -/
def vtxCube (ξ : V → ZMod 2) (hξ : ξ ≠ 0) : QOld A :=
  ⟨⟨∅, ξ, isSimplex_empty (A := A), fun v hv => absurd hv (Finset.notMem_empty v)⟩,
    fun h => hξ h.2⟩

/-- **An edge cube**: the cube `({v}, ξ)` with the sign at `v` normalised away. -/
def oneCube (v : V) (ξ : V → ZMod 2) : QOld A :=
  ⟨⟨{v}, Function.update ξ v 0, isSimplex_singleton (A := A) v, fun w hw => by
      grind⟩,
    fun h => by simp_all⟩

omit [Fintype V] in
theorem vtxCube_le_oneCube {ξ : V → ZMod 2} (hξ : ξ ≠ 0) (v : V) :
    (vtxCube ξ hξ : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  simp_all [oneCube, vtxCube]

omit [Fintype V] in
theorem vtxCube_update_le_oneCube {ξ : V → ZMod 2} (v : V) (a : ZMod 2)
    (h : Function.update ξ v a ≠ 0) :
    (vtxCube (Function.update ξ v a) h : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  simp_all [oneCube, vtxCube]

/-- **Nonzero sign vectors are connected under changing one sign at a time.** Making one fixed
sign equal to `1` first keeps all intermediate vectors nonzero. -/
theorem signs_connected {L : Type*} {f : ∀ ξ : V → ZMod 2, ξ ≠ 0 → L}
    (hf : ∀ ξ h v b h', f ξ h = f (Function.update ξ v b) h') {ξ η} (hξ hη) : f ξ hξ = f η hη := by
  obtain ⟨v, -⟩ := Function.ne_iff.1 hξ
  have key (ζ : V → ZMod 2) (hζ) (s : Finset V) (h : Function.update (s.piecewise η ζ) v 1 ≠ 0) :
      f ζ hζ = f _ h := by
    induction s using Finset.induction_on with
    | empty => simpa using hf ζ hζ v 1 (by simpa using h)
    | insert a s _ ih =>
      have hs : Function.update (s.piecewise η ζ) v 1 ≠ 0 := fun h => by simpa using congrFun h v
      rw [ih hs, hf _ hs a (Function.update ((insert a s).piecewise η ζ) v 1 a)]
      · congr 1
        funext w
        by_cases hw : w = v <;> by_cases ha : w = a <;>
          simp_all [Function.update_apply, Finset.piecewise_insert]
      · exact fun h => by have := congrFun h v; by_cases ha : v = a <;> simp_all
  have h1 : Function.update η v 1 ≠ 0 := fun h => by simpa using congrFun h v
  exact (key ξ hξ Finset.univ (by simpa using h1)).trans
    (by simpa using (hf η hη v 1 h1).symm)

omit [Fintype V] in
/-- **Every cell of the block has a vertex cube as a face.** -/
theorem exists_vtxCube_le (c : QOld A) : ∃ ξ hξ, (vtxCube ξ hξ : QOld A) ≤ c := by
  by_cases h : c.1.sgn = 0
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 fun hs => c.2 ⟨hs, h⟩
    refine ⟨Function.update c.1.sgn v 1, fun h => by simpa using congrFun h v,
      Finset.empty_subset _, fun w hw => ?_⟩
    simp [vtxCube, show w ≠ v from fun h => hw (h ▸ hv)]
  · exact ⟨_, h, Finset.empty_subset _, fun _ _ => rfl⟩

/-- **The block is connected.** -/
theorem isConnected_orderCx_qOld : IsConnected (orderCx (QOld A)) := by
  intro (a : QOld A) (b : QOld A)
  obtain ⟨ξ, hξ, ha⟩ := exists_vtxCube_le a
  obtain ⟨η, hη, hb⟩ := exists_vtxCube_le b
  exact (orderComponentLabel_eq_iff a b).1 ((orderComponentLabel_eq_of_le ha).symm.trans
    ((signs_connected (f := fun ξ h => orderComponentLabel _ (vtxCube ξ h : QOld A))
      (fun ξ h v b h' => (orderComponentLabel_eq_of_le (vtxCube_le_oneCube h v)).trans
        (orderComponentLabel_eq_of_le (vtxCube_update_le_oneCube v b h')).symm) hξ hη).trans
      (orderComponentLabel_eq_of_le hb)))

/-!
# The nerve of a partial order: the comparability graph and its flag complex

The nerve of the chamber construction is a *commutation graph* `A : CommRel V`, and the simplices
of the construction are the cliques of that graph — the complex is flag by construction.  The
triangulations of surfaces which are used as nerves in the article are produced here in the only
way which makes flagness automatic: as the **comparability graph of the face poset** of a regular
cell structure.  Its cliques are exactly the nonempty chains of the poset, so the resulting
simplicial complex is the barycentric subdivision of the cell structure.

* `FiniteChains.Davis.cmpRel P` — the comparability graph of a partial order `P`;
* `FiniteChains.Davis.isSimplex_cmpRel_iff` — its simplices are the chains of `P`;
* `FiniteChains.Davis.spx1`, `FiniteChains.Davis.spx2` — the chains with one and with two
  elements, the vertices and the edges of the subdivision;
* `FiniteChains.Davis.hop` — the two-edge path of `orderCx (NeSpx (cmpRel P))` which crosses a
  chain from one face to another;
* `FiniteChains.Davis.chainMax` — the largest element of a nonempty chain, and
  `FiniteChains.Davis.nerveAtt` — the attaching map induced by a monotone labelling of the cells;
* `FiniteChains.Davis.htpy_nil_of_star` — **the filling tool**: a loop all of whose chains
  consist of faces of one fixed cell `t` is null-homotopic.  This is the combinatorial form of
  "a loop inside the closed star of a cell bounds", and it is what fills the polygon of the
  surface, one cell at a time.
-/

/-! ### A cancellation rule for homotopies -/

section PathCalc

variable {X : Complex2.{u}}

end PathCalc

section CmpNerve

variable {P : Type u} [PartialOrder P] [DecidableEq P]

/-- **The comparability graph of a partial order**: two distinct comparable cells are joined. -/
def cmpRel (P : Type u) [PartialOrder P] : CommRel P where
  rel x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  rel_symm := by
    grind
  rel_irrefl := by
    simp

/-- **The simplices of the comparability graph are the chains.** -/
theorem isSimplex_cmpRel_iff {σ : Finset P} :
    IsSimplex (cmpRel P) σ ↔ ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · grind
    · exact (h x hx y hy hxy).2
  simp_all [IsSimplex, cmpRel]

/-- The chain with one element: a vertex of the barycentric subdivision. -/
def spx1 (x : P) : NeSpx (cmpRel P) :=
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, isSimplex_singleton x⟩

omit [DecidableEq P] in
@[simp] theorem spx1_val (x : P) : (spx1 x).1 = {x} := rfl

/-- The chain with (at most) two elements: an edge of the barycentric subdivision. -/
def spx2 {x y : P} (h : x ≤ y) : NeSpx (cmpRel P) :=
  ⟨{x, y}, ⟨x, by simp⟩, by
    simp_all [IsSimplex, cmpRel]⟩

@[simp] theorem spx2_val {x y : P} (h : x ≤ y) : (spx2 h).1 = {x, y} := rfl

theorem spx1_le_spx2_left {x y : P} (h : x ≤ y) : spx1 x ≤ spx2 h := by
  intro a ha
  simp_all

theorem spx1_le_spx2_right {x y : P} (h : x ≤ y) : spx1 y ≤ spx2 h := by
  intro a ha
  simp_all

/-! ### Paths crossing a chain -/

/-- The two-edge path of the order complex of the chains which goes from the face `a` of the
chain `c` up to `c` and down to its face `b`. -/
def hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :
    List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  [ordPos ha, ordNeg hb]

omit [DecidableEq P] in
theorem isPath_hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (hop ha hb) a b :=
  ⟨rfl, rfl, rfl⟩

/-- The two-edge path which crosses the edge `{x, y}` of the subdivision from `x` to `y`. -/
def edgeHop {x y : P} (h : x ≤ y) : List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  hop (spx1_le_spx2_left h) (spx1_le_spx2_right h)

theorem isPath_edgeHop {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHop h)
      (spx1 x) (spx1 y) :=
  isPath_hop _ _

/-- The same edge crossed from `y` to `x`. -/
def edgeHopRev {x y : P} (h : x ≤ y) : List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  hop (spx1_le_spx2_right h) (spx1_le_spx2_left h)

theorem isPath_edgeHopRev {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHopRev h)
      (spx1 y) (spx1 x) :=
  isPath_hop _ _

theorem revPath_edgeHop {x y : P} (h : x ≤ y) : revPath (edgeHop h) = edgeHopRev h := rfl

theorem revPath_edgeHopRev {x y : P} (h : x ≤ y) : revPath (edgeHopRev h) = edgeHop h := rfl

/-! ### The largest element of a chain -/

theorem exists_greatest_chain {σ : Finset P} (hne : σ.Nonempty)
    (hch : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x) : ∃ m, m ∈ σ ∧ ∀ x ∈ σ, x ≤ m := by
  classical
  induction σ using Finset.induction_on with
  | empty => grind
  | insert a s ha ih =>
      by_cases hs : s.Nonempty <;> grind

/-- **The largest cell of a nonempty chain.** -/
def chainMax (σ : NeSpx (cmpRel P)) : P :=
  Classical.choose (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))

theorem chainMax_mem (σ : NeSpx (cmpRel P)) : chainMax σ ∈ σ.1 :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).1

theorem le_chainMax (σ : NeSpx (cmpRel P)) {x : P} (hx : x ∈ σ.1) : x ≤ chainMax σ :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).2 x hx

theorem chainMax_monotone : Monotone (chainMax (P := P)) := fun σ τ h => le_chainMax τ (h (chainMax_mem σ))

@[simp] theorem chainMax_spx1 (x : P) : chainMax (spx1 x) = x := by
  grind [spx1, chainMax]

@[simp] theorem chainMax_spx2 {x y : P} (h : x ≤ y) : chainMax (spx2 h) = y := by
  have hmem := chainMax_mem (spx2 h)
  have hy : y ≤ _ := le_chainMax (spx2 h) (by simp)
  grind [spx2]

/-- **The attaching map induced by a monotone labelling of the cells.** -/
def nerveAtt {X : Type v} [Preorder X] (g : P →o X) : NeSpx (cmpRel P) →o X :=
  ⟨fun σ => g (chainMax σ), g.monotone.comp chainMax_monotone⟩

@[simp] theorem nerveAtt_spx1 {X : Type v} [Preorder X] (g : P →o X) (x : P) :
    nerveAtt g (spx1 x) = g x := by simp [nerveAtt]

@[simp] theorem nerveAtt_spx2 {X : Type v} [Preorder X] (g : P →o X) {x y : P} (h : x ≤ y) :
    nerveAtt g (spx2 h) = g y := by simp [nerveAtt]

end CmpNerve

open PresModel
/-!
# A concrete attaching map: the cycle that spells a prescribed word

Everything in `RequestProject/BlockSpinePres.lean` and `RequestProject/BlockSpineSubst.lean` is
stated for an arbitrary nerve `L` and an arbitrary attaching map
`att : NeSpx A →o presModelPos ρ`.  This file produces such an `att` **concretely**, together
with the geometric loop of the cut surface along which it spells a prescribed word.

The nerve is the cycle `C_M` with `M = 2·|u|` vertices, `u` being the prescribed word: its
vertices alternate between *corner* vertices (even positions) and *midpoints of letters* (odd
positions), and its edges are the two halves of the letters.  The attaching map is the simplicial
map onto the subdivided rose of `RequestProject/PresPosetModel.lean` which sends a vertex and an
edge to the cell carrying the same label; going once around the cycle therefore spells exactly
the word `u`.

This file contains the combinatorial part: the cycle, its labels, the attaching map and its
monotonicity.  The loop and the application of the theorem are in
`RequestProject/AttCycleLoop.lean` and `RequestProject/AttCycleApply.lean`.
-/

/-! ### The cycle graph -/

/-! ### The labels -/

section Labels

variable {α : Type u}

/-- The label of the vertex at the position `p` of the cycle: even positions are corners of the
word and carry the base vertex of the rose, odd positions are midpoints of letters and carry the
midpoint of the loop of the corresponding generator. -/
def vertLab (l : List (α × Bool)) (p : ℕ) : Rose α :=
  if p % 2 = 0 then Rose.base
  else
    match l[p / 2]? with
    | some q => Rose.mid q.1
    | none => Rose.base

/-- The label of the edge joining the positions `p` and `p+1` of the cycle: the first half of the
letter `p/2` for even `p`, its second half for odd `p`, the halves being taken in the order
prescribed by the sign of the letter. -/
def edgeLab (l : List (α × Bool)) (p : ℕ) : Rose α :=
  match l[p / 2]? with
  | some q => Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2)
  | none => Rose.base

@[simp] theorem vertLab_of_even {l : List (α × Bool)} {p : ℕ} (hp : p % 2 = 0) :
    vertLab l p = Rose.base := if_pos hp

theorem vertLab_of_odd {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hp : p % 2 = 1)
    (hq : l[p / 2]? = some q) : vertLab l p = Rose.mid q.1 := by
  simp_all [vertLab]

theorem edgeLab_eq {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hq : l[p / 2]? = some q) :
    edgeLab l p = Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2) := by
  simp_all [edgeLab]

theorem getElem?_half {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    ∃ q, l[p / 2]? = some q :=
  ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- The vertex at a position lies under the edge that starts at it. -/
theorem vertLab_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    vertLab l p ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp
  rcases Nat.even_or_odd p with he | ho
  · have h0  := Nat.even_iff.1 he
    simp_all [edgeLab]
  · have h1  := Nat.odd_iff.1 ho
    simp_all [vertLab, edgeLab]

/-- The vertex at the next position lies under the same edge. -/
theorem vertLab_succ_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p + 1 < 2 * l.length) :
    vertLab l (p + 1) ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half (Nat.lt_of_succ_lt hp)
  rcases Nat.even_or_odd p with he | ho
  · have h0  := Nat.even_iff.1 he
    rw [vertLab_of_odd (q := q) (by omega) (by grind), edgeLab_eq hq]
    rfl
  · have h1  := Nat.odd_iff.1 ho
    rw [vertLab_of_even (by omega), edgeLab_eq hq]
    simp

/-- Every edge of the cycle carries a one-cell of the rose, so the base vertex lies under it. -/
theorem base_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    (Rose.base : Rose α) ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp <;> simp_all [edgeLab]

/-! ### The label of a simplex -/

end Labels

/-! ### The attaching map -/

section Att

variable {α : Type u}

end Att

/-!
# The concrete attaching map and the loop along which it spells the prescribed word

`RequestProject/AttCycle.lean` produced the labelled cycle.  This file turns it into the actual
attaching map

    `attCyc : NeSpx (cycA l hl) →o PresPos w`

of the chamber construction, and produces the **geometric loop of the cut surface**: the edge
path `sigLoop` which goes once around the cycle, based at the vertex `0`.  The computation
`mapPath_sigLoop_full` says that the image of that loop under the attaching map is *literally*
the loop `wordLoop w l` of the presentation complex which spells the word `l`.  This is the
reading hypothesis `hread` of `FiniteChains.Davis.injective_substHomF_of_spine`, on the nose.
-/

section Loop

variable {α J : Type} (w : J → List (α × Bool)) (l : List (α × Bool)) (hl : 2 ≤ l.length)

/-! ### The vertices and the edges of the cycle -/

/-! ### The values of the attaching map -/

/-! ### The loop around the cycle -/

/-! ### The attaching map spells the word along the loop -/

end Loop

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Comb
/-! Finiteness of the quotient's cube poset and its order-complex cells. -/

variable {V : Type u} [DecidableEq V] [Finite V] (A : CommRel V)

instance : Finite (QCube A) :=
  Finite.of_injective (fun c : QCube A => (c.spx, c.sgn)) (by
    intro c d h
    exact QCube.ext' (congrArg Prod.fst h) (fun v _ =>
      congrFun (congrArg Prod.snd h) v))

instance : Finite (QOld A) := inferInstanceAs (Finite {c : QCube A // ¬ (c.spx = ∅ ∧ c.sgn = 0)})

instance : Finite (orderCx (QOld A)).E :=
  inferInstanceAs (Finite {p : QOld A × QOld A // p.1 ≤ p.2})

instance : Finite (orderCx (QOld A)).F :=
  inferInstanceAs (Finite {p : QOld A × QOld A × QOld A //
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2})

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! The actual marked-chamber retraction on covering posets. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}

/-- The actual preimage of a marked chamber in a poset covering is acyclic relative
to the actual preimage of the inserted base. The retraction is constructed by unique
downward interval lifts of the geometric chamber retraction. -/
theorem acyclicRelIn_cover_marked_chamber [Nonempty X] (hf : IsPosetCover f)
    (w : CayGroup A) (hw : M w) :
    AcyclicRelIn (fun p => InZChamber w (f p)) (fun p => InZBase (f p)) := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  let fc := posetCoverRestriction f S
  have hfc : IsPosetCover fc := IsPosetCover.restriction f S hf
  let g : S → S := zChamberRetr  hw
  have hgle : ∀ q, g q ≤ q := zChamberRetr_le hw
  let ρ := hfc.downTransform g hgle
  exact acyclicRelIn_of_retraction (by
    let x : X := Classical.choice inferInstance
    obtain ⟨p, hp⟩ := hf.surj (zNew  ⟨w, hw⟩ x) <;> grind [zNew, InZChamber]) ρ (hfc.downTransform_monotone g (zChamberRetr_monotone hw) hgle) (hfc.downTransform_le g hgle) (by
    intro q
    have he := congrArg Subtype.val (hfc.downTransform_spec g hgle q).2
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw (fc q)
    have hb : InZBase (g (fc q)).1 := by
      rw [hx]
      trivial
    change f _ = _ at he
    grind)

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Genuine finite fillings in actual lifted ordinary chambers. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}

/-- All strict two-cycles of the actual preimage of an ordinary chamber bound there,
even if that preimage has more than one connected component. -/
theorem strict_twoCycle_cover_unmarked_chamber (hf : IsPosetCover f)
    (w : CayGroup A) (hw : ¬ M w)
    (c : StrictOrdTri {p : P // InZChamber w (f p)} →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx {p : P // InZChamber w (f p)}) c = 0) :
    ∃ y : StrictOrdTet {p : P // InZChamber w (f p)} →₀ ℤ,
      strictOrdBoundary3 y = c := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  let b : S := ⟨zApex   hw,
    inZChamber_zApex  (att := att) hw⟩
  exact strict_twoCycle_cover_lower_cone (IsPosetCover.restriction f S hf) b (fun q => zApex_le hw q.2) c hc

end FiniteChains.Davis
section
/-! The quotient cube cells are the actual coordinate cubes used in the geometric collapse. -/

namespace FiniteChains.Davis
open RACG Mirror
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- Zero parity is the positive corner, consistently with the corner removed in `QOld`. -/
def qCubeToCoordinate (c : QCube A) : Cube V := fun v =>
  if v ∈ c.spx then CubeCoord.free else if c.sgn v = 0 then CubeCoord.pos else CubeCoord.neg

@[simp] theorem freeSet_qCubeToCoordinate (c : QCube A) :
    freeSet (qCubeToCoordinate c) = c.spx := by
  grind [qCubeToCoordinate, freeSet]

/-- The same admissible cells as the cube-poset quotient, expressed in coordinates. -/
def CoordinateCube (A : CommRel V) := {c : Cube V // IsSimplex A (freeSet c)}

def coordinateToQCube (c : CoordinateCube A) : QCube A where
  spx := freeSet c.1
  sgn v := match c.1 v with
    | CubeCoord.neg => 1
    | _ => 0
  isSimplex := c.2
  sgn_eq_zero v hv := by
    rw [mem_freeSet] at hv
    simp [hv]

@[simp] theorem coordinateToQCube_toCoordinate (c : CoordinateCube A) :
    qCubeToCoordinate (coordinateToQCube c) = c.1 := by
  funext v
  cases h : c.1 v <;> simp [qCubeToCoordinate, coordinateToQCube, h]

/-- The coordinate identification is an actual equivalence of cell sets. -/
def qCubeCoordinateEquiv : QCube A ≃ CoordinateCube A where
  toFun c := ⟨qCubeToCoordinate c, by simpa using c.isSimplex⟩
  invFun := coordinateToQCube
  left_inv c := by
    apply QCube.ext'
    · exact freeSet_qCubeToCoordinate c
    · intro v hv
      change (match qCubeToCoordinate c v with | CubeCoord.neg => 1 | _ => 0) = c.sgn v
      have hz : c.sgn v = 0 ∨ c.sgn v = 1 := by
        generalize c.sgn v = z
        revert z
        decide
      rcases hz with hz | hz <;> simp [qCubeToCoordinate, hv, hz]
  right_inv c := Subtype.ext (coordinateToQCube_toCoordinate c)

omit [Fintype V] in
/-- The positive corner cubes of the quotient are precisely the cubes meeting the cut. -/
theorem qCubeToCoordinate_sgn_zero (c : QCube A) (hc : c.sgn = 0) :
    qCubeToCoordinate c = posCube c.spx := by
  funext v
  simp_all [qCubeToCoordinate, posCube]

/-- Recover the parity sign from the actual fixed coordinate. -/
theorem qCubeToCoordinate_parity (c : QCube A) (v : V) :
    (match qCubeToCoordinate c v with | CubeCoord.neg => (1 : ZMod 2) | _ => 0) =
      c.sgn v := congrArg (fun d  => d.sgn v) (qCubeCoordinateEquiv.left_inv c)

/-- A coordinate cube is a face of another when each coordinate of the larger cube is
 free or agrees with the smaller cube. -/
def CoordinateFace (c d : Cube V) : Prop := ∀ v, d v = CubeCoord.free ∨ c v = d v

/-- The poset used in the full Davis nerve is exactly the coordinate-cube face poset. -/
theorem qCubeToCoordinate_face_iff (c d : QCube A) :
    c ≤ d ↔ CoordinateFace (qCubeToCoordinate c) (qCubeToCoordinate d) := by
  constructor
  · intro h v
    by_cases hv : v ∈ d.spx
    · simp_all [qCubeToCoordinate]
    · right
      have hvc : v ∉ c.spx := fun hc => hv (h.1 hc)
      simp [qCubeToCoordinate, hv, hvc, h.2 v hv]
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      have hc : qCubeToCoordinate c v = CubeCoord.free := by
        simp_all [qCubeToCoordinate]
      have hd : qCubeToCoordinate d v = CubeCoord.free := by
        rcases h v with hd | hd
        all_goals grind
      grind [qCubeToCoordinate]
    · intro v hv
      have he  := (h v).resolve_left (by
        grind [qCubeToCoordinate])
      grind [qCubeToCoordinate_parity]

instance : PartialOrder (CoordinateCube A) where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      all_goals grind
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      all_goals grind
    trivial

end FiniteChains.Davis

namespace FiniteChains.Davis

open RACG Mirror

variable {P : Type} [PartialOrder P] [DecidableEq P] [Fintype P]

end FiniteChains.Davis

end
namespace FiniteChains.Davis
open RACG Mirror
/-! Face incidences of the truncated complex, including its new cut cells. -/

variable {V : Type} [DecidableEq V] {A : CommRel V}

/-- A new cut cell has dimension `σ.card - 1` and requires a nonempty simplex. -/
def CutCell (A : CommRel V) := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- Retained (possibly truncated) cubes and the new simplicial cut cells. -/
abbrev TruncatedCell (A : CommRel V) := QOld A ⊕ CutCell A

def TruncatedFace : TruncatedCell A → TruncatedCell A → Prop
  | .inl c, .inl d => c.1 ≤ d.1
  | .inr σ, .inr τ => σ.1 ⊆ τ.1
  | .inr σ, .inl c => σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0
  | .inl _, .inr _ => False

theorem qCube_sgn_zero_of_face {c d : QCube A} (h : c ≤ d) (hc : c.sgn = 0) :
    d.sgn = 0 := by
  funext v
  by_cases hv : v ∈ d.spx
  · exact d.sgn_eq_zero v hv
  · exact (h.2 v hv).symm.trans (congrFun hc v)

instance : PartialOrder (TruncatedCell A) where
  le := TruncatedFace
  le_refl c := by
    grind [TruncatedFace]
  le_trans c d e hcd hde := by
    cases c with
    | inl c =>
      grind [TruncatedFace]
    | inr c =>
      cases d with
      | inl d =>
        cases e with
        | inl e => exact ⟨hcd.1.trans hde.1, qCube_sgn_zero_of_face hde hcd.2⟩
        | inr e => trivial
      | inr d =>
        grind [TruncatedFace]
  le_antisymm c d hcd hdc := by
    cases c with
    | inl c =>
      cases d with
      | inl d => exact congrArg Sum.inl (Subtype.ext (le_antisymm hcd hdc))
      | inr d => trivial
    | inr c =>
      cases d with
      | inl d => trivial
      | inr d => exact congrArg Sum.inr (Subtype.ext (Finset.Subset.antisymm hcd hdc))

/-- A cut cell meets precisely the positive cubes whose directions contain its simplex. -/
theorem cut_le_old_iff (σ : CutCell A) (c : QOld A) :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0 := Iff.rfl

/-- Retained cubes embed as their actual truncated cells. -/
def oldCellIncl : QOld A → TruncatedCell A := Sum.inl

theorem oldCellIncl_monotone : Monotone (oldCellIncl (A := A)) := fun _ _ h => h

/-- Project a cut simplex to the positive cube containing it; retained cubes are fixed.
This supplies the comparison with the older cube-poset block model. -/
def truncatedCellRetraction : TruncatedCell A → QOld A
  | .inl c => c
  | .inr σ => posQCube ⟨σ.1, σ.2⟩

theorem truncatedCellRetraction_monotone : Monotone (truncatedCellRetraction (A := A)) := by
  intro c d h
  cases c with
  | inl c =>
    cases d with
    | inl d => exact h
    | inr d => trivial
  | inr σ =>
    cases d with
    | inl d =>
      refine ⟨h.1, ?_⟩
      intro v _
      change 0 = d.1.sgn v
      rw [h.2]
      rfl
    | inr τ => exact posQCube_monotone h

omit [DecidableEq V] in
@[simp] theorem truncatedCellRetraction_old (c : QOld A) :
    truncatedCellRetraction (oldCellIncl c) = c := rfl

/-- Every cell is a face of its retained-cube image. Thus the section and retraction
have a pointwise order homotopy, including the cut cells. -/
theorem truncatedCell_le_retraction (c : TruncatedCell A) :
    c ≤ oldCellIncl (truncatedCellRetraction c) := by
  cases c with
  | inl c => rfl
  | inr σ => exact ⟨Finset.Subset.refl _, rfl⟩

variable [Fintype V]

/-- The cut incidence can also be read directly from the coordinates used by the collapse. -/
theorem cut_le_old_coordinate_iff (σ : CutCell A) (c : QOld A) :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ freeSet (qCubeToCoordinate c.1) ∧
        qCubeToCoordinate c.1 = posCube c.1.spx := by
  rw [cut_le_old_iff, freeSet_qCubeToCoordinate]
  constructor
  · rintro ⟨hs, hz⟩
    exact ⟨hs, qCubeToCoordinate_sgn_zero c.1 hz⟩
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    funext v
    by_cases hv : v ∈ c.1.spx
    · exact c.1.sgn_eq_zero v hv
    · rw [← qCubeToCoordinate_parity c.1 v]
      simp_all [posCube]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror
/-! Dimension and coordinate indices of the actual truncated-cell incidence model. -/

variable {V : Type} [DecidableEq V] {A : CommRel V}

def truncatedCellDimension : TruncatedCell A → ℕ
  | .inl c => c.1.spx.card
  | .inr σ => σ.1.card - 1

/-- Every proper face has strictly smaller dimension, including the new cut faces. -/
theorem truncatedCellDimension_strictMono : StrictMono (truncatedCellDimension (A := A)) := by
  intro c d hcd
  have hle := hcd.le
  have hne := hcd.ne
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      change c.1.spx.card < d.1.spx.card
      by_contra hnot
      exact hne (congrArg Sum.inl (Subtype.ext (QCube.ext' (Finset.eq_of_subset_of_card_le hle.1 (by omega)) hle.2)))
    | inr σ => trivial
  | inr σ =>
    cases d with
    | inl d =>
      change σ.1.card - 1 < d.1.spx.card
      have hc := Finset.card_le_card hle.1
      grind
    | inr τ =>
      change σ.1.card - 1 < τ.1.card - 1
      have hσ := Finset.card_pos.mpr σ.2.1
      by_contra hnot
      exact hne (congrArg Sum.inr (Subtype.ext (Finset.eq_of_subset_of_card_le hle (by omega))))

theorem truncatedCellDimension_monotone : Monotone (truncatedCellDimension (A := A)) :=
  truncatedCellDimension_strictMono.monotone

theorem truncatedCell_eq_of_le_of_dimension_eq {c d : TruncatedCell A}
    (hcd : c ≤ d) (hd : truncatedCellDimension c = truncatedCellDimension d) : c = d := by
  by_contra hne
  have hlt := truncatedCellDimension_strictMono (lt_of_le_of_ne hcd hne)
  omega

/-- The same indices as the geometric and oriented collapse routines. -/
def truncatedFaceIndex : TruncatedCell A → Cube V ⊕ Finset V
  | .inl c => .inl (qCubeToCoordinate c.1)
  | .inr σ => .inr σ.1

variable [Fintype V]

theorem truncatedFaceIndex_injective : Function.Injective (truncatedFaceIndex (A := A)) := by
  intro c d he
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      exact congrArg Sum.inl (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext (Sum.inl.inj he))))
    | inr σ => cases he
  | inr σ =>
    cases d with
    | inl d => cases he
    | inr τ => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Retraction of the actual boundary with its cut facet deleted onto retained proper faces. -/
variable {V : Type} [DecidableEq V] {A : CommRel V}

def fullCutCell (t : QOld A) (hne : t.1.spx.Nonempty) : CutCell A :=
  ⟨t.1.spx, hne, t.1.isSimplex⟩

def CutPuncturedBoundary (t : QOld A) (hne : t.1.spx.Nonempty) :=
  {c : TruncatedCell A // c < Sum.inl t ∧ c ≠ Sum.inr (fullCutCell t hne)}

def RetainedProperBoundary (t : QOld A) := {c : QOld A // c < t}

instance (t : QOld A) (hne : t.1.spx.Nonempty) :
    PartialOrder (CutPuncturedBoundary t hne) := Subtype.partialOrder _
instance (t : QOld A) : PartialOrder (RetainedProperBoundary t) := Subtype.partialOrder _

def cutBoundaryRetraction (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : CutPuncturedBoundary t hne) : RetainedProperBoundary t := by
  have hle : truncatedCellRetraction c.1 ≤ t :=
    truncatedCellRetraction_monotone c.2.1.le
  refine ⟨truncatedCellRetraction c.1, lt_of_le_of_ne hle ?_⟩
  intro he
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => exact hc.1.ne (congrArg Sum.inl he)
  | inr σ =>
    exact hc.2 (congrArg Sum.inr (Subtype.ext (congrArg (fun d  => d.1.spx) he)))

def cutBoundarySection (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : RetainedProperBoundary t) : CutPuncturedBoundary t hne :=
  ⟨Sum.inl c.1, lt_of_le_of_ne c.2.le (fun h => c.2.ne (Sum.inl.inj h)), by simp⟩

theorem cutBoundaryRetraction_monotone (t : QOld A) (hne : t.1.spx.Nonempty) :
    Monotone (cutBoundaryRetraction t hne) := fun c d h => truncatedCellRetraction_monotone h

theorem cutBoundarySection_monotone (t : QOld A) (hne : t.1.spx.Nonempty) :
    Monotone (cutBoundarySection t hne) := fun _ _ h => h

theorem cutBoundary_le_section_retraction (t : QOld A) (hne : t.1.spx.Nonempty)
    (c : CutPuncturedBoundary t hne) :
    c ≤ cutBoundarySection t hne (cutBoundaryRetraction t hne c) :=
  truncatedCell_le_retraction c.1

/-- The remaining simple-connectedness problem is exactly the retained proper-face boundary.
The retraction and its order homotopy are constructed, not assumed. -/
theorem cutPuncturedBoundary_simplyConnected_of_retained (t : QOld A)
    (hne : t.1.spx.Nonempty) (hsc : SimplyConnected (orderCx (RetainedProperBoundary t))) :
    SimplyConnected (orderCx (CutPuncturedBoundary t hne)) :=
  simplyConnected_of_retract (cutBoundaryRetraction_monotone t hne)
    (cutBoundarySection_monotone t hne) (cutBoundary_le_section_retraction t hne) hsc

theorem cutPuncturedBoundary_connected_of_retained (t : QOld A)
    (hne : t.1.spx.Nonempty) (hconn : IsConnected (orderCx (RetainedProperBoundary t))) :
    IsConnected (orderCx (CutPuncturedBoundary t hne)) :=
  isConnected_of_retract (cutBoundarySection_monotone t hne)
    (cutBoundary_le_section_retraction t hne) hconn

end FiniteChains.Davis
namespace FiniteChains.Davis
/-! Coordinate maps used to contract a cube boundary after deletion of one facet. -/
variable {V : Type} [DecidableEq V]

def coordinateFix (j : V) (z : CubeCoord) (c : Cube V) : Cube V :=
  Function.update c j z

/-- Open the selected coordinate, except on the opposite facet, which stays fixed. -/
def coordinateOpen (j : V) (z : CubeCoord) (c : Cube V) : Cube V :=
  if c j = z then c else Function.update c j CubeCoord.free

theorem coordinateFix_face_mono (j : V) (z : CubeCoord) {c d : Cube V}
    (h : CoordinateFace c d) : CoordinateFace (coordinateFix j z c) (coordinateFix j z d) := by
  intro v
  by_cases hv : v = j
  · simp_all [coordinateFix]
  · simpa  [coordinateFix, Function.update_of_ne hv] using h v

theorem coordinateOpen_face_mono (j : V) (z : CubeCoord) (hz : z ≠ CubeCoord.free)
    {c d : Cube V} (h : CoordinateFace c d) :
    CoordinateFace (coordinateOpen j z c) (coordinateOpen j z d) := by
  intro v
  by_cases hv : v = j
  · by_cases hd : d j = z
    · have hc : c j = z := by
        rcases h j with hf | he
        all_goals grind
      simp_all [coordinateOpen]
    simp_all [coordinateOpen]
  · have hc : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      all_goals grind
    have hd : coordinateOpen j z d v = d v := by
      unfold coordinateOpen
      all_goals grind
    aesop

theorem coordinate_face_open (j : V) (z : CubeCoord) (c : Cube V) :
    CoordinateFace c (coordinateOpen j z c) := by
  intro v
  unfold coordinateOpen
  all_goals grind

theorem coordinate_fix_face_open (j : V) (z : CubeCoord) (c : Cube V) :
    CoordinateFace (coordinateFix j z c) (coordinateOpen j z c) := by
  intro v
  by_cases hv : v = j
  · by_cases hc : c j = z <;> simp_all [coordinateFix, coordinateOpen]
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      all_goals grind
    simp_all [coordinateFix]

theorem coordinateOpen_face_top (j : V) (z : CubeCoord)
    {c t : Cube V} (ht : t j = CubeCoord.free) (h : CoordinateFace c t) :
    CoordinateFace (coordinateOpen j z c) t := by
  intro v
  by_cases hv : v = j
  · grind
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      all_goals grind
    aesop

theorem coordinateOpen_ne_top (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    {c t : Cube V} (ht : t j = CubeCoord.free) (hct : c ≠ t)
    (hcf : c ≠ coordinateFix j b t) : coordinateOpen j z c ≠ t := by
  intro he
  by_cases hc : c j = z
  · simp_all [coordinateOpen]
  · have hrest : ∀ v, v ≠ j → c v = t v := by
      intro v hv
      have hh := congrFun he v
      simp_all [coordinateOpen]
    rcases (by
      cases b <;> cases z <;> cases (c j) <;> simp_all : (c j) = CubeCoord.free ∨ (c j) = b ∨ (c j) = z) with hfree | hval | hval
    · all_goals grind
    · apply hcf
      funext v
      by_cases hv : v = j <;> simp_all [coordinateFix]
    grind

theorem coordinateFix_ne_top (j : V) (z : CubeCoord) (hz : z ≠ CubeCoord.free)
    {c t : Cube V} (ht : t j = CubeCoord.free) : coordinateFix j z c ≠ t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix]

theorem coordinateFix_ne_facet (j : V) (b z : CubeCoord) (hbz : b ≠ z)
    (c t : Cube V) : coordinateFix j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix]

theorem coordinateOpen_ne_facet (j : V) (b z : CubeCoord)
    (hb : b ≠ CubeCoord.free) (hbz : b ≠ z) (c t : Cube V) :
    coordinateOpen j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  by_cases hc : c j = z <;> simp_all [coordinateOpen, coordinateFix]

open Comb
/-! Coordinate regions of the proper three-cube boundary with its positive vertex removed. -/
def VertexPuncturedCube :=
  {c : Cube (Fin 3) // c ≠ (fun _ => CubeCoord.free) ∧ c ≠ (fun _ => CubeCoord.pos)}

instance : PartialOrder VertexPuncturedCube where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      all_goals grind
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      all_goals grind
    omega

def vertexPunctureRight (c : VertexPuncturedCube) : Prop := c.1 0 ≠ CubeCoord.pos

def vertexPunctureRightPole : {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg (fun _ => CubeCoord.free), by
      constructor
      · simp_all [coordinateFix]
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix]⟩, by
    simp [coordinateFix, vertexPunctureRight]⟩

def vertexPunctureRightProjection (c : {c : VertexPuncturedCube // vertexPunctureRight c}) :
    {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix]
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix]⟩, by
    simp [coordinateFix, vertexPunctureRight]⟩

theorem vertexPunctureRightProjection_le
    (c : {c : VertexPuncturedCube // vertexPunctureRight c}) :
    vertexPunctureRightProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    have hc : c.1.1 0 ≠ CubeCoord.pos := c.2
    cases he : c.1.1 0 with
    | free => simp
    | pos => grind
    | neg =>
      aesop
  · right
    exact Function.update_of_ne hv _ _

theorem vertexPunctureRightProjection_le_pole
    (c : {c : VertexPuncturedCube // vertexPunctureRight c}) :
    vertexPunctureRightProjection c ≤ vertexPunctureRightPole :=
  coordinateFix_face_mono 0 CubeCoord.neg (fun _ => Or.inl rfl)

theorem vertexPunctureRightProjection_monotone : Monotone vertexPunctureRightProjection := fun c d h => coordinateFix_face_mono 0 CubeCoord.neg h

theorem vertexPunctureRight_simplyConnected :
    SimplyConnected (orderCx {c : VertexPuncturedCube // vertexPunctureRight c}) :=
  simplyConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
    vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole
    (fun h => vertexPunctureRightProjection_monotone h)

theorem vertexPunctureRight_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureRight c}) :=
  isConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
    vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole

def vertexPunctureCornerEdge : Cube (Fin 3) := coordinateFix 0 CubeCoord.free (fun _ => CubeCoord.pos)

def vertexPunctureLeft (c : VertexPuncturedCube) : Prop :=
  c.1 0 ≠ CubeCoord.neg ∧ c.1 ≠ vertexPunctureCornerEdge

def vertexPunctureLeftPole : {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos (fun _ => CubeCoord.free), by
      constructor
      · simp_all [coordinateFix]
      · intro h
        have hh := congrFun h 1
        simp_all [coordinateFix]⟩, by
    constructor
    · simp [coordinateFix]
    · intro h
      have hh := congrFun h 0
      simp_all [vertexPunctureCornerEdge, coordinateFix]⟩

def vertexPunctureLeftProjection (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix]
      · intro h
        have hrest v (hv : v ≠ 0) : c.1.1 v = CubeCoord.pos := by
          have hh := congrFun h v
          simp_all [coordinateFix]
        cases he : c.1.1 0 with
        | neg => exact c.2.1 he
        | pos =>
          all_goals grind
        | free =>
          apply c.2.2
          funext v
          by_cases hv : v = 0 <;> simp_all [vertexPunctureCornerEdge, coordinateFix]⟩, by
    constructor
    · simp [coordinateFix]
    · intro h
      have hh := congrFun h 0
      simp_all [vertexPunctureCornerEdge, coordinateFix]⟩

theorem vertexPunctureLeftProjection_le
    (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    vertexPunctureLeftProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    cases he : c.1.1 0 with
    | free => simp
    | neg => grind [vertexPunctureLeft]
    | pos =>
      aesop
  · right
    exact Function.update_of_ne hv _ _

theorem vertexPunctureLeftProjection_le_pole
    (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    vertexPunctureLeftProjection c ≤ vertexPunctureLeftPole :=
  coordinateFix_face_mono 0 CubeCoord.pos (fun _ => Or.inl rfl)

theorem vertexPunctureLeftProjection_monotone : Monotone vertexPunctureLeftProjection := fun c d h => coordinateFix_face_mono 0 CubeCoord.pos h

theorem vertexPunctureLeft_simplyConnected :
    SimplyConnected (orderCx {c : VertexPuncturedCube // vertexPunctureLeft c}) :=
  simplyConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
    vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole
    (fun h => vertexPunctureLeftProjection_monotone h)

theorem vertexPunctureLeft_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureLeft c}) :=
  isConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
    vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole

theorem vertexPuncture_positive_mem_left (c : VertexPuncturedCube)
    (hc : c.1 0 = CubeCoord.pos) : vertexPunctureLeft c := by
  constructor
  · grind
  · intro h
    simp_all [vertexPunctureCornerEdge, coordinateFix]

theorem vertexPuncture_cover (c : VertexPuncturedCube) :
    vertexPunctureLeft c ∨ vertexPunctureRight c := by
  all_goals grind [vertexPuncture_positive_mem_left, vertexPunctureRight]

theorem vertexPuncture_positive_not_below_edge (c : VertexPuncturedCube)
    (hc : c.1 0 = CubeCoord.pos) : ¬ CoordinateFace c.1 vertexPunctureCornerEdge := by
  intro h
  apply c.2.2
  funext v
  by_cases hv : v = 0
  · grind
  · have he : vertexPunctureCornerEdge v = CubeCoord.pos := by
      simp_all [vertexPunctureCornerEdge, coordinateFix]
    have hh := h v
    all_goals grind

theorem vertexPuncture_unmixed (c d : VertexPuncturedCube) (h : c ≤ d) :
    (vertexPunctureLeft c ∧ vertexPunctureLeft d) ∨
      (vertexPunctureRight c ∧ vertexPunctureRight d) := by
  cases hd : d.1 0 with
  | pos =>
    have hc : c.1 0 = CubeCoord.pos := by
      have hh := h 0
      all_goals grind
    grind [vertexPuncture_positive_mem_left]
  | neg =>
    have hc : c.1 0 = CubeCoord.neg := by
      have hh := h 0
      all_goals grind
    simp_all [vertexPunctureRight]
  | free =>
    have hdr : vertexPunctureRight d := by
      simp_all [vertexPunctureRight]
    by_cases hcr : vertexPunctureRight c
    · grind
    · have hc : c.1 0 = CubeCoord.pos := not_ne_iff.mp hcr
      left
      refine ⟨vertexPuncture_positive_mem_left c hc, ?_⟩
      constructor
      · grind
      · intro he
        exact vertexPuncture_positive_not_below_edge c hc (he ▸ h)

theorem vertexPuncture_intersection_iff (c : VertexPuncturedCube) :
    vertexPunctureLeft c ∧ vertexPunctureRight c ↔
      c.1 0 = CubeCoord.free ∧ c.1 ≠ vertexPunctureCornerEdge := by
  constructor
  · rintro ⟨⟨hn, he⟩, hp⟩
    refine ⟨?_, he⟩
    cases hc : c.1 0 with
    | free => rfl
    | pos => aesop
    | neg => grind
  simp_all [vertexPunctureLeft, vertexPunctureRight]

end FiniteChains.Davis
