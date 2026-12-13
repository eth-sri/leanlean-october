module

public import PottsDiscontinuity.TorusRC.IndexedOpening
public import PottsDiscontinuity.TorusTopology.LoopMidpoints

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength TorusTopology
open scoped Classical

variable {N M : ℕ}

/-! # Reflection of the actual lifted lattice and its indexed torus edges -/

/-- Integer reflection in the horizontal line of height t/2. -/
def liftedHorizontalReflect (t : ℤ) (ht : Even t) (z : RotatedVertex) : RotatedVertex :=
  ⟨(z.val.1, t - z.val.2), by
    obtain ⟨k,hk⟩ := z.property
    obtain ⟨l,hl⟩ := ht
    exact ⟨k + l - z.val.2, by omega⟩⟩

/-- Reflection on a periodic coordinate, without choosing an integer lift. -/
def periodicReflect (hp : 0 < N) (t : ℤ) : Fin N ≃ Fin N where
  toFun j := periodicCoordinate hp (t - j.val)
  invFun j := periodicCoordinate hp (t - j.val)
  left_inv j := by
    apply Fin.ext
    apply Int.ofNat.inj
    change ((periodicCoordinate hp (t - (periodicCoordinate hp (t - j.val)).val)).val : ℤ) =
      j.val
    rw [periodicCoordinate_val, periodicCoordinate_val]
    have heq := ((Int.mod_modEq (t - j.val) N).sub_left t).eq
    simp only [sub_sub_cancel] at heq
    rw [heq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]
  right_inv j := by
    apply Fin.ext
    apply Int.ofNat.inj
    change ((periodicCoordinate hp (t - (periodicCoordinate hp (t - j.val)).val)).val : ℤ) =
      j.val
    rw [periodicCoordinate_val, periodicCoordinate_val]
    have heq := ((Int.mod_modEq (t - j.val) N).sub_left t).eq
    simp only [sub_sub_cancel] at heq
    rw [heq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]

theorem periodicReflect_periodicCoordinate (hp : 0 < N) (t z : ℤ) :
    periodicReflect hp t (periodicCoordinate hp z) = periodicCoordinate hp (t - z) := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((periodicCoordinate hp (t - (periodicCoordinate hp z).val)).val : ℤ) =
    _
  simp [periodicCoordinate_val]

theorem liftedHorizontalReflect_adj (t : ℤ) (ht : Even t) {u v : RotatedVertex}
    (huv : rotatedLattice.Adj u v) :
    rotatedLattice.Adj (liftedHorizontalReflect t ht u) (liftedHorizontalReflect t ht v) := by
  refine ⟨huv.1, ?_⟩
  change |(t - u.val.2) - (t - v.val.2)| = 1
  have heq : (t - u.val.2) - (t - v.val.2) = -(u.val.2 - v.val.2) := by ring
  rw [heq, abs_neg]
  exact huv.2

theorem liftedHorizontalReflect_index (hNp : 0 < N) (hMp : 0 < M)
    (t : ℤ) (ht : Even t) {u v : RotatedVertex} (huv : rotatedLattice.Adj u v) :
    liftedEdgeIndex hNp hMp (liftedHorizontalReflect t ht u) (liftedHorizontalReflect t ht v) =
      ((liftedEdgeIndex hNp hMp u v).1,
        periodicReflect hMp (t + 1) (liftedEdgeIndex hNp hMp u v).2) := by
  have hdist := huv.2
  have hsum : max (t - u.val.2) (t - v.val.2) = t + 1 - max u.val.2 v.val.2 := by
    grind
  apply Prod.ext
  · rfl
  · change periodicCoordinate hMp (max (t - u.val.2) (t - v.val.2)) =
      periodicReflect hMp (t + 1) (periodicCoordinate hMp (max u.val.2 v.val.2))
    rw [hsum, periodicReflect_periodicCoordinate]

/-! # Reflection of the diamond torus endpoints -/

/-- The canonical integer representative of a primal face. -/
def canonicalPrimalLift (v : FaceVertex N M true) : RotatedVertex :=
  ⟨(v.val.1.val, v.val.2.val), by
    change Even ((v.val.1.val : ℤ) + v.val.2.val)
    exact_mod_cast Nat.even_iff.mpr (by
      simpa [checker, decide_eq_true_eq] using v.property)⟩

def reflectPrimalFace (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (t : ℤ) (ht : Even t) (v : FaceVertex N M true) : FaceVertex N M true :=
  liftedFaceVertex hN hM hNp hMp (liftedHorizontalReflect t ht (canonicalPrimalLift v))

theorem reflectPrimalFace_val (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (t : ℤ) (ht : Even t) (v : FaceVertex N M true) :
    (reflectPrimalFace hN hM hNp hMp t ht v).val =
      (v.val.1, periodicReflect hMp t v.val.2) := by
  apply Prod.ext
  · apply periodicCoordinate_nat <;> assumption
  · rfl

def reflectPrimalFaceEquiv (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (t : ℤ) (ht : Even t) : FaceVertex N M true ≃ FaceVertex N M true where
  toFun := reflectPrimalFace hN hM hNp hMp t ht
  invFun := reflectPrimalFace hN hM hNp hMp t ht
  left_inv v := by
    apply Subtype.ext
    rw [reflectPrimalFace_val, reflectPrimalFace_val]
    exact Prod.ext rfl ((periodicReflect hMp t).left_inv v.val.2)
  right_inv v := by
    apply Subtype.ext
    rw [reflectPrimalFace_val, reflectPrimalFace_val]
    exact Prod.ext rfl ((periodicReflect hMp t).left_inv v.val.2)

theorem reflectPrimalFace_projects (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t) (u : RotatedVertex) :
    reflectPrimalFace hN hM hNp hMp t ht (liftedFaceVertex hN hM hNp hMp u) =
      liftedFaceVertex hN hM hNp hMp (liftedHorizontalReflect t ht u) := by
  apply Subtype.ext
  rw [reflectPrimalFace_val]
  exact Prod.ext rfl (periodicReflect_periodicCoordinate hMp t u.val.2)

/-- The actual indexed edge reflection has its offset t+1, while primal
vertices reflect with offset t. This retains the midpoint convention. -/
def reflectEdgeIndex (hMp : 0 < M) (t : ℤ) : (Fin N × Fin M) ≃ (Fin N × Fin M) :=
  Equiv.prodCongr (Equiv.refl _) (periodicReflect hMp (t + 1))

theorem reflectPrimalFace_edge (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t) (e : Fin N × Fin M) :
    s(reflectPrimalFace hN hM hNp hMp t ht (faceEndpoint hN hM true e false),
      reflectPrimalFace hN hM hNp hMp t ht (faceEndpoint hN hM true e true)) =
    s(faceEndpoint hN hM true (reflectEdgeIndex hMp t e) false,
      faceEndpoint hN hM true (reflectEdgeIndex hMp t e) true) := by
  rw [← edgeLift_projects hN hM hNp hMp e false,
    ← edgeLift_projects hN hM hNp hMp e true,
    reflectPrimalFace_projects, reflectPrimalFace_projects]
  have h := liftedFaceEndpoints_eq hN hM hNp hMp
    (liftedHorizontalReflect t ht (edgeLift e false))
    (liftedHorizontalReflect t ht (edgeLift e true))
    (liftedHorizontalReflect_adj t ht (edgeLift_adj e))
  rw [liftedHorizontalReflect_index hNp hMp t ht (edgeLift_adj e), edgeLift_index] at h
  exact h

theorem reflectEdgeIndex_involutive (hMp : 0 < M) (t : ℤ) :
    Function.Involutive (reflectEdgeIndex (N := N) hMp t) := by
  intro e
  exact Prod.ext rfl ((periodicReflect hMp (t + 1)).left_inv e.2)

def reflectRCConfig (hMp : 0 < M) (t : ℤ) (A : RCConfig N M) : RCConfig N M :=
  fun e => A (reflectEdgeIndex hMp t e)

theorem reflectRCConfig_involutive (hMp : 0 < M) (t : ℤ) :
    Function.Involutive (reflectRCConfig (N := N) hMp t) := by
  intro A
  funext e
  exact congrArg A (reflectEdgeIndex_involutive hMp t e)

theorem diamondOpenGraph_reflect_adj (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t) (A : RCConfig N M)
    {u v : FaceVertex N M true} (huv : (diamondOpenGraph hN hM true A).Adj u v) :
    (diamondOpenGraph hN hM true (reflectRCConfig hMp t A)).Adj
      (reflectPrimalFace hN hM hNp hMp t ht u) (reflectPrimalFace hN hM hNp hMp t ht v) := by
  rw [diamondOpenGraph, SimpleGraph.fromEdgeSet_adj] at huv ⊢
  obtain ⟨⟨e,he,hpair⟩,hne⟩ := huv
  refine ⟨⟨reflectEdgeIndex hMp t e, ?_, ?_⟩,
    (reflectPrimalFaceEquiv hN hM hNp hMp t ht).injective.ne hne⟩
  · simpa [reflectRCConfig, reflectEdgeIndex_involutive hMp t e] using he
  · have h := congrArg (Sym2.map (reflectPrimalFace hN hM hNp hMp t ht)) hpair
    exact h.trans (reflectPrimalFace_edge hN hM hNp hMp t ht e)

/-- Horizontal reflection is an isomorphism of the actual open primal graphs. -/
def diamondReflectIso (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t) (A : RCConfig N M) :
    diamondOpenGraph hN hM true A ≃g
      diamondOpenGraph hN hM true (reflectRCConfig hMp t A) where
  toEquiv := reflectPrimalFaceEquiv hN hM hNp hMp t ht
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      have h' := diamondOpenGraph_reflect_adj hN hM hNp hMp t ht _ h
      change (diamondOpenGraph hN hM true (reflectRCConfig hMp t (reflectRCConfig hMp t A))).Adj
        ((reflectPrimalFaceEquiv hN hM hNp hMp t ht).symm
          (reflectPrimalFaceEquiv hN hM hNp hMp t ht u))
        ((reflectPrimalFaceEquiv hN hM hNp hMp t ht).symm
          (reflectPrimalFaceEquiv hN hM hNp hMp t ht v)) at h'
      simpa [reflectRCConfig_involutive hMp t A, Equiv.symm_apply_apply] using h'
    · exact diamondOpenGraph_reflect_adj hN hM hNp hMp t ht A

theorem clusterCount_reflect (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t) (A : RCConfig N M) :
    clusterCount hN hM true (reflectRCConfig hMp t A) = clusterCount hN hM true A :=
  Nat.card_congr (diamondReflectIso hN hM hNp hMp t ht A).connectedComponentEquiv.symm

/-! # Reflection symmetry of the exact indexed torus law -/

private theorem stateCount_reflect (hMp : 0 < M) (t : ℤ) (A : RCConfig N M) (b : Bool) :
    (Finset.univ.filter (fun e => reflectRCConfig hMp t A e = b)).card =
      (Finset.univ.filter (fun e => A e = b)).card := by
  apply Finset.card_bij
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ hab
    exact (reflectEdgeIndex hMp t).injective hab
  · intro e he
    refine ⟨reflectEdgeIndex hMp t e, ?_, reflectEdgeIndex_involutive hMp t e⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      simpa [reflectRCConfig, reflectEdgeIndex_involutive hMp t e] using
        (Finset.mem_filter.mp he).2⟩

theorem torusRCWeight_reflect (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCWeight hN hM q (reflectRCConfig hMp t A) = torusRCWeight hN hM q A := by
  rw [torusRCWeight, torusRCWeight, openCount, closedCount,
    stateCount_reflect, stateCount_reflect,
    clusterCount_reflect hN hM hNp hMp t ht]
  rfl

def reflectRCConfigEquiv (hMp : 0 < M) (t : ℤ) : RCConfig N M ≃ RCConfig N M where
  toFun := reflectRCConfig hMp t
  invFun := reflectRCConfig hMp t
  left_inv := reflectRCConfig_involutive hMp t
  right_inv := reflectRCConfig_involutive hMp t

theorem torusRCMass_reflect (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCMass hN hM q (reflectRCConfig hMp t A) = torusRCMass hN hM q A := by
  simp [*, torusRCMass, torusRCWeight_reflect]

/-- The normalized indexed-edge probability is invariant under an actual
horizontal reflection; no simple-graph approximation is involved. -/
theorem torusRCProbability_reflect (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E =
      torusRCProbability hN hM q (reflectRCConfig hMp t ⁻¹' E) := by
  rw [torusRCProbability_eq_sum, torusRCProbability_eq_sum]
  calc
    _ = ∑ A, E.indicator (torusRCMass hN hM q) (reflectRCConfigEquiv hMp t A) :=
      (Equiv.sum_comp (reflectRCConfigEquiv hMp t)
        (E.indicator (torusRCMass hN hM q))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      change (if reflectRCConfig hMp t A ∈ E then
        torusRCMass hN hM q (reflectRCConfig hMp t A) else 0) =
        if reflectRCConfig hMp t A ∈ E then torusRCMass hN hM q A else 0
      rw [torusRCMass_reflect hN hM hNp hMp t ht]

/-! # The reflected FKG connection across a double-height rectangle -/

/-- Reflection maps every sampled open edge to the corresponding sampled
open edge of the reflected configuration, with unchanged horizontal strip. -/
abbrev liftedReflectionStripHom (hNp : 0 < N) (hMp : 0 < M) (t : ℤ) (ht : Even t)
    (A : RCConfig N M) (a b : ℤ) :
    liftedStripGraph hNp hMp (reflectRCConfig hMp t A) a b →g
      liftedStripGraph hNp hMp A a b where
  toFun := liftedHorizontalReflect t ht
  map_rel' := by
    intro u v huv
    refine ⟨liftedHorizontalReflect_adj t ht huv.1, ?_, huv.2.2⟩
    rw [liftedHorizontalReflect_index hNp hMp t ht huv.1]
    exact huv.2.1

/-- Connection from (i,0) to (i,2n) within [0,3n] times [0,2n]. -/
def rectangleDoubleConnection (hNp : 0 < N) (hMp : 0 < M) (n : ℕ)
    (i : Fin (3 * n + 1)) : Set (RCConfig N M) :=
  {A | ∃ u v : RotatedVertex,
    u.val = ((i.val : ℤ), 0) ∧ v.val = ((i.val : ℤ), 2 * (n : ℤ)) ∧
      ∃ w : (liftedStripGraph hNp hMp A 0 (3 * n)).Walk u v,
        ∀ z ∈ w.support, 0 ≤ z.val.2 ∧ z.val.2 ≤ 2 * n}

theorem rectanglePair_reflected_inter_subset (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i j : Fin (3 * n + 1)) :
    rectanglePairConnection hNp hMp n i j ∩
      (reflectRCConfig hMp (2 * n) ⁻¹' rectanglePairConnection hNp hMp n i j) ⊆
      rectangleDoubleConnection hNp hMp n i := by
  rintro A ⟨⟨u,v,hu,hv,w,hw⟩,⟨u',v',hu',hv',w',hw'⟩⟩
  let ht : Even (2 * (n : ℤ)) := ⟨n,by ring⟩
  have hmatch : liftedHorizontalReflect (2 * n) ht v' = v := by
    apply Subtype.ext
    rw [hv]
    change (v'.val.1, 2 * n - v'.val.2) = _
    rw [hv']
    ring
  subst v
  refine ⟨u,liftedHorizontalReflect (2 * n) ht u',hu,?_,
    w.append (w'.map (liftedReflectionStripHom hNp hMp (2 * n) ht A 0 (3 * n))).reverse,?_⟩
  · change (u'.val.1, 2 * n - u'.val.2) = _
    rw [hu']
    simp
  · intro z hz
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with hz | hz
    · have h := hw z hz
      omega
    · have hz' := List.mem_of_mem_tail hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_map] at hz'
      obtain ⟨z',hzmem,heq⟩ := List.mem_map.mp hz'
      subst z
      have h := hw' z' hzmem
      change 0 ≤ 2 * n - z'.val.2 ∧ 2 * n - z'.val.2 ≤ 2 * n
      omega

private theorem rectanglePair_walk_mono {V : Type*} {G H : SimpleGraph V}
    (hGH : G ≤ H) {u v : V} (w : G.Walk u v) :
    ∃ w' : H.Walk u v, w'.support = w.support := by
  induction w with
  | nil => solve_by_elim
  | @cons u v w hadj p ih =>
    obtain ⟨p',hp⟩ := ih
    exact ⟨.cons (hGH hadj) p',by simp_all⟩

theorem rectanglePairConnection_mono (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i j : Fin (3 * n + 1)) {A B : RCConfig N M} (hAB : A ≤ B)
    (hA : A ∈ rectanglePairConnection hNp hMp n i j) :
    B ∈ rectanglePairConnection hNp hMp n i j := by
  obtain ⟨u,v,hu,hv,w,hw⟩ := hA
  obtain ⟨w',hs⟩ := rectanglePair_walk_mono
    (liftedStripGraph_mono hNp hMp 0 (3 * n) hAB) w
  exact ⟨u,v,hu,hv,w',by simpa [hs] using hw⟩

/-- The reflected-pair FKG step in the source, with the exact torus-law
reflection and explicit local paths. -/
theorem rectangleDouble_probability_ge_pair_sq (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (q : Set.Ici 1)
    (n : ℕ) (i j : Fin (3 * n + 1)) :
    torusRCProbability hN hM q (rectanglePairConnection hNp hMp n i j) ^ 2 ≤
      torusRCProbability hN hM q (rectangleDoubleConnection hNp hMp n i) := by
  let E := rectanglePairConnection hNp hMp n i j
  let T : RCConfig N M → RCConfig N M := reflectRCConfig hMp (2 * n)
  have hE : ∀ ⦃A B⦄, A ≤ B → A ∈ E → B ∈ E :=
    fun {_ _} => rectanglePairConnection_mono hNp hMp n i j
  have hT : ∀ ⦃A B : RCConfig N M⦄, A ≤ B → T A ≤ T B := by
    solve_by_elim
  have h := torusRCProbability_inter_ge_mul hN hM q E (T ⁻¹' E)
    hE (fun {_ _} hAB => hE (hT hAB))
  rw [← torusRCProbability_reflect hN hM hNp hMp (2 * n)
    ⟨n,by ring⟩ q E] at h
  rw [pow_two]
  exact h.trans (torusRCProbability_mono hN hM q
    (rectanglePair_reflected_inter_subset hNp hMp n i j))

/-! # Iterating the reflected double-block connection bound -/

/-- Reflect the base double-height block into block j of the lifted chain. -/
def rectangleBlockEvent (hNp : 0 < N) (hMp : 0 < M) (n : ℕ)
    (i : Fin (3 * n + 1)) (j : ℕ) : Set (RCConfig N M) :=
  reflectRCConfig hMp (2 * n * (j + 1)) ⁻¹'
    rectangleDoubleConnection hNp hMp n i

theorem rectangleDoubleConnection_mono (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3 * n + 1)) {A B : RCConfig N M} (hAB : A ≤ B)
    (hA : A ∈ rectangleDoubleConnection hNp hMp n i) :
    B ∈ rectangleDoubleConnection hNp hMp n i := by
  obtain ⟨u,v,hu,hv,w,hw⟩ := hA
  refine ⟨u,v,hu,hv,w.map ⟨id,fun h => liftedStripGraph_mono hNp hMp 0 (3 * n) hAB h⟩,?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨z',hz',heq⟩ := List.mem_map.mp hz
  subst z; exact hw z' hz'

/-- FKG k times, using the exact reflection symmetry at every block. -/
theorem rectangleBlocks_probability_ge_power (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (q : Set.Ici 1)
    (n : ℕ) (i : Fin (3 * n + 1)) (k : ℕ) :
    torusRCProbability hN hM q (rectangleDoubleConnection hNp hMp n i) ^ k ≤
      torusRCProbability hN hM q {A | ∀ j < k, A ∈ rectangleBlockEvent hNp hMp n i j} := by
  let E : Fin k → Set (RCConfig N M) := fun j => rectangleBlockEvent hNp hMp n i j.val
  have h := torusRCProbability_finset_inter_ge_prod hN hM q Finset.univ E (by
    intro j A B hAB hA
    exact rectangleDoubleConnection_mono hNp hMp n i (fun e => hAB _) hA)
  have heq (j : Fin k) : torusRCProbability hN hM q (E j) =
      torusRCProbability hN hM q (rectangleDoubleConnection hNp hMp n i) :=
    (torusRCProbability_reflect hN hM hNp hMp (2 * n * (j.val + 1))
      ⟨n * (j.val + 1),by ring⟩ q _).symm
  simp_rw [heq] at h
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hset : {A | ∀ j ∈ Finset.univ, A ∈ E j} =
      {A | ∀ j < k, A ∈ rectangleBlockEvent hNp hMp n i j} := by
    ext A
    simp [Finset.mem_univ, true_implies]
    constructor
    · intro h j hj
      exact h ⟨j,hj⟩
    · intro h j
      exact h j.val j.isLt
  grind

/-! # Actual lifted connections supplied by the reflected blocks -/

/-- Positive double-block probability forces the endpoint parity required
for its prescribed lifted column. -/
theorem rectangleDoubleConnection_endpoint_even (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3 * n + 1))
    (hE : (rectangleDoubleConnection hNp hMp n i).Nonempty) : Even (i.val : ℤ) := by
  obtain ⟨A,u,v,hu,_,_,_⟩ := hE
  grind

/-! # Lifted paths avoiding the horizontal seam -/

/-- An actual open path in the lifted horizontal strip, with every vertex
also constrained to the prescribed vertical interval. -/
def liftedBoundedConnection (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b lo hi : ℤ) (u v : RotatedVertex) : Prop :=
  ∃ w : (liftedStripGraph hNp hMp A a b).Walk u v,
    ∀ z ∈ w.support, lo ≤ z.val.2 ∧ z.val.2 ≤ hi

/-- Every edge of a nonnegative lifted path below height M avoids row zero
of the indexed torus. -/
theorem liftedEdgeIndex_row_ne_zero (hNp : 0 < N) (hMp : 0 < M)
    {u v : RotatedVertex} (huv : rotatedLattice.Adj u v)
    (hu : 0 ≤ u.val.2 ∧ u.val.2 < M)
    (hv : 0 ≤ v.val.2 ∧ v.val.2 < M) :
    (liftedEdgeIndex hNp hMp u v).2.val ≠ 0 := by
  have hmax : 0 < max u.val.2 v.val.2 := by
    have hd := huv.2
    grind
  have hval := periodicCoordinate_val hMp (max u.val.2 v.val.2)
  rw [Int.emod_eq_of_lt hmax.le (max_lt hu.2 hv.2)] at hval
  change (periodicCoordinate hMp (max u.val.2 v.val.2)).val ≠ 0
  omega

private theorem walk_rebuild_away_seam (hNp : 0 < N) (hMp : 0 < M)
    (A B : RCConfig N M) (a b H : ℤ) (hH : H < M)
    (hagree : ∀ e : Fin N × Fin M, e.2.val ≠ 0 → A e = B e)
    {u v : RotatedVertex} (w : (liftedStripGraph hNp hMp A a b).Walk u v) :
    (∀ z ∈ w.support, 0 ≤ z.val.2 ∧ z.val.2 ≤ H) →
    ∃ w' : (liftedStripGraph hNp hMp B a b).Walk u v, w'.support = w.support := by
  induction w with
  | nil => exact fun _ => ⟨.nil,rfl⟩
  | @cons u v z huv p ih =>
    intro hw
    have hu := hw u (by simp)
    have hv := hw v (by simp)
    have huvB : (liftedStripGraph hNp hMp B a b).Adj u v := by
      refine ⟨huv.1,?_,huv.2.2⟩
      rw [← hagree _ (liftedEdgeIndex_row_ne_zero hNp hMp huv.1
        ⟨hu.1,hu.2.trans_lt hH⟩ ⟨hv.1,hv.2.trans_lt hH⟩)]
      exact huv.2.1 ..
    obtain ⟨p',hp'⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem u hz))
    exact ⟨.cons huvB p',by simp [hp']⟩

/-- Changing only the indexed seam edges leaves every bounded path below
height M unchanged. This is the locality needed before closing the seam. -/
theorem liftedBoundedConnection_congr_away_seam (hNp : 0 < N) (hMp : 0 < M)
    (A B : RCConfig N M) (a b lo hi : ℤ) (hlo : 0 ≤ lo) (hhi : hi < M)
    (hagree : ∀ e : Fin N × Fin M, e.2.val ≠ 0 → A e = B e)
    (u v : RotatedVertex) :
    liftedBoundedConnection hNp hMp A a b lo hi u v ↔
      liftedBoundedConnection hNp hMp B a b lo hi u v := by
  have hforward (A B : RCConfig N M)
      (heq : ∀ e : Fin N × Fin M, e.2.val ≠ 0 → A e = B e)
      (hconn : liftedBoundedConnection hNp hMp A a b lo hi u v) :
      liftedBoundedConnection hNp hMp B a b lo hi u v := by
    obtain ⟨w,hw⟩ := hconn
    obtain ⟨w',hs⟩ := walk_rebuild_away_seam hNp hMp A B a b hi hhi heq w
      (fun z hz => ⟨hlo.trans (hw z hz).1,(hw z hz).2⟩)
    exact ⟨w',by grind⟩
  exact ⟨hforward A B hagree, hforward B A (fun e he => (hagree e he).symm)⟩

/-- In particular, bounded connections are invariant under toggling any
seam edge. -/
theorem liftedBoundedConnection_toggle_seam (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b lo hi : ℤ) (hlo : 0 ≤ lo) (hhi : hi < M)
    (e : Fin N × Fin M) (he : e.2.val = 0) (u v : RotatedVertex) :
    liftedBoundedConnection hNp hMp A a b lo hi u v ↔
      liftedBoundedConnection hNp hMp (toggleEdge A e) a b lo hi u v := by
  apply liftedBoundedConnection_congr_away_seam hNp hMp A (toggleEdge A e)
    a b lo hi hlo hhi _ u v
  intro f hf
  exact (toggleEdge_away A (show f ≠ e by grind)).symm

/-! # Height-controlled chains for the seam-closing construction -/

/-- The chain from the bottom lift to height 2nk, retaining its actual
vertical range. This event avoids the seam whenever 2nk<M. -/
def boundedRectangleChain (hNp : 0 < N) (hMp : 0 < M) (n : ℕ)
    (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ)) (k : ℕ) : Set (RCConfig N M) :=
  {A | liftedBoundedConnection hNp hMp A 0 (3 * n) 0 (2 * n * k)
    (liftedChainSite i.val hi n 0) (liftedChainSite i.val hi n k)}

theorem rectangleBlockEvent_bounded_connection (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ)) (j : ℕ)
    (A : RCConfig N M) (hA : A ∈ rectangleBlockEvent hNp hMp n i j) :
    liftedBoundedConnection hNp hMp A 0 (3 * n)
      (2 * n * j) (2 * n * (j + 1))
      (liftedChainSite i.val hi n j) (liftedChainSite i.val hi n (j + 1)) := by
  obtain ⟨u,v,hu,hv,w,hw⟩ := hA
  let t : ℤ := 2 * n * (j + 1)
  let F := liftedReflectionStripHom hNp hMp t ⟨n * (j + 1),by ring⟩ A 0 (3 * n)
  have hstart : F v = liftedChainSite i.val hi n j := by
    apply Subtype.ext
    change (v.val.1,t-v.val.2) = _
    rw [hv]
    ext <;> dsimp [t,liftedChainSite,liftedColumnSite]; ring
  have hend : F u = liftedChainSite i.val hi n (j + 1) := by
    apply Subtype.ext
    change (u.val.1,t-u.val.2) = _
    simp [hu, t, liftedChainSite, liftedColumnSite]
  have hconn : liftedBoundedConnection hNp hMp A 0 (3 * n)
      (2 * n * j) t (F v) (F u) := by
    refine ⟨(w.map F).reverse,?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_reverse,List.mem_reverse,SimpleGraph.Walk.support_map] at hz
    obtain ⟨z',hzmem,heq⟩ := List.mem_map.mp hz
    subst z
    change 2 * n * j ≤ t - z'.val.2 ∧ t - z'.val.2 ≤ t
    grind
  simpa [hstart, hend] using hconn

theorem rectangleBlocks_subset_boundedChain (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ)) (k : ℕ) :
    {A | ∀ j < k, A ∈ rectangleBlockEvent hNp hMp n i j} ⊆
      boundedRectangleChain hNp hMp n i hi k := by
  intro A hA
  have hchain (l : ℕ) (hl : l ≤ k) : A ∈ boundedRectangleChain hNp hMp n i hi l := by
    induction l with
    | zero =>
      refine ⟨.nil,?_⟩
      simp [liftedChainSite,liftedColumnSite]
    | succ l ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      obtain ⟨p,hp⟩ := rectangleBlockEvent_bounded_connection hNp hMp n i hi l A
        (hA l (by omega))
      refine ⟨w.append p,?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · grind
      · have h := hp z (List.mem_of_mem_tail hz)
        grind
  exact hchain k le_rfl

theorem boundedRectangleChain_probability_ge (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (q : Set.Ici 1)
    (n : ℕ) (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ)) (k : ℕ) :
    torusRCProbability hN hM q (rectangleDoubleConnection hNp hMp n i) ^ k ≤
      torusRCProbability hN hM q (boundedRectangleChain hNp hMp n i hi k) :=
  (rectangleBlocks_probability_ge_power hN hM hNp hMp q n i k).trans
    (torusRCProbability_mono hN hM q (rectangleBlocks_subset_boundedChain hNp hMp n i hi k))

/-- The whole bounded chain is unchanged by any seam-edge toggle. -/
theorem boundedRectangleChain_toggle_seam (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (i : Fin (3 * n + 1)) (hi : Even (i.val : ℤ)) (k : ℕ)
    (hheight : 2 * n * k < M) (e : Fin N × Fin M) (he : e.2.val = 0)
    (A : RCConfig N M) :
    A ∈ boundedRectangleChain hNp hMp n i hi k ↔
      toggleEdge A e ∈ boundedRectangleChain hNp hMp n i hi k :=
  liftedBoundedConnection_toggle_seam hNp hMp A 0 (3 * n) 0
    (2 * n * k) le_rfl (by exact_mod_cast hheight) e he _ _

end PottsDiscontinuity.TorusRC
