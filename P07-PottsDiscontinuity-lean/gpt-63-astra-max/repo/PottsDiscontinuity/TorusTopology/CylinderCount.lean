module

public import PottsDiscontinuity.TorusTopology.BarrierEvent

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusTopology

open Finset SixVertex Torus TorusRC TorusLoops
open scoped Classical

section

variable {N M : ℕ}

/-! Indexed diamond walks and their integral conserved-chain witnesses.
Parallel indexed edges are retained, and either traversal direction is allowed. -/

/-- A walk retaining the index and direction of every traversed primal edge. -/
inductive IndexedWalk (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    FaceVertex N M true → FaceVertex N M true → Type
  | nil (u) : IndexedWalk hN hM A u u
  | forward (e : OpenDiamondEdge A) {v}
      (p : IndexedWalk hN hM A (faceEndpoint hN hM true e.val true) v) :
      IndexedWalk hN hM A (faceEndpoint hN hM true e.val false) v
  | backward (e : OpenDiamondEdge A) {v}
      (p : IndexedWalk hN hM A (faceEndpoint hN hM true e.val false) v) :
      IndexedWalk hN hM A (faceEndpoint hN hM true e.val true) v

namespace IndexedWalk
variable {hN : Even N} {hM : Even M} {A : RCConfig N M}
variable {u v : FaceVertex N M true}
open scoped Classical

/-- The integral signed indexed one-chain of a walk, embedded in Q. -/
def chain : {u v : FaceVertex N M true} → IndexedWalk hN hM A u v → OpenDiamondEdge A → ℚ
  | _,_,.nil _ => 0
  | _,_,.forward e p => Pi.single e 1 + chain p
  | _,_,.backward e p => -Pi.single e 1 + chain p

/-- The integer signed horizontal-seam intersection of the walk. -/
def winding : {u v : FaceVertex N M true} → IndexedWalk hN hM A u v → ℤ
  | _,_,.nil _ => 0
  | _,_,.forward e p => (if e.val.2.val=0 then -1 else 0) + winding p
  | _,_,.backward e p => -(if e.val.2.val=0 then -1 else 0) + winding p

/-- Every coordinate of the rational chain is an actual integer. -/
theorem chain_integral (p : IndexedWalk hN hM A u v) (e : OpenDiamondEdge A) :
    ∃ z : ℤ, chain p e = z := by
  induction p with
  | nil => solve_by_elim
  | forward d p ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(if e=d then 1 else 0)+z,?_⟩
    simp [chain, Pi.add_apply, Pi.single_apply, hz]
  | backward d p ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨-(if e=d then 1 else 0)+z,?_⟩
    simp [chain, Pi.add_apply, Pi.neg_apply, Pi.single_apply, hz]

/-- Boundary telescopes to terminal vertex minus initial vertex. -/
theorem boundary_chain (p : IndexedWalk hN hM A u v) :
    diamondBoundary hN hM A (chain p) = Pi.single v 1 - Pi.single u 1 := by
  induction p with
  | nil => simp [chain]
  | forward e p ih =>
    simp [chain, diamondBoundary_single, ih, Pi.add_apply, Pi.sub_apply]
  | backward e p ih =>
    simp [chain, map_neg, diamondBoundary_single, ih, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]

/-- The rational seam functional is exactly the embedded integer walk winding. -/
theorem winding_chain (p : IndexedWalk hN hM A u v) :
    diamondWindingY A (chain p) = winding p := by
  induction p with
  | nil => simp [chain,winding,diamondWindingY]
  | forward e p ih =>
    change ∑ d, diamondSeamCrossY d.val * ((Pi.single e 1 : OpenDiamondEdge A → ℚ) d + chain p d) = _
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    change (∑ d, diamondSeamCrossY d.val * (Pi.single e 1 : OpenDiamondEdge A → ℚ) d) +
      diamondWindingY A (chain p) = _
    rw [ih]
    simp [Pi.single_apply,mul_ite,diamondSeamCrossY,winding]
  | backward e p ih =>
    change ∑ d, diamondSeamCrossY d.val * (-(Pi.single e 1 : OpenDiamondEdge A → ℚ) d + chain p d) = _
    simp_rw [mul_add,mul_neg]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
    change -(∑ d, diamondSeamCrossY d.val * (Pi.single e 1 : OpenDiamondEdge A → ℚ) d) +
      diamondWindingY A (chain p) = _
    rw [ih]
    simp [Pi.single_apply,mul_ite,diamondSeamCrossY,winding]

/-- Every nonzero chain coefficient belongs to the initial vertex's cluster. -/
theorem chain_supported (p : IndexedWalk hN hM A u v) :
    ∀ e : OpenDiamondEdge A,
      diamondEdgeCluster hN hM A e ≠ (diamondOpenGraph hN hM true A).connectedComponentMk u →
        chain p e = 0 := by
  induction p with
  | nil => intro e _; rfl
  | @forward e v p ih =>
    intro d hd
    have hde : d ≠ e := by intro he; subst d; contradiction
    simp [chain, Pi.add_apply, Pi.single_apply, hde, ite_false, zero_add, ih d (by
      rwa [← SimpleGraph.ConnectedComponent.sound
        (diamond_endpoints_reachable hN hM A e.val e.property)])]
  | @backward e v p ih =>
    intro d hd
    have hcomp := SimpleGraph.ConnectedComponent.sound
      (diamond_endpoints_reachable hN hM A e.val e.property)
    have hde : d ≠ e := by intro he; subst d; contradiction
    simp [*, chain, Pi.add_apply, Pi.neg_apply, Pi.single_apply, hde, ih]

end IndexedWalk

/-- Every finite open connectivity witness can be lifted to an indexed walk. -/
theorem exists_indexedWalk_of_reachable (hN : Even N) (hM : Even M) (A : RCConfig N M)
    {u v : FaceVertex N M true} (h : (diamondOpenGraph hN hM true A).Reachable u v) :
    Nonempty (IndexedWalk hN hM A u v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => solve_by_elim
  | @cons u v w hadj p ih =>
    obtain ⟨p'⟩ := ih
    rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨e,he,hep⟩,_⟩ := hadj
    rcases Sym2.eq_iff.1 hep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨.forward ⟨e,he⟩ p'⟩
    · exact ⟨.backward ⟨e,he⟩ p'⟩

end

section

variable {N M : ℕ}

/-! An integer winding divisor gives a modular vertex phase, constant on
seam-closed components. The construction integrates indexed walks, so parallel
edges and their seam crossings are retained. -/

/-- An integral cycle-flux divisor in one primal cluster gives an actual
modular potential for the seam cocycle on all edges of that cluster. -/
theorem exists_winding_phase_of_integral_divisor
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (b : ℕ)
    (hdiv : ∀ f : diamondCycleSpace hN hM A,
      SupportedOnDiamondCluster hN hM A c f →
      (∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e = z) →
      ∃ z : ℤ, diamondWindingY A f.val = ((b*z : ℤ) : ℚ)) :
    ∃ g : FaceVertex N M true → ZMod b,
      ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e = c →
        g (faceEndpoint hN hM true e.val true) - g (faceEndpoint hN hM true e.val false) =
          if e.val.2.val=0 then -1 else 0 := by
  obtain ⟨u₀,hu₀⟩ : ∃ u : FaceVertex N M true,
      (diamondOpenGraph hN hM true A).connectedComponentMk u = c := by
    induction c using Quot.inductionOn with
    | h u => solve_by_elim
  let V := {u : FaceVertex N M true // (diamondOpenGraph hN hM true A).connectedComponentMk u = c}
  have hpaths (u : V) :=
    exists_indexedWalk_of_reachable hN hM A
      (SimpleGraph.ConnectedComponent.eq.1 (hu₀.trans u.property.symm))
  let p (u : V) := Classical.choice (hpaths u)
  let g : FaceVertex N M true → ZMod b := fun u =>
    if hu : (diamondOpenGraph hN hM true A).connectedComponentMk u = c
      then (p ⟨u,hu⟩).winding else 0
  refine ⟨g,?_⟩
  intro e hec
  have ht :=
    (SimpleGraph.ConnectedComponent.sound
      (diamond_endpoints_reachable hN hM A e.val e.property)).symm.trans hec
  let pu := p ⟨faceEndpoint hN hM true e.val false,hec⟩
  let pv := p ⟨faceEndpoint hN hM true e.val true,ht⟩
  let F := pu.chain + Pi.single e 1 - pv.chain
  let f : diamondCycleSpace hN hM A := ⟨F,by
    change _ = 0
    simp [F, map_sub, pu.boundary_chain, pv.boundary_chain, diamondBoundary_single, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]⟩
  have hs : SupportedOnDiamondCluster hN hM A c f := by
    intro d hd
    have hde : d ≠ e := by intro he; subst d; contradiction
    change pu.chain d + (Pi.single e 1 : OpenDiamondEdge A → ℚ) d - pv.chain d = 0
    simp [*, pu.chain_supported, pv.chain_supported, hde]
  have hint : ∀ d : OpenDiamondEdge A, ∃ z : ℤ, f.val d = z := by
    intro d
    obtain ⟨zu,hzu⟩ := pu.chain_integral d
    obtain ⟨zv,hzv⟩ := pv.chain_integral d
    refine ⟨zu+(if d=e then 1 else 0)-zv,?_⟩
    change pu.chain d + (Pi.single e 1 : OpenDiamondEdge A → ℚ) d - pv.chain d = _
    simp [hzu, hzv, Pi.single_apply]
  let s := if e.val.2.val=0 then -1 else 0
  have hw : diamondWindingY A f.val = (pu.winding+s-pv.winding : ℤ) := by
    change diamondWindingY A (pu.chain + Pi.single e 1 - pv.chain) = _
    unfold diamondWindingY
    simp [Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    change diamondWindingY A pu.chain +
      (∑ d, diamondSeamCrossY d.val * (Pi.single e 1 : OpenDiamondEdge A → ℚ) d) -
      diamondWindingY A pv.chain = _
    rw [pu.winding_chain,pv.winding_chain]
    simp [Pi.single_apply,mul_ite,diamondSeamCrossY,s]
  obtain ⟨z,hz⟩ := hdiv f hs hint
  have hcast := congrArg (fun z : ℤ => (z : ZMod b)) (by exact_mod_cast (hw.symm.trans hz))
  simp [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] at hcast
  have hg : g (faceEndpoint hN hM true e.val true) -
      g (faceEndpoint hN hM true e.val false) = s := by
    have hf₀ : (diamondOpenGraph hN hM true A).connectedComponentMk
        (faceEndpoint hN hM true e.val false) = c := hec
    dsimp [g]
    rw [dite_eq_left ht,dite_eq_left hf₀]
    linear_combination -hcast
  simp [hg, s]

/-! Crossing the seam-closed cylinder from nonzero conserved vertical winding.
A component potential proves the geometric implication while retaining the
actual seam-closed cylinder of `TorusRC/AnnularExclusion.lean` and its bottom/top rows. -/

/-- A vertex reaches the top boundary in the actual seam-closed cylinder. -/
def cylinderReachesTop (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (u : FaceVertex N M true) : Prop :=
  ∃ v, v.val.2.val+1=M ∧ (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Reachable u v

end

section

variable {N M b : ℕ}

/-! Conserved seam flux splits equally among the modular phases. Each phase
of a chain winding b times has nonzero flux; this retains integer multiplicity. -/

/-- Signed chain flux across the horizontal seam from a specified vertex phase. -/
def phaseFlux (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (g : FaceVertex N M true → ZMod b) (k : ZMod b) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  ∑ e with e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k, f e

/-- Conservation gives the same seam flux at adjacent phases. -/
theorem phaseFlux_successor_eq
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (k : ZMod b) : phaseFlux hN hM A g (k+1) f.val = phaseFlux hN hM A g k f.val := by
  let P : FaceVertex N M true → ℚ := fun u => if g u=k then 1 else 0
  have hp := diamondBoundary_pairing hN hM A P f.val
  rw [f.property] at hp
  simp [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hp
  have hterm (e : OpenDiamondEdge A) :
      diamondCoboundary hN hM A P e * f.val e =
        (if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k+1 then f.val e else 0) -
        (if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k then f.val e else 0) := by
    by_cases hc : diamondEdgeCluster hN hM A e=c
    · have he := hg e hc
      by_cases hy : e.val.2.val=0
      · simp [hy,ite_true] at he
        have heq : g (faceEndpoint hN hM true e.val true)=k ↔
            g (faceEndpoint hN hM true e.val false)=k+1 := by
          constructor
          · intro h
            rw [h] at he
            linear_combination -he
          · intro h
            rw [h] at he
            linear_combination he
        simp [diamondCoboundary_apply, P, heq, sub_mul, ite_mul, hy]
      · simp [hy,ite_false] at he
        simp [diamondCoboundary_apply,P,sub_eq_zero.1 he,hy]
    · simp [hs e hc]
  apply sub_eq_zero.1
  unfold phaseFlux
  simp [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← hterm]
  exact hp.symm

/-- There are b equal phase fluxes; a total winding b makes each equal -1. -/
theorem phaseFlux_eq_neg_one
    (hN : Even N) (hM : Even M) (A : RCConfig N M) (hb : 0 < b)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (hw : diamondWindingY A f.val = b) (k : ZMod b) :
    phaseFlux hN hM A g k f.val = -1 := by
  let : NeZero b := ⟨hb.ne'⟩
  have hn (n : ℕ) : phaseFlux hN hM A g n f.val = phaseFlux hN hM A g 0 f.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,phaseFlux_successor_eq hN hM A c g hg f hs,ih]
  have hall (t : ZMod b) : phaseFlux hN hM A g t f.val = phaseFlux hN hM A g 0 f.val := by
    simpa using hn t.val
  have htotal : ∑ t : ZMod b, phaseFlux hN hM A g t f.val = -diamondWindingY A f.val := by
    unfold phaseFlux
    simp [Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ e : OpenDiamondEdge A, if e.val.2.val=0 then f.val e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hy : e.val.2.val=0
        · simp [hy]
        · simp [hy]
      _ = _ := by
        unfold diamondWindingY
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hy : e.val.2.val=0 <;> simp [diamondSeamCrossY,hy]
  simp_rw [hall] at htotal
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,hw] at htotal
  have h0 : phaseFlux hN hM A g 0 f.val = -1 := by
    have hbq : (b : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hbq
    simpa
  rw [hall,h0]

/-! Each nonzero modular phase flux forces a genuine bottom-to-top cylinder
component. Distinct phases cannot belong to the same seam-closed cluster. -/

/-- The seam-closed cylinder is a subgraph of the original primal graph. -/
theorem seamClosed_graph_le (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    diamondOpenGraph hN hM true (torusRCSeamClosed A) ≤ diamondOpenGraph hN hM true A := by
  intro u v huv
  rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at huv ⊢
  obtain ⟨⟨e,he,hep⟩,hne⟩ := huv
  have hy : e.2.val ≠ 0 := by intro hy; simp [torusRCSeamClosed,hy] at he
  have hAe : A e=true := by simpa [torusRCSeamClosed, hy] using he
  tauto

/-- A winding phase is constant along an actual seam-closed component. -/
theorem winding_phase_eq_of_cylinder_reachable
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    {u v : FaceVertex N M true}
    (hu : (diamondOpenGraph hN hM true A).connectedComponentMk u=c)
    (hr : (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Reachable u v) : g u=g v := by
  have hadj {w z : FaceVertex N M true}
      (hw : (diamondOpenGraph hN hM true A).connectedComponentMk w=c)
      (h : (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Adj w z) : g w=g z := by
    rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨e,he,hep⟩,_⟩ := h
    have hy : e.2.val ≠ 0 := by intro hy; simp [torusRCSeamClosed,hy] at he
    have hAe : A e=true := by simpa [torusRCSeamClosed, hy] using he
    rcases Sym2.eq_iff.1 hep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hv := hg ⟨e,hAe⟩ hw
      simp [hy,ite_false] at hv
      exact (sub_eq_zero.1 hv).symm
    · have hv := hg ⟨e,hAe⟩
        ((SimpleGraph.ConnectedComponent.sound (diamond_endpoints_reachable hN hM A e hAe)).trans hw)
      simp [hy,ite_false] at hv
      exact sub_eq_zero.1 hv
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail w z hr hwz ih =>
    exact ih.trans (hadj ((SimpleGraph.ConnectedComponent.sound
      (((SimpleGraph.reachable_iff_reflTransGen u w).2 hr).mono (seamClosed_graph_le hN hM A))).symm.trans hu) hwz)

/-- Every phase of a chain with winding b has a bottom-to-top cylinder cluster
inside its original primal component. -/
theorem exists_cylinder_crossing_at_each_phase
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (A : RCConfig N M) (hb : 0 < b)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (hw : diamondWindingY A f.val = b) (k : ZMod b) :
    ∃ u : FaceVertex N M true, u.val.2.val=0 ∧
      (diamondOpenGraph hN hM true A).connectedComponentMk u=c ∧
        g u=k ∧ cylinderReachesTop hN hM A u := by
  by_contra hn
  let P : FaceVertex N M true → ℚ := fun u =>
    if g u=k ∧ cylinderReachesTop hN hM A u then 1 else 0
  have hp := diamondBoundary_pairing hN hM A P f.val
  rw [f.property] at hp
  simp [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hp
  have hterm (e : OpenDiamondEdge A) :
      diamondCoboundary hN hM A P e * f.val e =
        if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k+1 then f.val e else 0 := by
    by_cases hc : diamondEdgeCluster hN hM A e=c
    · have he := hg e hc
      by_cases hy : e.val.2.val=0
      · simp [hy,ite_true] at he
        have hty : (faceEndpoint hN hM true e.val true).val.2.val+1=M := by
          obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hMp.ne'
          have hz : e.val.2=0 := Fin.ext hy
          have hep : (faceEndpoint hN hM true e.val true).val.2=prv e.val.2 := by
            cases hcheck : checker e.val <;> simp [faceEndpoint,faceEndpointRaw,hcheck]
          simp [*]
        have ht : cylinderReachesTop hN hM A (faceEndpoint hN hM true e.val true) :=
          ⟨_,hty,SimpleGraph.Reachable.refl _⟩
        have hfalse : P (faceEndpoint hN hM true e.val false)=0 := by
          dsimp [P]
          split_ifs with h
          · exact (hn ⟨_,by
            simp [faceEndpoint_false_y, hy],hc,h.1,h.2⟩).elim
          · rfl
        have heq : g (faceEndpoint hN hM true e.val true)=k ↔
            g (faceEndpoint hN hM true e.val false)=k+1 := by
          constructor
          · intro h; rw [h] at he; linear_combination -he
          · intro h; rw [h] at he; linear_combination he
        simp [diamondCoboundary_apply, hfalse, P, ht, heq, ite_mul, hy]
      · simp [hy,ite_false] at he
        have hr := diamond_endpoints_reachable hN hM (torusRCSeamClosed A) e.val
          (by simp [torusRCSeamClosed,hy,e.property])
        have htop : cylinderReachesTop hN hM A (faceEndpoint hN hM true e.val true) ↔
            cylinderReachesTop hN hM A (faceEndpoint hN hM true e.val false) := by
          constructor
          · rintro ⟨v,hv,hvR⟩; exact ⟨v,hv,hr.trans hvR⟩
          · rintro ⟨v,hv,hvR⟩; exact ⟨v,hv,hr.symm.trans hvR⟩
        simp [diamondCoboundary_apply,P,sub_eq_zero.1 he,propext htop,hy]
    · simp [hs e hc]
  have hz : phaseFlux hN hM A g (k+1) f.val=0 := by
    unfold phaseFlux
    rw [Finset.sum_filter]
    simp_rw [← hterm]
    exact hp.symm
  rw [phaseFlux_eq_neg_one hN hM A hb c g hg f hs hw] at hz
  contradiction

end

section

variable {N M : ℕ}

/-! U counts positive winding with multiplicity. Positive-winding loops belong
to different original primal clusters, by the degree-two conservation law. -/

/-- The loops with strictly positive signed vertical winding. -/
def positiveVerticalLoops (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Finset (Loop hN hM (rcSmoothing A)) :=
  univ.filter fun q => 0 < loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q

/-- The phase slots of all positive loops, with their actual winding multiplicity. -/
abbrev VerticalPhaseIndex (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :=
  Σ q : (positiveVerticalLoops hN hM j A),
    Fin ((loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q.val).toNat)

lemma sum_vertical_winding_zero (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    ∑ q : Loop hN hM (rcSmoothing A),
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q = 0 := by
  rw [← Finset.sum_fiberwise univ (loopPrimalCluster hN hM A) (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j)]; simp [sum_vertical_winding_at_cluster_zero,Finset.sum_const_zero]

/-- Positive winding, summed with multiplicity, is exactly U. -/
theorem sum_positive_vertical_winding_eq_U
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    ∑ q ∈ positiveVerticalLoops hN hM j A,
      (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat =
        rcVerticalWinding hN hM j A := by
  have hid (z : ℤ) : z.natAbs+z = 2*z.toNat := by
    omega
  have hs := Finset.sum_congr (s₁ := (univ : Finset (Loop hN hM (rcSmoothing A)))) rfl
    (fun q _ => hid (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q))
  rw [Finset.sum_add_distrib,sum_vertical_winding_zero,add_zero,← Finset.mul_sum] at hs
  have hnat : verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j =
      2 * ∑ q : Loop hN hM (rcSmoothing A),
        (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat := by
    exact_mod_cast hs
  have hU := two_mul_verticalWindingCount hN (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j
  change 2 * rcVerticalWinding hN hM j A = _ at hU
  grind [positiveVerticalLoops, Finset.sum_filter]

/-- The number of phase slots is U, including all multiple windings. -/
theorem card_verticalPhaseIndex (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Fintype.card (VerticalPhaseIndex hN hM j A) = rcVerticalWinding hN hM j A := by
  rw [Fintype.card_sigma]
  simp [Fintype.card_fin]
  exact (Finset.sum_coe_sort (positiveVerticalLoops hN hM j A)
    (fun q => (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat)).trans
      (sum_positive_vertical_winding_eq_U hN hM j A)

lemma width_pos_of_loop (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A)) : 0 < N := by
  induction q using Quotient.inductionOn with
  | h d => exact Fin.pos d.val.1.1

/-- Distinct positive-winding loops are incident to distinct primal clusters. -/
theorem positive_vertical_loops_primalCluster_injective
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Function.Injective (fun q : positiveVerticalLoops hN hM j A => loopPrimalCluster hN hM A q.val) := by
  intro q r hqr
  apply Subtype.ext
  by_contra hne
  have hq := (Finset.mem_filter.1 q.property).2
  have hr := (Finset.mem_filter.1 r.property).2
  let c := loopPrimalCluster hN hM A q.val
  let S := univ.filter fun t =>
    loopPrimalCluster hN hM A t=c ∧
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j t ≠ 0
  have hcard : S.card ≤ 2 := (Finset.card_le_card (by
    intro t ht
    grind [windingLoopSet, Finset.mem_filter])).trans
    (windingLoops_per_primalCluster_le_two hN hM ⟨0,width_pos_of_loop hN hM A q.val⟩ j A c)
  have hpair : {q.val,r.val} ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.1 ht with h | h
    · subst t
      simp [S,c,hq.ne']
    · have h := Finset.mem_singleton.1 h
      subst t
      simp [S,c,hqr,hr.ne']
  have hc : ({q.val,r.val} : Finset (Loop hN hM (rcSmoothing A))).card=2 := by simp [hne]
  have hsum : ∑ t ∈ S,
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j t = 0 := by
    have hS : S = (univ.filter fun t => loopPrimalCluster hN hM A t=c).filter
        (fun t => loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j t ≠ 0) := by
      ext t
      simp [S]
    rw [hS,Finset.sum_filter_ne_zero]
    exact sum_vertical_winding_at_cluster_zero ..
  rw [(Finset.eq_of_subset_of_card_le hpair (by omega)).symm,Finset.sum_pair hne] at hsum
  omega

/-! A loop of positive vertical winding b gives b distinct crossing clusters
in the seam-closed cylinder, all within its original incident primal cluster. -/

/-- All phases of one positive-winding loop yield distinct actual cylinder
clusters. This is the multiplicity step in the proof that `U ≥ r` gives `r` distinct
bottom-to-top clusters after the seam row is closed (`hUr_proved`). -/
theorem cylinder_crossings_of_positive_vertical_loop
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (j : Fin M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A))
    (hq : 0 < loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q) :
    ∃ x : Fin ((loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat) →
        FaceVertex N M true,
      (∀ i, (x i).val.2.val=0 ∧
        (diamondOpenGraph hN hM true A).connectedComponentMk (x i)=loopPrimalCluster hN hM A q ∧
        cylinderReachesTop hN hM A (x i)) ∧
      ∀ i k, i ≠ k → ¬ (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Reachable (x i) (x k) := by
  let b := (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat
  let c := loopPrimalCluster hN hM A q
  have hdiv : ∀ f : diamondCycleSpace hN hM A,
      SupportedOnDiamondCluster hN hM A c f →
      (∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e=z) →
      ∃ z : ℤ, diamondWindingY A f.val=(b*z : ℤ) := by
    intro f hs hint
    obtain ⟨z,hz⟩ := incident_vertical_winding_divides_integral_cycle hN hM
      ⟨0,width_pos_of_loop hN hM A q⟩ j A q hq.ne' f hs hint
    grind
  obtain ⟨g,hg⟩ := exists_winding_phase_of_integral_divisor hN hM A c b hdiv
  have hex (i : Fin b) :=
    exists_cylinder_crossing_at_each_phase hN hM hMp A (by omega) c g hg
      (loopBoundaryCycle hN hM A q) (loopBoundaryCycle_supported hN hM A q) (by
        rw [loopBoundaryCycle_windingY hN hM hMp j A q]
        exact_mod_cast (Int.toNat_of_nonneg hq.le).symm) i.val
  choose x hx using hex
  refine ⟨x,fun i => ⟨(hx i).1,(hx i).2.1,(hx i).2.2.2⟩,?_⟩
  intro i k hik hr
  have he := winding_phase_eq_of_cylinder_reachable hN hM A c g hg (hx i).2.1 hr
  have hv := congrArg ZMod.val ((hx i).2.2.1.symm.trans (he.trans (hx k).2.2.1))
  simp [ZMod.val_natCast] at hv
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] at hv
  omega

/-! U at least r gives r distinct bottom-to-top clusters in the exact
seam-closed cylinder (`hUr_proved`). Positive loop phases retain every winding multiplicity. -/

/-- Every positive loop-phase slot supplies a distinct cylinder crossing
component. There are exactly U slots. -/
theorem exists_crossing_family_indexed_by_vertical_phases
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (A : RCConfig N M) :
    ∃ x : VerticalPhaseIndex hN hM ⟨0,hMp⟩ A → FaceVertex N M true,
      (∀ s, (x s).val.2.val=0 ∧ cylinderReachesTop hN hM A (x s)) ∧
      Function.Injective (fun s =>
        (diamondOpenGraph hN hM true (torusRCSeamClosed A)).connectedComponentMk (x s)) := by
  have hex (q :
    positiveVerticalLoops hN hM ⟨0,hMp⟩ A) := cylinder_crossings_of_positive_vertical_loop hN hM hMp ⟨0,hMp⟩ A q.val
    (Finset.mem_filter.1 q.property).2
  choose x hx using hex
  let X (s : VerticalPhaseIndex hN hM ⟨0,hMp⟩ A) := x s.1 s.2
  refine ⟨X,fun s => ⟨((hx s.1).1 s.2).1,((hx s.1).1 s.2).2.2⟩,?_⟩
  rintro ⟨q,i⟩ ⟨r,k⟩ he
  have hr := SimpleGraph.ConnectedComponent.eq.1 he
  have hro := SimpleGraph.ConnectedComponent.sound (hr.mono (seamClosed_graph_le hN hM A))
  have hqr := positive_vertical_loops_primalCluster_injective hN hM ⟨0,hMp⟩ A
    (((hx q).1 i).2.1.symm.trans (hro.trans ((hx r).1 k).2.1))
  subst r
  grind

/-- `U ≥ r` gives `r` distinct bottom-to-top clusters, on the exact cylinder event
`TorusRC.torusRCSeamClosedCylinderCrossings`. Only seam edges are closed; no additional
finite-energy modification or endpoint placement is assumed. -/
theorem seamClosedCylinderCrossings_of_le_U
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (r : ℕ) (A : RCConfig N M)
    (hr : r ≤ rcVerticalWinding hN hM ⟨0,hMp⟩ A) :
    torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A) := by
  obtain ⟨x,hx,hinj⟩ := exists_crossing_family_indexed_by_vertical_phases hN hM hMp A
  obtain ⟨e⟩ : Nonempty (Fin r ↪ VerticalPhaseIndex hN hM ⟨0,hMp⟩ A) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,card_verticalPhaseIndex]; exact hr)
  refine ⟨fun i => x (e i),fun i => (hx (e i)).1,?_,?_⟩
  · intro i
    exact (hx (e i)).2
  · intro i j hij hreach
    exact hij (e.injective (hinj (SimpleGraph.ConnectedComponent.sound hreach)))

/-- The exact quantitative topology contract `TorusRC.hUr` is discharged for every r. -/
theorem hUr_proved (hN : Even N) (hM : Even M) (hMp : 0 < M) (r : ℕ) :
    hUr hN hM hMp r :=
  seamClosedCylinderCrossings_of_le_U hN hM hMp r

/-! The weak form of the vertical loop structure for U = 1 (at most two loops with nonzero
vertical winding), required by the sector estimate, uses only the
absolute winding mass, not classification of essential torus curves. -/

/-- Loops with nonzero algebraic vertical winding at a reference row. -/
def verticalWindingLoops (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) : Finset (Loop hN hM (rcSmoothing A)) := univ.filter fun q =>
    loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0

/-- Each vertically winding loop contributes at least one to absolute mass. -/
theorem verticalWindingLoops_card_le_mass (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) :
    (verticalWindingLoops hN hM j A).card ≤
      verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j := by
  calc
    _ = ∑ _q ∈ verticalWindingLoops hN hM j A, 1 := by simp
    _ ≤ ∑ q ∈ verticalWindingLoops hN hM j A,
        (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).natAbs := by
      apply Finset.sum_le_sum
      intro q hq
      have hn := (Finset.mem_filter.1 hq).2
      omega
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The vertical loop structure for U = 1, in the weaker form required by the sector
estimate of Corollary 3.13(ii): U=1 allows at most
two loops with nonzero vertical winding. No claim of zero horizontal winding. -/
theorem verticalWindingLoops_card_le_two_of_U_eq_one
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M)
    (hU : rcVerticalWinding hN hM j A = 1) :
    (verticalWindingLoops hN hM j A).card ≤ 2 := by
  have he := two_mul_verticalWindingCount hN (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j
  change 2 * rcVerticalWinding hN hM j A = _ at he
  exact (verticalWindingLoops_card_le_mass hN hM j A).trans (by omega)

/-! The exact vertical support when U=1. Horizontal winding is unrestricted. -/

/-- The corrected vertical-loop structure used in Corollary 3.13(ii): precisely two loops,
with opposite unit vertical
windings. There is no horizontal-winding conclusion. -/
theorem U_one_vertical_loop_structure
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M)
    (hU : rcVerticalWinding hN hM j A = 1) :
    ∃ q₁ q₂ : Loop hN hM (rcSmoothing A), q₁ ≠ q₂ ∧
      (∀ q, (loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0 ↔
          q = q₁ ∨ q = q₂)) ∧
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) j q₁ = 1 ∧
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) j q₂ = -1 := by
  let f := loopVertical (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j
  let S := verticalWindingLoops hN hM j A
  have hmem (q) : q ∈ S ↔ f q ≠ 0 := by simp [S,verticalWindingLoops,f]
  have hcard : S.card ≤ 2 := verticalWindingLoops_card_le_two_of_U_eq_one hN hM j A hU
  have hmass : ∑ q ∈ S, (f q).natAbs = 2 := by
    have he := two_mul_verticalWindingCount hN (checkerArrows N M) (rcSmoothing A)
      (checkerArrows_compatible hN hM (rcSmoothing A)) j
    change 2 * rcVerticalWinding hN hM j A = _ at he
    have hf : ∑ q ∈ S, (f q).natAbs = verticalMass _ _
        (checkerArrows_compatible hN hM (rcSmoothing A)) j := by
      simp only [S,verticalWindingLoops,Finset.sum_filter,verticalMass]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : f q = 0 <;> simp_all [f]
    omega
  have hsum : ∑ q ∈ S, f q = 0 := by
    rw [show S = univ.filter (fun q => f q ≠ 0) from rfl,Finset.sum_filter_ne_zero]
    exact sum_vertical_winding_zero ..
  obtain ⟨q,hq⟩ : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    grind
  obtain ⟨r,hr,hqr⟩ : ∃ r ∈ S, q ≠ r := by
    by_contra h
    have he : S = {q} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · grind
      · rintro rfl
        exact hq
    grind
  have he : S = {q,r} := by
    have hsub : {q,r} ⊆ S := by simp [Finset.insert_subset_iff,hq,hr]
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa [hqr] using hcard)).symm
  grind

/-! The complete homological form of U=1: the two essential loops have opposite
classes (a,1) and (-a,-1), with no restriction on the integer a. -/

/-- The displacement vectors of any two smoothed torus loops are collinear. -/
theorem loop_displacement_determinant_zero (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M)
    (q r : Loop hN hM (rcSmoothing A)) :
    loopDisplacementX hN hM A q * loopDisplacementY hN hM A r -
      loopDisplacementX hN hM A r * loopDisplacementY hN hM A q = 0 := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp
    (finrank_loopIncidenceCycleSpace_le_one hN hM hNp hMp A)
  obtain ⟨a,ha⟩ := hv ⟨loopDisplacementX hN hM A,loopDisplacementX_mem_incidenceCycleSpace hN hM A⟩
  obtain ⟨b,hb⟩ := hv ⟨loopDisplacementY hN hM A,loopDisplacementY_mem_incidenceCycleSpace hN hM A⟩
  have hX (t) : loopDisplacementX hN hM A t = a * v.val t :=
    (congrFun (congrArg Subtype.val ha) t).symm
  have hY (t) : loopDisplacementY hN hM A t = b * v.val t :=
    (congrFun (congrArg Subtype.val hb) t).symm
  simp [hX, hY] <;> ring

/-- Exact integer parallelism, for both signed seam coordinates. -/
theorem loop_winding_determinant_zero (hN : Even N) (hM : Even M)
    (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (q r : Loop hN hM (rcSmoothing A)) :
    loopSum (checkerArrows N M) (rcSmoothing A)
      (checkerArrows_compatible hN hM _) (horizontalCross i) q *
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j r -
    loopSum (checkerArrows N M) (rcSmoothing A)
      (checkerArrows_compatible hN hM _) (horizontalCross i) r *
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j q = 0 := by
  have he := loop_displacement_determinant_zero hN hM (Fin.pos i) (Fin.pos j) A q r
  have hX (t) : loopDisplacementX hN hM A t = N *
      loopSum (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) (horizontalCross i) t := by
    unfold loopDisplacementX
    simp [loop_horizontal_displacement _ _ _ i]
  have hY (t) : loopDisplacementY hN hM A t = M *
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j t := by
    unfold loopDisplacementY
    simp [loop_vertical_displacement _ _ _ j]
  rw [hX,hX,hY,hY] at he
  have hc : ∀ a b c d : ℚ, (N*a)*(M*b)-(N*c)*(M*d) =
      N*M*(a*b-c*d) := by intros; ring
  rw [hc] at he
  exact_mod_cast
    (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by exact_mod_cast (Fin.pos i).ne') (by exact_mod_cast (Fin.pos j).ne'))

/-- U=1 permits an arbitrary common integer horizontal slope. This is the
strongest homological replacement for the erroneous horizontal-zero clause. -/
theorem U_one_horizontal_multiple_vertical
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (hU : rcVerticalWinding hN hM j A = 1) :
    ∃ a : ℤ, ∀ q : Loop hN hM (rcSmoothing A),
      loopSum (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) (horizontalCross i) q =
      a * loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j q := by
  obtain ⟨q,r,_,_,hq,_⟩ := U_one_vertical_loop_structure hN hM j A hU
  refine ⟨loopSum _ _ (checkerArrows_compatible hN hM _) (horizontalCross i) q,?_⟩
  intro t
  have he := loop_winding_determinant_zero hN hM i j A t q
  grind

/-! The corrected complete U=1 loop-homology structure for the torus correspondence
(Corollary 3.13). -/

/-- Exactly two homologically essential loops, of opposite classes (a,1) and
(-a,-1). The horizontal slope a need not be zero. -/
theorem U_one_loop_homology_structure
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (hU : rcVerticalWinding hN hM j A = 1) :
    ∃ (a : ℤ) (q₁ q₂ : Loop hN hM (rcSmoothing A)), q₁ ≠ q₂ ∧
      (∀ q, (loopVertical (checkerArrows N M) (rcSmoothing A)
          (checkerArrows_compatible hN hM _) j q ≠ 0 ∨
        loopSum (checkerArrows N M) (rcSmoothing A)
          (checkerArrows_compatible hN hM _) (horizontalCross i) q ≠ 0 ↔
          q = q₁ ∨ q = q₂)) ∧
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j q₁ = 1 ∧
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) j q₂ = -1 ∧
      loopSum (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) (horizontalCross i) q₁ = a ∧
      loopSum (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM _) (horizontalCross i) q₂ = -a := by
  obtain ⟨q₁,q₂,hne,hs,h₁,h₂⟩ := U_one_vertical_loop_structure hN hM j A hU
  obtain ⟨a,ha⟩ := U_one_horizontal_multiple_vertical hN hM i j A hU
  grind

/-- The source homological winding-loop count is exactly two in the U=1 sector. -/
theorem windingLoopCount_eq_two_of_U_eq_one
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (hU : rcVerticalWinding hN hM j A = 1) :
    windingLoopCount hN hM i j A = 2 := by
  obtain ⟨a,q₁,q₂,hne,hs,_⟩ := U_one_loop_homology_structure hN hM i j A hU
  have he : windingLoopSet hN hM i j A = {q₁,q₂} := by
    ext q
    simp [windingLoopSet,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    exact hs q
  simp [windingLoopCount,he,hne]

end

end PottsDiscontinuity.TorusTopology
