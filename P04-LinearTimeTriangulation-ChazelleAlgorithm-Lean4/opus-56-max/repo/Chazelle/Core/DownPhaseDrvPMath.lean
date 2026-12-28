module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvPDrop
public import Chazelle.Core.DownPhaseMathLevel
public import Chazelle.Core.GranArcs

/-!
# Down-phase pieces (D4), part 7: the mathematics of the normal form of a piece

* `twin_leaf`: a leaf of the host (its points are the vertices `v_a … v_{a+m}` of `Q`) is a box
  twin (`BoxT.Twin`) of the chain `⟨Q, a, m⟩`;
* `leaf_list`: the wall-filtered chord triples of a canonical normal form of `⟨Q, a, m⟩` are a
  valid chord list of the leaf, of degree `≤ 4` and `2γ'`-semigranular (`BoxT.boxTransport_nf`);
* `conn_list`: the empty list for a connector (`2m ≤ γ`: the weight of the only region);
* `canonical_cap`: a canonical normal form of cap `4` is canonical of any cap `D ≥ 4`;
* `chain_eq`: a chain is determined by its polygon, start and length.
-/

namespace Chazelle.Core.DrvP

@[expose] public section

open Set

variable {C C' CQ CH : Chain} {P Q : Polygon} {a γ' γ d d' D : ℕ} {N₀ N : NF} {M : Model}

theorem chain_eq (hP : C.P = C'.P) (hs : C.s = C'.s) (hm : C.m = C'.m) :
    C = C' := by
  cases C; cases C'; grind

/-- **A leaf is a box twin** of the chain of `Q` over the same vertices. -/
theorem twin_leaf {H : Host} (hQ : CQ.P = P.sheared)
    (hsQ : CQ.s = a) (hm : CQ.m = CH.m) (hCH : CH.P = H.poly P.sheared)
    (hsm : CH.s + CH.m < (H.pts P.n).length) (han : a + CH.m < P.n)
    (hpt : ∀ k, k ≤ CH.m → pt H P.n (CH.s + k) = .vtx (a + k)) : BoxT.Twin CQ CH := by
  refine ⟨hm, fun k hk => ?_⟩
  rw [hchain_vertex_lt hCH (by omega), auto hpt k]
  show CQ.P.vtx ((CQ.s + k) % CQ.P.n) = _
  rwd [hQ, hsQ, qof_n, Nat.mod_eq_of_lt]
  rfl

/-- **The transported list of a leaf.** -/
theorem leaf_list (hG : P.GoodEnv)
    (hQ : CQ.P = P.sheared) (hT : BoxT.Twin CQ CH) (hP' : CH.P.Simple)
    (hN₀ : IsCanonicalNF CQ.model P.sheared N₀ γ' 4) :
    CH.model.ChordTriplesOK P.sheared (BoxT.dropWalls N₀.triplesOf) ∧
      CH.model.DegLe
        (CH.model.famOf P.sheared (BoxT.dropWalls N₀.triplesOf)) 4 ∧
      CH.model.Semigranular
        (CH.model.famOf P.sheared (BoxT.dropWalls N₀.triplesOf)) (2 * γ') := by
  obtain ⟨hNF, hdeg, hgran, -⟩ := hN₀
  exact BoxT.boxTransport_nf hT (by rw [hQ]; exact (shearInvariance P.epsOf P).1 hG.1) hP' hNF hdeg hgran.semigranular

/-- **The empty list of a connector.** -/
theorem conn_list (hP' : CH.P.Simple) (h2m : 2 * CH.m ≤ γ) :
    CH.model.ChordTriplesOK P.sheared [] ∧
      CH.model.DegLe (CH.model.famOf P.sheared []) 4 ∧
      CH.model.Semigranular (CH.model.famOf P.sheared []) γ := by
  have he : CH.model.famOf P.sheared [] = ∅ := by
    grind [Core.Model.famOf]
  refine ⟨⟨⟨?_, ?_, ?_⟩, by simp, by simp, by simp⟩, ?_, ?_⟩
  · grind
  · grind
  · grind
  · rw [he]; intro U _
    unfold Model.deg
    simp
  · rw [he]; intro U hU
    rw [Gran.weight_empty (walkAx_chainModel hP') hU, DownMath.chainModel_size]
    omega

theorem isDecomp_mono (h : IsDecomp N d) (hd : d ≤ d') : IsDecomp N d' := by
  grind [IsDecomp]

/-- **A canonical normal form of cap `4` has every cap `D ≥ 4`.** -/
theorem canonical_cap
    (h : IsCanonicalNF M Q N γ 4) (hD : 4 ≤ D) : IsCanonicalNF M Q N γ D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, Model.DegLe.mono M h2 hD, h3, isDecomp_mono h4 ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hD) 1

theorem semigranular_mono {F : Set (Set Point)} (h : M.Semigranular F γ)
    (hγ : γ ≤ γ') : M.Semigranular F γ' := fun U hU => (h U hU).trans hγ
