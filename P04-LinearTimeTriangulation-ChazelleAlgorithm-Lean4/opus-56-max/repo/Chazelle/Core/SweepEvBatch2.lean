module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvBatch

/-!
# The sweep (WP-D), stage 3: one origin as a step of a batch (RAM)

`orgDo_batch`: `orgDo sh g` (`orgDo_irs`) keeps the invariant of the batch (`batch_step`) and the
registers and memory the origin enumeration reads — the hypothesis `od` of `OrgsTask`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {k r KG : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-- The regions of a chord record differ. -/
theorem up_ne_dn (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hk : k < N₂.nChords) :
    (N₂.chord k).up ≠ (N₂.chord k).dn := by
  obtain ⟨hRC, hCS, -⟩ := regOf_spec E.hNF₂
  exact (auto Gran.touch_iff_side E.hNF₂ (FactsChain.walkAx J.right E.ctx2.2.2.2.2.1)).1

theorem not_orgR (h : (LR r ∧ r ≠ oK ∧ r ≠ oS) ∨ ER r) : ¬ OrgR r := by
  unfold OrgR CandR BestR LblR bF bE bH bN bL
  rcases h with ⟨h, h1⟩ | h
  · grind
  · unfold ER kN kL gN gR sP sC aB sw at h; unfold sw; omega

set_option maxHeartbeats 4000000 in
/-- **One origin as a step of a batch.** -/
theorem orgDo_batch (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) {g : Stmt}
    (hgen : GenOK P W c₀ J g KG) {cs : Config} {L : List ℕ}
    (hL : ∀ a ∈ L, a < N₁.arcs.length) (hgK : cs.nreg wGK = L.length)
    (hAB : cs.nreg wGB + 4 * L.length ≤ cs.nreg ALLOC)
    (harcs : ∀ k, k < L.length → ShotList.arcAt cs.nmem (cs.nreg wGB) k =
      nArc J.left.model P.sheared N₁ (L.getD k 0))
    (hT : cs.nreg cTB + 6 * N₂.nChords ≤ cs.nreg ALLOC)
    (hWT : cs.nreg cTB + 6 * N₂.nChords ≤ cs.nreg wGB)
    (hauxT : cs.nreg cTB + 6 * N₂.nChords ≤ cs.nreg aB)
    (haux : cs.nreg aB + 5 * cs.nreg sC ≤ cs.nreg ALLOC)
    (hkey : P.PosW J (cs.nreg kE) (cs.nreg kH))
    (O : Set ℕ) (c : Config) (hI : IInv W c₀ c)
    (hInv : BatchInv P J N₂ cs
      (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) L.length []) O c)
    (hk : c.nreg oK < N₂.nChords) (hs : c.nreg oS ≤ 1)
    (hroom : c.nreg ALLOC + orgDoK (F (c₀.nreg (sw 5))) L.length KG ≤ W) :
    IRS P W c₀ (orgDo sh g) c (orgDoK (F (c₀.nreg (sw 5))) L.length KG) (fun c' =>
      BatchInv P J N₂ cs
        (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) L.length [])
        (insert (2 * c.nreg oK + c.nreg oS) O) c' ∧
      (agreesOn r c' c, (LR r ∧ r ≠ oK ∧ r ≠ oS) ∨ ER r) ∧
      (∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → c'.nmem x = c.nmem x)) := by
  have hInv' := hInv
  obtain ⟨hreg, hAc, A, hB⟩ := hInv
  have keepS : agreesOn r c cs, 240000 ≤ r → r < 250000 → ¬ OrgR r → ¬ LR r :=
    fun r h1 h2 h3 h4 => auto hreg r (band_sw_not (by omega))
  have eGK : c.nreg wGK = cs.nreg wGK := keepS _ (by grind)
    (by grind) (by unfold OrgR CandR BestR LblR wGK bF bE bH bN bL sw; omega)
    (by unfold LR wGK oK oS sw; omega)
  have eGB : c.nreg wGB = cs.nreg wGB := keepS _ (by grind)
    (by grind) (by unfold OrgR CandR BestR LblR wGB bF bE bH bN bL sw; omega)
    (by unfold LR wGB oK oS sw; omega)
  have eKE : c.nreg kE = cs.nreg kE := keepS _ (by grind)
    (by grind) (by unfold OrgR CandR BestR LblR kE bF bE bH bN bL sw; omega)
    (by unfold LR kE oK oS sw; omega)
  have eKH : c.nreg kH = cs.nreg kH := keepS _ (by grind)
    (by grind) (by unfold OrgR CandR BestR LblR kH bF bE bH bN bL sw; omega)
    (by unfold LR kH oK oS sw; omega)
  have eTB : c.nreg cTB = cs.nreg cTB := keepS _ (by grind)
    (by grind) (by unfold OrgR CandR BestR LblR cTB bF bE bH bN bL sw; omega)
    (by unfold LR cTB oK oS sw; omega)
  have hmc : ∀ x, cs.nreg cTB + 6 * N₂.nChords ≤ x → x < cs.nreg ALLOC → c.nmem x = cs.nmem x :=
    fun x h1 h2 => hB.memT x h2 (Or.inr h1)
  refine (auto orgDo_irs E hI hgen hL _ _ (fun k hk' => by
      rw [eGB, ← harcs k hk']
      unfold ShotList.arcAt
      rwd [hmc, hmc, hmc,
        hmc]) rfl rfl hk hs
    _ (fun h => by
      obtain ⟨⟨j, hj⟩, -⟩ := hB.bAcc h
      exact (hB.acc _ hj).2.2.2.2.2.2.2.1) hB.fF hB.fN).mono le_rfl ?_
  rintro c' ⟨hres, hcomp, hrej, hfr, hA'⟩
  refine ⟨auto batch_step hInv' _ hs (up_ne_dn E hk) hT hres
    fun hv => (show ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length [] =
      ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) L.length [] by
      rw [eGB]; exact auto loSet_congr) ▸ hcomp hv.1 hv.2.1 hv.2.2, fun r hr => ?_, fun x h1 h2 => ?_⟩
  · refine hfr r (band_sw_not ?_) (not_orgR hr) (by
      rcases hr with ⟨h, -⟩ | h
      · unfold LR oK oS sw at h; unfold ALLOC; omega
      · unfold ER kN kL gN gR sP sC aB sw at h; unfold ALLOC; omega)
    rcases hr with ⟨h, -, -⟩ | h
    · unfold LR oK oS sw at h; omega
    · unfold ER kN kL gN gR sP sC aB sw at h; omega
  · have eaB : c.nreg aB = cs.nreg aB := keepS _ (by grind)
      (by grind) (by unfold OrgR CandR BestR LblR aB bF bE bH bN bL sw; omega)
      (by unfold LR aB oK oS sw; omega)
    have eC : c.nreg sC = cs.nreg sC := keepS _ (by grind)
      (by grind) (by unfold OrgR CandR BestR LblR sC bF bE bH bN bL sw; omega)
      (by unfold LR sC oK oS sw; omega)
    rcases hres with ⟨hm, -⟩ | ⟨e, h, -, hm, -⟩
    · grind
    · rw [auto hm x, auto tabUpd_o]
