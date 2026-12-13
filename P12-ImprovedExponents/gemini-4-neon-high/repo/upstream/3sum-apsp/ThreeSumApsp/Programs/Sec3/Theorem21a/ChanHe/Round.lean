module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.FrontFacts
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.GridContracts
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Nodes

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

def roundBody (pPick pNodes : ℕ) : Stmt :=
  .set 12 (k 1 -' v 2) ;; .set 13 (v 7 +' v 8) ;; .set 14 (v 13 +' v 8) ;;
  .call pPick [v 3, v 4, v 5, v 6, v 0, v 2, v 1, k 0, k 0, v 7] 15 ;;
  .call pPick [v 3, v 4, v 5, v 6, v 0, v 12, v 1, k 0, k 1, v 13] 16 ;;
  .call pPick [v 3, v 4, v 5, v 6, v 0, v 12, v 1, k 1, k 1, v 14] 17 ;;
  .call pNodes [v 9, v 7, v 15, v 13, v 16, v 14, v 17, v 10, v 11] 0

theorem ChRound.treeCalls_le_pow (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 2 * 3 ^ f := by
  have := treeCalls_le Q Λ f S₁ S₂ S₃; have := length_nodes_le Q Λ f S₁ S₂ S₃; omega

theorem FrontMem.keptBut {μ μ' : ℕ → ℤ} {a : FrontArgs} (h : FrontMem μ a)
    (hk : KeptBut μ μ' a.fr a.A (3 * a.n)) : FrontMem μ' a := by
  have keep : ∀ s len : ℕ, s + len ≤ a.fr → Apart a.A (3 * a.n) s len →
      ∀ i < len, μ' (s + i) = μ (s + i) := fun _ _ _ _ _ _ => hk _ ⟨by omega, by omega⟩
  exact { h with
    segVal := h.segVal.congr fun i hi => keep a.val a.nd h.belowVal h.apartVal i (h.lenD ▸ hi)
    segBt := h.segBt.congr fun i hi => keep a.bt (a.nd * a.Λ) h.belowBt h.apartBt i
      (by rw [← h.lenD, ← length_bitTable a.V]; exact hi)
    ctx := Seg.congr h.ctx fun i hi => keep a.cx 6 h.belowCx h.apartCx i (by simpa using hi)
    primes := ⟨h.primes.1, h.primes.2.congr fun i hi =>
      keep a.pr a.np h.belowPr h.apartPr i (by rw [h.primes.1]; simpa using hi)⟩
    zero := fun i hi => (keep a.cnt (a.m * a.m) h.belowCnt h.apartCnt i hi).trans (h.zero i hi) }

theorem round_spec {lim : Limits} {P : Program} {p pPick pNodes : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (hP : P[p]? = some (roundBody pPick pNodes))
    (hPick : PickSpec lim P pPick) (hN : NodesSpec lim P pNodes T r) : RoundSpec lim P p T r := by
  intro a f β β' v μ hF hβ hβ' d H
  refine .of_body hP ?_
  have hw := H.ok.space; have hcells := H.ok.cells; have hword := H.ok.word; have hdepth := H.ok.depth
  simp only [gridNeed] at hcells hword hdepth; push_cast at hword
  light_facts hF
  have hpickM : ∀ {μ'} (h : FrontMem μ' a) {o} (x x' two : ℤ), o + a.n ≤ 3 * a.n →
      Meets lim P pPick (d + 1) [a.nd, a.val, a.bt, a.Λ, β, x, β', x', two, (a.A + o : ℕ)] μ' (tPick a.nd)
        fun r μ'' => r = ((pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length : ℤ) ∧
          Seg μ'' (a.A + o) (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)) ∧
          SameOutside μ' μ'' (a.A + o) a.nd := fun {μ'} h {o} x x' two ho => by
    have hrows : a.D.length * a.Λ = a.nd * a.Λ := by rw [h.lenD]
    rw [← h.lenD]
    exact hPick (d + 1) a.val a.bt (a.A + o) a.Λ β β' x x' two a.D _ _
      ⟨length_bitTable a.V a.Λ a.D, hβ, hβ', h.segVal, h.segBt, by omega, by omega,
        by omega, by omega, by omega, hw, by omega⟩
  have hlen : ∀ x x' two, (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length ≤ a.n :=
    fun x x' two => (length_pickList_le a.Λ β β' x x' two a.D _).trans (hF.lenD ▸ hF.nd_le)
  have hpickT : tPick a.nd ≤ tPick a.n := by simp only [tPick]; omega
  have htreeT := Nat.mul_le_mul_right (tNode T a.n a.V a.m a.np + 60)
    (ChRound.treeCalls_le_pow (Nat.primesLE a.m) a.Λ f (splitA a.V β v a.D.toFinset)
      (splitB a.V β β' v false a.D.toFinset) (splitB a.V β β' v true a.D.toFinset))
  have htime : 59 + 3 * tPick a.nd + tNodes T a.n a.V a.m a.np
      (treeCalls (Nat.primesLE a.m) a.Λ f (splitA a.V β v a.D.toFinset)
        (splitB a.V β β' v false a.D.toFinset) (splitB a.V β β' v true a.D.toFinset)) ≤
      tRound T a.n a.V a.m a.np f := by simp only [tRound, tTree, tNodes] at htreeT ⊢; omega
  refine Ends.mono ?_ htime fun _ h => h
  unfold roundBody
  refine Ends.setToThen (if !v then 1 else 0) ?_ (by cases v <;> simp <;> omega)
  light_set (a.A + a.n : ℕ); light_set (a.A + a.n + a.n : ℕ)
  light_call (hpickM hF (o := 0) (if v then 1 else 0) 0 0 (by omega)) with _ μ₁ ⟨rfl, seg₁, same₁⟩
  have out₁ : SameOutside μ μ₁ a.A (3 * a.n) := same₁.mono (by omega) (by omega)
  have hF₁ := hF.keptBut (SameOn.mono out₁ fun _ hb => hb.2)
  light_call (hpickM hF₁ (o := a.n) (if !v then 1 else 0) 0 1 (by omega)) with _ μ₂ ⟨rfl, seg₂, same₂⟩
  have out₂ : SameOutside μ₁ μ₂ a.A (3 * a.n) := same₂.mono (by omega) (by omega)
  have hF₂ := hF₁.keptBut (SameOn.mono out₂ fun _ hb => hb.2)
  light_call (hpickM hF₂ (o := a.n + a.n) (if !v then 1 else 0) 1 1 (by omega)) with _ μ₃ ⟨rfl, seg₃, same₃⟩
  have out₃ : SameOutside μ₂ μ₃ a.A (3 * a.n) := same₃.mono (by omega) (by omega)
  have out : SameOutside μ μ₃ a.A (3 * a.n) := out₁.trans (out₂.trans out₃)
  have hF₃ := hF₂.keptBut (SameOn.mono out₃ fun _ hb => hb.2)
  obtain ⟨nodup₁, set₁⟩ := pick_splitA a.V a.Λ hβ hβ' v 0 hF.nodup
  obtain ⟨nodup₂, set₂⟩ := pick_splitB a.V a.Λ hβ hβ' v false hF.nodup
  obtain ⟨nodup₃, set₃⟩ := pick_splitB a.V a.Λ hβ hβ' v true hF.nodup
  have hlen₁ := hlen (if v then 1 else 0) 0 0; have hlen₂ := hlen (if !v then 1 else 0) 0 1
  have hlen₃ := hlen (if !v then 1 else 0) (if true then 1 else 0) 1
  light_call (hN f ⟨a.toEnv, ⟨a.A, _, splitA a.V β v a.D.toFinset⟩,
      ⟨a.A + a.n, _, splitB a.V β β' v false a.D.toFinset⟩,
      ⟨a.A + a.n + a.n, _, splitB a.V β β' v true a.D.toFinset⟩⟩ a.Λ a.cx μ₃ (d + 1)
    ⟨⟨⟨hF₃.primes, hF₃.zero, hF₃.belowPr, hF₃.belowCnt, hF₃.cntPr⟩,
      ⟨⟨_, rfl, (seg₁.of_sameOutside same₂ (by omega)).of_sameOutside same₃ (by omega), nodup₁, set₁⟩,
        hlen₁, hF₃.bdd.mono (Finset.filter_subset _ _), by dsimp only; omega, by dsimp only; omega⟩,
      ⟨⟨_, rfl, seg₂.of_sameOutside same₃ (by omega), nodup₂, set₂⟩,
        hlen₂, hF₃.bdd.mono (Finset.filter_subset _ _), by dsimp only; omega, by dsimp only; omega⟩,
      ⟨⟨_, rfl, Nat.add_assoc a.A a.n a.n ▸ seg₃, nodup₃, set₃⟩,
        hlen₃, hF₃.bdd.mono (Finset.filter_subset _ _), by dsimp only at *; omega, by dsimp only at *; omega⟩⟩,
      hF₃.ctx, hF.belowCx, hF.cntCx, H.V_pos, H.m_pos, H.lam, H.primes,
      ⟨by dsimp only; omega, hcells, hw, by dsimp only; omega⟩⟩)
    using NodeArgs.calls with _ μ₄ ⟨rfl, kept⟩
  exact ⟨by simp [SplitYes, TreeYes], out.then kept fun _ hb => ⟨hb.2, hb.1⟩⟩

end Light.Sec3.ChanHe
