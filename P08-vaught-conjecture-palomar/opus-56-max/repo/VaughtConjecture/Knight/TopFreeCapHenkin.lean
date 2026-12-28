/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.TopFreePinnedExtension
public import VaughtConjecture.Knight.FiniteMasterState
public import VaughtConjecture.Knight.FiniteRequestData
public import VaughtConjecture.Knight.FinitePartialState
public import VaughtConjecture.TypeTower.ChainUnion
public import VaughtConjecture.Knight.CapReceivingModel
public import VaughtConjecture.Knight.TopFreeTerminal
public import VaughtConjecture.TypeTower.FiniteMasterScheduler

/-! # Capped scheduling with top-free masters

Requests specify a whole coface and an observation cutoff. The existence endpoint
uses the shared finite-master dense-set scheduler: absorb the root, then resolve
the request permanently. Each finite step uses the constructed top-free pinned
extension, and every union label comes from a top-free finite master.

The historical repeated-run statements remain for compatibility, but neither
existence endpoint uses them. Only the donor is approximated at a cutoff; the old
master is always retained literally. No exact realization of a top donor is claimed.
-/

@[expose] public section

namespace VaughtConjecture.Knight.TopFreeCapHenkin
open TypeTower StageType Value ExtOrd KnightRealization FixedHeight AmalgamationPlan
universe w
variable {β : LimitStage} {M : Type w}

structure State (β) (M : Type w) extends RunState β M where
  proper : ∀ d, P.label d ≠ ⊤

theorem State.topFree (st : State β M) {n} (t)
    (p : S β.1 n) (hp : st.A.eval t = some p) : ∀ d, p.label d ≠ ⊤ := by
  obtain ⟨f, rfl⟩ := st.hM t (by aesop)
  have hf : typeMap f st.P = some p := (st.hA.consistent _ _ f st.htup).symm.trans hp
  have hv := (typeMap_isSome_iff f st.P).mp (by grind)
  have he := Option.some.inj ((typeMap_eq_some f st.P hv).symm.trans hf)
  subst p
  exact fun d => st.proper _

noncomputable def initial (β) (M : Type w) : State β M :=
  { initState β M with
    proper := by
      intro d
      have hp := (initState β M).P.scheme.scheme.grade_pos d
      have h := FiniteCoverReceiving.grade_le_points _ d
      change (initState β M).P.scheme.scheme.grade d ≤ 0 at h
      omega }

theorem install (st : State β M) {y} (hy Q) (hQ : IsCoface st.P Q) (hproper : ∀ d, Q.label d ≠ ⊤) :
    ∃ st' : State β M, Extends st.A st'.A ∧ Set.range st.tup ⊆ Set.range st'.tup ∧
      st'.A.eval (snoc st.tup y hy) = some Q ∧ y ∈ Set.range st'.tup := by
  let st' : State β M := ⟨RunState.ofMaster ⟨_, snoc st.tup y hy, Q⟩, hproper⟩
  have hm : st.toRunState.master ≤ st'.toRunState.master :=
    ⟨Fin.castSuccEmb, castSuccEmb_trans_snoc st.tup y hy, hQ⟩
  exact ⟨st', RunState.extends_of_master hm, hm.range_mono, st'.htup,
    ⟨Fin.last _, snoc_apply_last st.tup y hy⟩⟩

abbrev Request (β : LimitStage) (M : Type w) :=
  Σ n, (Fin n ↪ M) × Σ p : S β.1 n,
    {q // IsCoface p q} × {ν // ν < β.1}

def Applicable (A : KnightRealization β M) : Request β M → Prop
  | ⟨_, t, p, _, _⟩ => A.eval t = some p

def Serves (A : KnightRealization β M) : Request β M → Prop
  | ⟨n, t, _, q, ν⟩ =>
    ∃ (y : M) (hy : y ∉ Set.range t) (r : S β.1 _),
      A.eval (snoc t y hy) = some r ∧ ∃ he ,
        ∀ d, min (r.label d) (ofOrd ν.1) =
          min (q.1.label (SemScheme.castCell he d)) (ofOrd ν.1)

theorem service [Infinite M] (st : State β M) (r)
    (hr : Applicable st.A r) :
    ∃ st' : State β M, Extends st.A st'.A ∧ Set.range st.tup ⊆ Set.range st'.tup ∧
      Serves st'.A r := by
  obtain ⟨n, t, p, q, ν⟩ := r
  obtain ⟨f, hf⟩ := st.hM t (by rw [hr]; rfl)
  obtain ⟨Q, hQP, hQtop, q', hQq, he, hcap⟩ := TopFreePinnedExtension.exists_pinned
    st.P st.proper f p (by
    have hh := st.hA.consistent _ _ f st.htup
    rw [hf] at hh
    exact hh.symm.trans hr) q.1 q.2 _ (ofOrd_lt_ofOrd.mpr ν.2)
  obtain ⟨y, hy, _⟩ := exists_fresh st.hA.finite st.tup
  obtain ⟨st', hext, hrange, hQ, _⟩ := install st hy Q hQP hQtop
  have hyt : y ∉ Set.range t := by
    rintro ⟨i, rfl⟩
    exact hy ⟨f i, congrArg (fun e : Fin n ↪ M => e i) hf⟩
  refine ⟨st', hext, hrange, y, hyt, q', ?_, he, hcap⟩
  rwa [← show (onePointProj f).trans (snoc st.tup y hy) = snoc t y hyt by
    grind [onePointProj_trans_snoc], st'.hA.consistent]

theorem absorb (st : State β M) {x} (hx : x ∉ Set.range st.tup) :
    ∃ st' : State β M, Extends st.A st'.A ∧ Set.range st.tup ⊆ Set.range st'.tup ∧
      x ∈ Set.range st'.tup := by
  obtain ⟨q, _, hq⟩ := exists_highGrade_coface st.P β.2.pos
  obtain ⟨Q, hQ, hproper, _⟩ := TopFreePinnedExtension.exists_pinned st.P st.proper
    _ st.P (typeMap_refl _) q hq ⊥ (bot_lt_ofOrd _)
  obtain := install st hx Q hQ hproper
  grind

/-- A serviced observation is a literal finite evaluation, so it persists. -/
theorem Serves.mono {A B} (h : Extends A B)
    {r : Request β M} (hr : Serves A r) : Serves B r := by
  obtain ⟨y, hy, s, hs, he, hcap⟩ := hr
  exact ⟨y, hy, s, h _ _ hs, he, hcap⟩

/-- The cutoff belongs to the task's answer predicate, not to master extension. -/
def task : Request β M → RootedTask knightTower β M
  | r@⟨n, t, p, _, _⟩ => ⟨n, t, p, fun A => Serves A r, fun h hs => hs.mono h⟩

/-- At every countable limit stage there is a top-free model on any countable
infinite carrier. The request alphabet is countable, not asserted computable. -/
theorem exists_topFree_model [Countable M] [Infinite M]
    (hβ : β.1.card ≤ Cardinal.aleph0) :
    ∃ R : KnightRealization β M, R.IsModel ∧
      ∀ {n} (t) (p : S β.1 n), R.eval t = some p → ∀ d, p.label d ≠ ⊤ := by
  have := StageType.countable_S hβ
  have := countable_lt hβ
  let master : State β M → FiniteMaster knightTower β M := fun s => s.toRunState.master
  have habs s x : ∃ t, master s ≤ master t ∧ x ∈ Set.range (master t).tuple := by
    by_cases hx : x ∈ Set.range s.tup
    · exact ⟨s, le_rfl, hx⟩
    obtain ⟨t, hext, _, ht⟩ := absorb s hx
    exact ⟨t, RunState.master_extends hext, ht⟩
  obtain ⟨R, hc, hcover, _, hs, hfinite⟩ :=
    FiniteMasterScheduler.exists_realization master habs task (by
    intro s r hr
    obtain ⟨n, t, p, q, ν⟩ := r
    rw [RunState.chart_eq] at hr
    obtain ⟨s', hext, _, hs'⟩ := service s ⟨n, t, p, q, ν⟩ hr
    exact ⟨s', RunState.master_extends hext, s'.toRunState.chart_eq.symm ▸ hs'⟩) (initial β M)
  have hreceiving : FiniteCutReceiving R := by
    intro n t p hp q hq δ hδ hδβ
    obtain ⟨ν, rfl, hν⟩ : ∃ ν , δ = ofOrd ν ∧ ν < β.1 := by
      rcases δ.cases with rfl | rfl | ⟨ν, rfl⟩
      · grind
      · grind [not_lt_of_ge, le_top]
      exact ⟨ν, rfl, ofOrd_lt_ofOrd.mp hδβ⟩
    exact hs ⟨n, t, p, ⟨q, hq⟩, ⟨ν, hν⟩⟩ hp
  refine ⟨R, hreceiving.isModel inferInstance hc
    (hcover.toInitialSegment knightTower_permTotal hc.isVisibleFaceConsistent), ?_⟩
  intro n t p hp
  obtain ⟨s, hs⟩ := hfinite t p hp
  exact s.topFree t p (s.toRunState.chart_eq ▸ hs)

theorem exists_terminal_model [Countable M] [Infinite M]
    (hβ : β.1.card ≤ Cardinal.aleph0) :
    ∃ R : KnightRealization β M, R.IsModel ∧
      ∀ (γ) (hβγ : β < γ), R.NoProlongationToIn IsModelClass hβγ.le := by
  obtain ⟨R, hR, htop⟩ := exists_topFree_model (M := M) hβ
  exact ⟨R, hR, fun _ hβγ => hR.noProlongation_of_topFree hβγ htop⟩

end VaughtConjecture.Knight.TopFreeCapHenkin
