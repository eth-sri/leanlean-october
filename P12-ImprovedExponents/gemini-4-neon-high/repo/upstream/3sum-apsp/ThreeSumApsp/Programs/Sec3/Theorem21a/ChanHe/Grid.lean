module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Round

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program}

def rowBody (pRound : ℕ) : Stmt :=
  .set 10 (k 0) ;;
  .for 11 (v 4) (
    .call pRound [v 0, v 11, k 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 12 ;;
    .set 10 (v 10 +' v 12) ;;
    .call pRound [v 0, v 11, k 1, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 12 ;;
    .set 10 (v 10 +' v 12)) ;;
  .set 0 (v 10)

def gridBody (pRow : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  .for 10 (v 3) (
    .call pRow [v 10, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 11 ;;
    .ite (k 0 <' v 11) (.set 9 (k 1)) .skip) ;;
  .set 0 (v 9)

private theorem gridPre_down {r : ℕ → ℕ → Need} {a : FrontArgs} {d f e : ℕ}
    (H : GridPre lim r a f (e + 1) d) :
    2 * (a.Λ : ℤ) + 16 ≤ lim.word ∧ d < lim.depth ∧ GridPre lim r a f e (d + 1) := by
  have hV := H.V_pos; have hword := H.ok.word; have hdepth := H.ok.depth
  have hlog := Nat.log_lt_self 2 (x := 2 * a.V) (by omega)
  simp only [gridNeed] at hword hdepth; push_cast at hword
  have hlam : a.Λ ≤ 2 * a.V := by rw [H.lam, Lam]; omega
  exact ⟨by omega, by omega, H.V_pos, H.m_pos, H.lam, H.primes,
    H.ok.mono (by simp [gridNeed]) (by simp [gridNeed]) (by simp only [gridNeed]; omega)⟩

theorem row_spec {p pRound : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hP : P[p]? = some (rowBody pRound)) (hRound : RoundSpec lim P pRound T r) :
    RowSpec lim P p T r := by
  intro a f β μ hmem hβ d H
  refine .of_body hP ?_
  obtain ⟨hword, hd, H'⟩ := gridPre_down H
  refine Ends.setToThen 0 ?_ (hT := by simp [tRow])
  refine Ends.next _ (Ends.for (fun i σ => ∃ (acc x : ℤ) (μ' : ℕ → ℤ),
      0 ≤ acc ∧ acc ≤ 2 * (i : ℤ) ∧ (0 < acc ↔ ∃ β' < i, ∃ v, a.Yes f β β' v) ∧
      KeptBut μ μ' a.fr a.A (3 * a.n) ∧ σ = ⟨frame ((β : ℤ) :: a.vals f ++ [acc, (i : ℤ), x]), μ'⟩)
    a.Λ (2 * tRound T a.n a.V a.m a.np f + 36)
    ⟨0, 0, μ, le_rfl, by simp, by simp, .refl, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl⟩
    ?_ (by rintro _ - ⟨acc, _, _, h1, h2, h3, kept, rfl⟩; exact Ends.setTo acc ⟨by simpa using h1, by simpa using h2, by simpa using h3, kept⟩ (hT := by simp [tRow]; ring_nf; omega))
    (by rintro _ _ - - ⟨_, _, _, _, _, _, _, rfl⟩; simp) (hT := le_rfl)) (by simp [tRow]; ring_nf; omega)
  rintro i _ hi - ⟨acc, _, μ', hlow, hhigh, hpos, kept, rfl⟩
  have hfalse := flag_mem (a.Yes f β i false); have htrue := flag_mem (a.Yes f β i true)
  light_call (hRound a f β i false μ' (hmem.keptBut kept) hβ hi (d + 1) H') with _ μ₁ ⟨rfl, kept₁⟩
  light_set (acc + flag (a.Yes f β i false))
  light_call (hRound a f β i true μ₁ (hmem.keptBut (kept.trans kept₁)) hβ hi (d + 1) H') with _ μ₂ ⟨rfl, kept₂⟩
  light_set (acc + flag (a.Yes f β i false) + flag (a.Yes f β i true))
  refine ⟨by simp, acc + flag (a.Yes f β i false) + flag (a.Yes f β i true), flag (a.Yes f β i true), μ₂,
    by omega, by push_cast; omega, ?_, kept.trans (kept₁.trans kept₂),
    by rw [update_frame_setLocal]; rfl⟩
  rw [Nat.exists_lt_succ_right, Bool.exists_bool, ← hpos]
  by_cases hf : a.Yes f β i false <;> by_cases ht : a.Yes f β i true <;>
    simp [flag_of, flag_of_not, hf, ht] <;> omega

theorem grid_spec {p pRow : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hP : P[p]? = some (gridBody pRow)) (hRow : RowSpec lim P pRow T r) :
    GridSpec lim P p T r := by
  intro a f μ hmem d H
  refine .of_body hP ?_
  obtain ⟨hword, hd, H'⟩ := gridPre_down H
  refine Ends.setToThen 0 ?_ (hT := by simp [tGrid])
  refine Ends.next _ (Ends.for (fun i σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), KeptBut μ μ' a.fr a.A (3 * a.n) ∧
      σ = ⟨frame (a.vals f ++ [flag (∃ β < i, ∃ β' < a.Λ, ∃ v, a.Yes f β β' v), (i : ℤ), x]), μ'⟩)
    a.Λ (tRow T a.n a.V a.m a.np f a.Λ + 18)
    ⟨0, μ, .refl, by rw [update_frame_setLocal, ← frame_append_zeros _ 1, flag_of_not (by simp)]; rfl⟩
    ?_ (by rintro _ - ⟨_, _, kept, rfl⟩; exact Ends.setTo (flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, a.Yes f β β' v)) ⟨rfl, kept⟩ (hT := by simp [tGrid]; ring_nf; omega))
    (by rintro _ _ - - ⟨_, _, _, rfl⟩; simp) (hT := le_rfl)) (by simp [tGrid]; ring_nf; omega)
  rintro i _ hi - ⟨_, μ', kept, rfl⟩
  light_call (hRow a f i μ' (hmem.keptBut kept) hi (d + 1) H') with sum μ₁ ⟨-, -, hpos, kept₁⟩
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · exact Ends.setTo 1 ⟨by simp, sum, μ₁, kept.trans kept₁, by
      rw [update_frame_setLocal, flag_of (Nat.exists_lt_succ_right.2 (Or.inr (hpos.1 (by simpa using hyes))))]; rfl⟩
  · exact Ends.skip ⟨by simp, sum, μ₁, kept.trans kept₁, by
      rw [update_frame_setLocal, flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left fun h => hno (by simpa using hpos.2 h)))]; rfl⟩

end Light.Sec3.ChanHe
