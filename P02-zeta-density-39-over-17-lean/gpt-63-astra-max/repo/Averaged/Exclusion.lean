module
public import Averaged.Shifts
public import TaoTrudgianYang2025.AtkinsonPairPrefixGram

@[expose] public section
noncomputable section
open Filter Hyperreal Finset MathCollab.Density.Stronger.Atkinson
open TaoTrudgianYang2025 RiemannZeta.GuthMaynard
namespace Averaged

abbrev peak (M : ℕ) := atkinsonPrefixGramMax M M

lemma prefix_identity (M j : ℕ) (t s : ℝ) :
    ‖atkinsonPrefixGram M (j+1) s t‖ = ‖source t s M (M+j)‖ := by
  rw [atkinsonPrefixGram_succ_eq_sum,source]
  suffices he : (∑ n ∈ Icc M (M+j), atom t s M n) =
      (∑ n ∈ Icc M (M+j), unitaryPhase (atkinsonSourcePhase t n-atkinsonSourcePhase s n)) *
        wave (-remT t s M) by rw [he,norm_mul,norm_wave,mul_one]
  rw [sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [atom,phase,sub_eq_add_neg,wave_add,diff,wave_eq,mul_div_cancel₀ _ (by positivity)]
  rfl

lemma prefix_choice (M : ℕ) (t s : ℝ) :
    ∃ L : ℕ, M ≤ L ∧ L ≤ 2*M ∧ peak M t s ≤ ‖source t s M L‖ := by
  cases M with
  | zero => exact ⟨0,by simp,by simp,by simp [peak,atkinsonPrefixGramMax,atkinsonPrefixGram]⟩
  | succ M =>
    rw [peak,atkinsonPrefixGramMax_swap,atkinsonPrefixGramMax]
    obtain ⟨j,hj,he⟩ := exists_mem_eq_sup' (s := range (M+1+1)) (by simp) (fun j => ‖atkinsonPrefixGram (M+1) j s t‖)
    rw [he];rw [mem_range] at hj
    cases j with
    | zero => exact ⟨_,Nat.le_refl _,by omega,by simp [atkinsonPrefixGram]⟩
    | succ j => exact ⟨M+1+j,by omega,by omega,(prefix_identity ..).le⟩

noncomputable def last (M : ℕ) (t s : ℝ) := (prefix_choice M t s).choose

variable {X : Scale} {u y r c δ : ℝ} {W : Fam ℝ} {M L : ℕ → ℕ} {t s : ℕ → ℝ → ℝ}

lemma last_size {t s : ℕ → ℝ} (hm : Sz X (N M) u) :
    Sz X (N fun i => last (M i) (t i) (s i)) u := by
  refine hm.between (((Sz.std X (by norm_num : 0 < (2:ℝ))).mul hm).eq (zero_add _))
    (N_order.mpr (.of_forall fun i => (prefix_choice ..).choose_spec.1)) (ofSeq_le_ofSeq.mpr ?_)
  filter_upwards with i
  change (last (M i) (t i) (s i):ℝ) ≤ 2*(M i:ℝ)
  exact_mod_cast (prefix_choice ..).choose_spec.2.1

/-- Numerical conditions for the averaged estimate. `u` is the log of
the stationary width and `δ` the required saving over the second derivative
bound, in units of the log dual length. -/
def Admits (u δ c r : ℝ) := 0.4 < u ∧ δ < 0.1 ∧ c ≤ 1 ∧
  ∃ (d : ℕ) (K h a : ℝ), Scheme d K h a ∧ h ≤ 0.4 ∧ (d:ℝ)+2-3*K = 2*u+3 ∧
    max a (1+(2*δ+1-c)-r) < 2-((d:ℝ)+1)*d*δ

lemma exclude (had : Admits u δ c r) (hw : Ord X (num W) r)
    (hm : Sz X (N M) (2*u+1))
    (hs : ∀ x, x ∈ᵤ W → Scene X y u (seq t x) (seq s x))
    (he : ∀ x, x ∈ᵤ W → ∀ z, z ∈ᵤ W → seq t x = seq t z ∨ seq s x = seq s z)
    (hp : Sep X W (fun i x => freq (t i x) (s i x)) c)
    (hl : ∀ x, x ∈ᵤ W → Low X ⟪i ↦ peak (M i) (t i (x i)) (s i (x i))⟫ (1+u-δ)) : False := by
  obtain ⟨hu,hδ,hc,d,K,h,a,sc,h1,hv,hgap⟩ := had
  obtain ⟨B,hb⟩ := pick_N X (show 0 < u+0.11 by linarith)
  let L i x := last (M i) (t i x) (s i x)
  let J i x := arc (t i x) (s i x) (M i) (L i x)
  let P (i : ℕ) := (W i).biUnion (J i)
  let A := fun i x => amp (t i x) (s i x) (M i) (B i)
  have hL (x) : Sz X (N (seq L x)) (2*u+1) := last_size (t := seq t x) (s := seq s x) hm
  have hP : Range X P 1 := by
    intro p hp
    obtain ⟨x,hx⟩ := pick (hp.mono fun _ h => mem_biUnion.mp h)
    exact (hs x (hx.mono fun _ h => h.1)).arc_range hm (hL x) p (hx.mono fun _ h => h.2)
  refine dual_absurd (J := J) (A := A) (u := u) sc h1 hδ hc hgap hw hP hp ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [hv];exact (hs x hx).vscale
  · exact fun x hx => hx.mono fun i hi => ⟨seg_Icc ..,fun _ h => mem_biUnion.mpr ⟨_,hi,h⟩⟩
  · exact fun x hx n hn => (hs x hx).amp_up hn (fun i => M i) hb
  · exact fun x hx z hz hd n hn m hm' hnm =>
      (hs x hx).amp_slow (hs z hz) (he x hx z hz) hd hm hn hm' hnm hb
  intro x hx
  have hsrc : Low X (size fun i => source (t i (x i)) (s i (x i)) (M i) (L i (x i))) (1+u-δ) := by
    refine (hl x hx).trans ?_
    rw [seq_abs,abs_of_nonneg (size_nn _)]
    apply ofSeq_le_ofSeq.mpr; filter_upwards with i
    rw [abs_of_nonneg (atkinsonPrefixGramMax_nonneg ..)]
    exact (prefix_choice ..).choose_spec.2.2
  exact hsrc.cclose ((hs _ hx).transform hm (hL x) hb) (by linarith)

end Averaged
