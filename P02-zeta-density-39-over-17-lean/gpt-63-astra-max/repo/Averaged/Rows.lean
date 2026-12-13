module
public import Averaged.Rescale
public import TaoTrudgianYang2025.AtkinsonPairCutoff
public import MathCollab.Density.Stronger.Atkinson.AtkinsonDyadicGramBudget

@[expose] public section
noncomputable section
open Filter Hyperreal Finset MathCollab.Density.Stronger.Atkinson TaoTrudgianYang2025
namespace Averaged
/-! Selecting both the height gaps and the large correlations gives
a power-scale row bound. A single large off-diagonal entry is harmless. -/
variable {X : Scale} {g r D m q a : ℝ} {W U : Fam ℝ} {M : ℕ → ℕ}
  {t s : ℕ → ℝ → ℝ} {z : ℕ → ℝ}

lemma total_split {α : Type} {s : Fam α} {f : ℕ → α → ℝ} (p : ℕ → α → Prop)
    (hyes : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ᶠ i in 𝓤, p i (x i)) → Up X (total f t) a)
    (hno : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ᶠ i in 𝓤, ¬p i (x i)) → Up X (total f t) a) :
    Up X (total f s) a := by
  classical
  refine ((hyes (fun i => (s i).filter (p i)) (.of_forall fun _ => filter_subset ..) fun _ h =>
    h.mono fun _ h => (mem_filter.mp h).2).add (hno (fun i => (s i).filter (fun x => ¬p i x))
      (.of_forall fun _ => filter_subset ..) fun _ h => h.mono fun _ h => (mem_filter.mp h).2)).trans ?_
  exact le_of_eq (congrArg abs (seq_eq.mpr (.of_forall fun _ => (sum_filter_add_sum_filter_not ..).symm)))

def peaks (M : ℕ → ℕ) (t s : ℕ → ℝ → ℝ) := fun i x => peak (M i) (t i x) (s i x)

lemma peak_triv {t s : ℕ → ℝ} (hm : Sz X (N M) m) :
    Up X ⟪i ↦ peak (M i) (t i) (s i)⟫ m := by
  refine hm.up.pos ((ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => atkinsonPrefixGramMax_nonneg ..)) ?_
  apply ofSeq_le_ofSeq.mpr
  filter_upwards with i
  unfold peak atkinsonPrefixGramMax
  refine sup'_le _ _ fun j hj => (norm_sum_le ..).trans ?_
  simp [RiemannZeta.GuthMaynard.norm_unitaryPhase]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

set_option maxHeartbeats 1000000 in
lemma high_entries (pr : Profile D g) (hm : Sz X (N M) m) (hm' : m ≤ 1-2*g)
    (ht : ∀ x, x ∈ᵤ W → Box X (seq t x)) (hs : ∀ x, x ∈ᵤ W → Box X (seq s x))
    (he : Fixed t ∧ Sep X W s g ∨ Fixed s ∧ Sep X W t g)
    (hq : ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq t x)-ofSeq (seq s x)) q) (hL : q ≤ 1-g+D)
    (hw : Up X (num W) (q-g))
    (hl : ∀ x, x ∈ᵤ W → Low X (ofSeq (seq (peaks M t s) x)) g) :
    Up X (total (peaks M t s) W) (1-2*g) := by
  refine total_cases fun x hx => ?_
  obtain ⟨r,_,hr,ho⟩ := Ord.exists_between (num_low hx) hw
  let n := q-(1+m)/2
  have hn : r-n ≤ 1-2*g := by unfold n;linarith
  have h1 : m < 1 := by linarith [pr.g0]
  have hu (x) (hx : x ∈ᵤ W) : Up X (ofSeq (seq (peaks M t s) x)) (max ((n+m)/2) (-n)) := by
    exact (peak_bound exponentPair_half_half hm h1 (hs x hx) (ht x hx) (hq x hx).toOrd (n := n) rfl).mono (max_le_max (by linarith) le_rfl)
  have h2 := peak_bound (s := seq t x) (t := seq s x) baa hm h1 (hs x hx) (ht x hx) (hq x hx).toOrd (n := n) rfl
  by_cases hb : r + max ((n+m)/2) (-n) ≤ 1-2*g
  · exact (sum_est _ ho.up hu).mono hb
  have h3 : 1-2*g ≤ r + (n+m)/2 := by
    rcases max_choice ((n+m)/2) (-n) with h|h <;> linarith
  have hh := (hl x hx).le (hu x hx)
  by_cases h4 : r + max (2/7*n+4/7*m) (-n) ≤ 1-2*g
  · exact (sum_est _ ho.up fun x hx => peak_bound (s := seq t x) (t := seq s x) baa hm h1 (hs x hx) (ht x hx) (hq x hx).toOrd
      (n := n) rfl).mono h4
  have h5 := (hl x hx).le h2
  rw [max_eq_left (by linarith : -n ≤ (n+m)/2)] at hh
  have h6 : -n ≤ 2/7*n+4/7*m := by
    by_contra! h;rw [max_eq_right h.le] at h4;linarith
  rw [max_eq_left h6] at h5
  exact (exclude_peak pr hm hm' ht hs he hq hL ho (n := n) rfl h3 hh (by linarith) hl).elim

lemma row_slice (pr : Profile D g) (hm : Sz X (N M) m) (hm' : m ≤ 1-2*g)
    (ht : ∀ x, x ∈ᵤ W → Box X (seq t x)) (hs : ∀ x, x ∈ᵤ W → Box X (seq s x))
    (he : Fixed t ∧ Sep X W s g ∨ Fixed s ∧ Sep X W t g)
    (hq : ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq t x)-ofSeq (seq s x)) q) (hL : q ≤ 1-g+D)
    (hw : Up X (num W) (q-g)) (hr : Up X (num W) r) :
    Up X (total (peaks M t s) W) (max (1-2*g) (r+g)) := by
  refine total_split (fun i x => X.t i ^ g ≤ peaks M t s i x) ?_ ?_
  · intro U hU hh
    refine (high_entries pr hm hm' (t := t) (s := s) (fun _ hx => ht _ (mem_of hx hU))
      (fun _ hx => hs _ (mem_of hx hU)) (he.imp (fun h => ⟨h.1,h.2.sub hU⟩) fun h => ⟨h.1,h.2.sub hU⟩)
      (fun _ hx => hq _ (mem_of hx hU)) hL (hw.pos (num_nn _) (num_le hU)) ?_).mono (le_max_left _ _)
    intro x hx
    exact (X.order g).lo.trans (by rw [abs_of_pos (X.pos _)]; exact (ofSeq_le_ofSeq.mpr (hh x hx)).trans (le_abs_self _))
  intro U hU hh
  refine (sum_est (peaks M t s) (hr.pos (num_nn U) (num_le hU)) (b := g) ?_).mono (le_max_right _ _)
  exact fun x hx => (X.order g).up.pos ((ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ =>
    atkinsonPrefixGramMax_nonneg ..)) (ofSeq_le_ofSeq.mpr ((hh x hx).mono fun _ h => le_of_not_ge h))

abbrev time := fun (_ : ℕ) (x : ℝ) => x
abbrev Spaced (X : Scale) (W : Fam ℝ) (g : ℝ) := Sep X W time g

lemma side (pr : Profile D g) (hm : Sz X (N M) m) (hm' : m ≤ 1-2*g)
    (ht : ∀ x, x ∈ᵤ U → Box X (seq t x)) (hs : ∀ x, x ∈ᵤ U → Box X (seq s x))
    (he : Fixed t ∧ s = time ∨ Fixed s ∧ t = time)
    (hsep : Spaced X W g) (hu : U ⊆ᵤ W) (hr : Up X (num W) r) (hz : z ∈ᵤ W)
    (hL : ∀ x, x ∈ᵤ W → Up X (ofSeq x-ofSeq z) (1-g+D))
    (hd : ∀ x, |ofSeq x-ofSeq z| = |ofSeq (seq t x)-ofSeq (seq s x)|)
    (hp : ∀ x, x ∈ᵤ U → ofSeq (seq s x) < ofSeq (seq t x)) :
    Up X (total (peaks M t s) U) (max (1-2*g) (r+g)) := by
  refine select_sum (a := g) (b := 1-g+D) (fun i x => t i x - s i x) ?_
    (fun x hx => (hL x (mem_of hx hu)).trans (hd x).ge) ?_
  · intro x hx
    have hn : ∀ᶠ i in 𝓤, x i ≠ z i := by
      apply Ultrafilter.eventually_not.mpr
      intro h
      have := hd x
      rw [seq_eq.mpr h,sub_self,abs_zero,eq_comm,abs_eq_zero,sub_eq_zero] at this
      exact (hp x hx).ne this.symm
    exact (hsep x (mem_of hx hu) z hz hn).trans (hd x).le
  · intro V hv q hq hq' hf
    have hw := sub_tr hv hu
    have hsep' := hsep.sub hw
    refine row_slice (t := t) (s := s) pr hm hm' (fun _ hx => ht _ (mem_of hx hv))
      (fun _ hx => hs _ (mem_of hx hv)) ?_ (fun x hx => ⟨hf x hx,sub_pos.mpr (hp x (mem_of hx hv))⟩)
      hq' (hsep'.around (w := ofSeq z) hq fun x hx => (hf x hx).up.trans (hd x).le)
        (hr.pos (num_nn _) (num_le hw))
    rcases he with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact .inl ⟨h,hsep'⟩
    exact .inr ⟨h,hsep'⟩

lemma row (pr : Profile D g) (hm : Sz X (N M) m) (hm' : m ≤ 1-2*g)
    (ht : ∀ x, x ∈ᵤ W → Box X x) (hsep : Spaced X W g) (hr : Up X (num W) r) (hz : z ∈ᵤ W)
    (hL : ∀ x, x ∈ᵤ W → Up X (ofSeq x-ofSeq z) (1-g+D)) :
    Up X ⟪i ↦ ∑ x ∈ W i, peak (M i) (z i) x⟫ (max (1-2*g) (r+g)) := by
  let k := fun i (_ : ℝ) => z i
  change Up X (total (peaks M k time) W) _
  refine total_split (fun i x => x = z i) ?_ ?_
  · intro U _ he
    have hu := single (X := X) (s := U) fun x hx y hy => ((he x hx).and (he y hy)).mono fun _ h => h.1.trans h.2.symm
    exact (sum_est (peaks M k time) hu (fun x _ => peak_triv (t := z) (s := x) hm)).mono
      (by linarith [le_max_left (1-2*g) (r+g)])
  intro V hv hn
  refine total_split (fun i x => x < z i) ?_ ?_
  · intro U hu hl
    exact side (t := k) (s := time) pr hm hm' (fun _ _ => ht _ hz)
      (fun _ h => ht _ (mem_of h (sub_tr hu hv))) (.inl ⟨fun _ _ => rfl,rfl⟩) hsep (sub_tr hu hv) hr hz
      hL (fun _ => abs_sub_comm ..) (fun x h => ofSeq_lt_ofSeq.mpr (hl x h))
  intro U hu hl
  have he : peaks M k time = peaks M time k := funext fun i => funext fun x => atkinsonPrefixGramMax_swap ..
  rw [he]
  exact side (t := time) (s := k) pr hm hm' (fun _ h => ht _ (mem_of h (sub_tr hu hv)))
    (fun _ _ => ht _ hz) (.inr ⟨fun _ _ => rfl,rfl⟩) hsep (sub_tr hu hv) hr hz hL (fun _ => rfl)
    (fun x h => ofSeq_lt_ofSeq.mpr <| ((hn x (mem_of h hu)).and (hl x h)).mono fun _ h => lt_of_le_of_ne
      (le_of_not_gt h.2) (Ne.symm h.1))

end Averaged
