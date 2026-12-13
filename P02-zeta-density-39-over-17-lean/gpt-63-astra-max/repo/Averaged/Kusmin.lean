module
public import Averaged.Slope

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open RiemannZeta.GuthMaynard ComplexConjugate Real

/-- A (possibly empty) integer interval. -/
def Seg (s : Finset ℕ) := ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → Icc x y ⊆ s

lemma seg_Icc (x y : ℕ) : Seg (Icc x y) := fun _ hx _ hy =>
  Icc_subset_Icc (mem_Icc.mp hx).1 (mem_Icc.mp hy).2
lemma Seg.inter {s t : Finset ℕ} (hs : Seg s) (ht : Seg t) : Seg (s ∩ t) := by
  intro x hx y hy z hz
  simp only [mem_inter] at *
  exact ⟨hs hx.1 hy.1 hz,ht hx.2 hy.2 hz⟩
lemma Seg.filter {s : Finset ℕ} (hs : Seg s) {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ x y z : ℕ, x ∈ s → y ∈ s → x ≤ z → z ≤ y → p x → p y → p z) : Seg (s.filter p) := by
  intro x hx y hy z hz
  simp only [mem_filter] at *
  exact ⟨hs hx.1 hy.1 hz,h _ _ _ hx.1 hy.1 (mem_Icc.mp hz).1 (mem_Icc.mp hz).2 hx.2 hy.2⟩

lemma Seg.interval {s : Finset ℕ} (hs : Seg s) (hne : s.Nonempty) : ∃ x N, s = Icc x (x+N) := by
  have h : s = Icc (s.min' hne) (s.max' hne) :=
    Subset.antisymm (fun _ h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩)
      (hs (min'_mem ..) (max'_mem ..))
  exact ⟨s.min' hne,s.max' hne-s.min' hne,by rw [Nat.add_sub_of_le (min'_le _ _ (max'_mem _ hne))];exact h⟩

lemma sum_seg {A : Type} [AddCommMonoid A] (x N : ℕ) (f : ℕ → A) :
    ∑ n ∈ Icc x (x+N), f n = ∑ n ∈ range (N+1), f (x+n) := by
  symm
  refine sum_bij (fun n _ => x+n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn;rw [mem_range] at hn;rw [mem_Icc];omega
  · intro i _ j _ h;omega
  intro n hn;rw [mem_Icc] at hn; exact ⟨n-x,mem_range.mpr (by omega),by omega⟩

def delta (f : ℕ → ℝ) (n : ℕ) := f (n+1)-f n

lemma kusmin {s : Finset ℕ} {ρ : ℝ} (hs : Seg s) (f : ℕ → ℝ) (p : ℤ) (hρ : 0 < ρ)
    (hb : ∀ n ∈ s, ρ ≤ delta f n - p ∧ delta f n - p ≤ 1-ρ)
    (hm : ∀ n ∈ s, n+1 ∈ s → delta f (n+1) ≤ delta f n) :
    ‖∑ n ∈ s, wave (f n)‖ ≤ 1/ρ := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,hρ.le]
  obtain ⟨x,N,rfl⟩ := hs.interval h
  let g := fun n => -(2*π*f n)
  have hπ : 0 < 2*π := by positivity
  have h (i) (hi : i ≤ N) : x+i ∈ Icc x (x+N) := mem_Icc.mpr (by omega)
  have e : (↑(-p-1:ℤ):ℝ) = -p-1 := by push_cast;rfl
  have hg := kusminLandau_interval g x N (-p-1) (2*π*ρ) (by positivity)
    (fun i hi => by
      rw [e]; have := mul_le_mul_of_nonneg_left (hb _ (h i hi)).2 hπ.le
      unfold delta at this; unfold g; linarith)
    (fun i hi => by
      rw [e]; have := mul_le_mul_of_nonneg_left (hb _ (h i hi)).1 hπ.le
      unfold delta at this; unfold g; linarith)
    (fun i hi => by
      have h' : x+i+1 ∈ Icc x (x+N) := mem_Icc.mpr (by omega)
      have := mul_le_mul_of_nonneg_left (hm _ (h i hi.le) h') hπ.le
      unfold delta at this; unfold g; linarith)
  have he (n) : unitaryPhase (g (x+n)) = conj (wave (f (x+n))) := by rw [←wave_neg,wave_eq,mul_neg]
  simp_rw [he] at hg
  rw [←map_sum, RCLike.norm_conj, show 2*π/(2*π*ρ) = 1/ρ by field_simp] at hg
  rwa [sum_seg]

variable {X : Scale} {s : Fam ℕ} {a b : ℝ}

lemma kusmin_up (f : ℕ → ℕ → ℝ) (p : ℕ → ℤ) (ha : 0 ≤ a)
    (hs : ∀ᶠ i in 𝓤, Seg (s i))
    (hm : ∀ᶠ i in 𝓤, ∀ n ∈ s i, n+1 ∈ s i → delta (f i) (n+1) ≤ delta (f i) n)
    (hd : ∀ n, n ∈ᵤ s → Low X (⟪i ↦ delta (f i) (n i)⟫ - Z p) (-a) ∧
      ∀ᶠ i in 𝓤, |delta (f i) (n i)-p i| ≤ 3/4)
    (hsgn : (∀ n, n ∈ᵤ s → Z p ≤ ⟪i ↦ delta (f i) (n i)⟫) ∨
      ∀ n, n ∈ᵤ s → ⟪i ↦ delta (f i) (n i)⟫ ≤ Z p) :
    Up X (size fun i => ∑ n ∈ s i, wave (f i n)) a := by
  intro r hr
  have hq := X.big (ha.trans_lt hr) 4
  have hq' := ofSeq_lt_ofSeq.mp hq
  have hu : ∀ᶠ i in 𝓤, ∀ n ∈ s i, 1/(X.t i^r) ≤ |delta (f i) n-p i| ∧ |delta (f i) n-p i| ≤ 3/4 := by
    refine forall_mem fun n hn => ?_
    obtain ⟨hl,hg⟩ := hd n hn
    have h : X.p (-r) ≤ |⟪i ↦ delta (f i) (n i)-p i⟫| := hl (by linarith)
    rw [seq_abs] at h
    filter_upwards [ofSeq_le_ofSeq.mp h, hg, X.large] with i hi hi' h
    exact ⟨by rwa [one_div,← Real.rpow_neg (by linarith : 0 ≤ X.t i)], hi'⟩
  have hm' : ∃ k : ℕ → ℤ, ∀ᶠ i in 𝓤, ∀ n ∈ s i,
      1/(X.t i^r) ≤ delta (f i) n - k i ∧ delta (f i) n - k i ≤ 1-1/(X.t i^r) := by
    rcases hsgn with h|h
    · refine ⟨p,?_⟩
      filter_upwards [hu,hq',forall_mem (s := s) (p := fun i n => (p i:ℝ) ≤ delta (f i) n)
        fun n hn => ofSeq_le_ofSeq.mp (h n hn)] with i hi hi' hh
      intro n hn
      have hd := hi n hn
      rw [abs_of_nonneg (sub_nonneg.mpr (hh n hn))] at hd
      have : 1/(X.t i^r) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hi'.le
      constructor <;> linarith
    refine ⟨fun i => p i-1,?_⟩
    filter_upwards [hu,hq',forall_mem (s := s) (p := fun i n => delta (f i) n ≤ (p i:ℝ))
      fun n hn => ofSeq_le_ofSeq.mp (h n hn)] with i hi hi' hh
    intro n hn
    have hd := hi n hn
    rw [abs_of_nonpos (sub_nonpos.mpr (hh n hn))] at hd
    have : 1/(X.t i^r) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hi'.le
    push_cast; constructor <;> linarith
  obtain ⟨k,hk⟩ := hm'
  rw [abs_of_nonneg (size_nn _)]
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [hk,hs,hm,X.large] with i hi hh hm hl
  simpa using kusmin hh (f i) (k i) (by have : 0 < X.t i := (by linarith); positivity : 0 < 1/(X.t i^r)) hi hm

lemma low_positive {x y : ℝ*} (hx : Low X x a) (hp : 0 < x)
    (he : Up X (y-x) b) (hb : b < a) : 0 < y ∧ Low X y a := by
  have h := he.lt hx hb
  rw [abs_of_pos hp] at h
  have hp' : 0 < y := by linarith [(abs_lt.mp h).1]
  refine ⟨hp',?_⟩
  by_contra hh
  unfold Low at hh; push Not at hh
  obtain ⟨c,hc,hc'⟩ := hh
  have hy : Up X y c := fun _ h => hc'.le.trans (X.lt h).le
  have h' := hy.minus he
  rw [sub_sub_cancel] at h'
  exact (hx.le h').not_gt (max_lt hc hb)

lemma kusmin_group {z : ℕ → ℝ} (hz : Sz X (ofSeq z) a) (ha : a < 2)
    (hs : ∀ᶠ i in 𝓤, Seg (s i)) (hp : Range X s 1) :
    Up X (size fun i => ∑ p ∈ s i, wave (-z i / (p:ℝ))) (2-a) := by
  let f := fun i (p : ℕ) => -z i / (p:ℝ)
  have hd (i) (p : ℕ) (h : 0 < p) : delta (f i) p = z i/((p:ℝ)*(↑(p+1:ℕ))) := by
    unfold delta f; push_cast; field_simp; ring
  have hu (p) (h : p ∈ᵤ s) : Sz X ⟪i ↦ delta (f i) (p i)⟫ (a-2) := by
    rw [show ⟪i ↦ delta (f i) (p i)⟫ = ofSeq z / (N p * N (fun i => p i+1)) from
      seq_eq.mpr ((N_pos.mp (hp p h).pos).mono fun i h => hd i _ h)]
    exact (hz.div ((hp p h).mul ((hp p h).nat_add one_pos))).eq (by ring)
  have he : Z (fun _ => 0) = 0 := Z_zero.mpr (.of_forall fun _ => rfl)
  refine kusmin_up f (fun _ => 0) (by linarith) hs ?_ ?_ (.inl fun p h => he.le.trans (hu p h).pos.le)
  · filter_upwards [hp.positive,hz.evt] with i hi hv
    intro p h h'
    rw [hd i _ (hi _ h),hd i _ (hi _ h')]
    have := hi _ h;gcongr <;> omega
  · intro n hn
    have h := hu n hn
    rw [he,sub_zero,neg_sub]
    refine ⟨h.lo,?_⟩
    simpa using (h.up.evt (by linarith) (by norm_num : (0:ℝ) < 3/4)).mono fun _ h => h.le

end Averaged
