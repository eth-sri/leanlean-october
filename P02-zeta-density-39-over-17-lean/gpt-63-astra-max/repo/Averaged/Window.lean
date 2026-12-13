module
public import Averaged.Kusmin

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open Real

def cen (t s : ℝ) (p : ℕ) := freq t s / (p:ℝ)^2
def key (t s : ℝ) (n : ℕ) := ⌊principal t s n + 1/2⌋₊
def win (B : ℕ) (c : ℝ) := Icc (⌊c⌋₊-B) (⌊c⌋₊+B)

def ctrSeq (t s : ℕ → ℝ) (p : ℕ → ℕ) := fun i => cen (t i) (s i) (p i)
def idx (t s : ℕ → ℝ) (n : ℕ → ℕ) := fun i => key (t i) (s i) (n i)
def band (B : ℕ → ℕ) (c : ℕ → ℝ) := fun i => win (B i) (c i)

variable {X : Scale} {u y a b : ℝ} {t s c : ℕ → ℝ} {p n B : ℕ → ℕ}

lemma nat_floor_est (hc : 0 < ofSeq c) : Up X (N (fun i => ⌊c i⌋₊) - ofSeq c) 0 := by
  apply (Ord.one X).up.le
  change |⟪i ↦ (⌊c i⌋₊:ℝ)-c i⟫| ≤ _
  rw [seq_abs];apply (ofSeq_le_ofSeq (g := fun _ => 1)).mpr
  filter_upwards [(ofSeq_lt_ofSeq (f := fun _ => 0)).mp hc] with i hi
  exact abs_le.mpr (by constructor <;> linarith [Nat.floor_le hi.le,Nat.lt_floor_add_one (c i)])
lemma Sz.floor (hc : Sz X (ofSeq c) a) (ha : 0 < a) : Sz X (N fun i => ⌊c i⌋₊) a :=
  hc.close (nat_floor_est hc.pos) ha
lemma pick_N (X : Scale) (ha : 0 < a) : ∃ p, Sz X (N p) a :=
  ⟨_,(Sz.scale X a).floor ha⟩

lemma key_anti {t s : ℝ} (h : 0 < step t s) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    key t s y ≤ key t s x := by
  unfold key principal;gcongr

lemma key_approx {t s : ℝ} (h : 0 < step t s) (n : ℕ) :
    |principal t s n - key t s n| ≤ 1/2 := by
  have hp : 0 ≤ principal t s n := by unfold principal;positivity
  unfold key; rw [abs_le]
  constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ principal t s n + 1/2),
    Nat.lt_floor_add_one (principal t s n + 1/2)]

lemma key_eq {t s : ℝ} {n p : ℕ} (h : |principal t s n - p| < 1/2) : key t s n = p := by
  rw [abs_lt] at h
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ principal t s n + 1/2)).mpr; constructor <;> linarith

lemma Scene.idx_size (S : Scene X y u t s) (hn : Sz X (N n) (2*u+1)) : Sz X (N (idx t s n)) 1 := by
  have h : Sz X ⟪i ↦ principal (t i) (s i) (n i)⟫ 1 := (S.gap.div hn.sqrt).eq (by linarith)
  refine h.close (b := 0) ?_ zero_lt_one
  apply (Ord.one X).up.le
  change |⟪i ↦ ((key (t i) (s i) (n i)):ℝ) - principal (t i) (s i) (n i)⟫| ≤ _
  rw [seq_abs]
  exact (ofSeq_le_ofSeq (g := fun _ => 1)).mpr (S.gap.evt.mono fun _ h => by
    rw [abs_sub_comm]; exact (key_approx h _).trans (by norm_num))

lemma Scene.center (S : Scene X y u t s) (hp : Sz X (N p) 1) :
    Sz X (ofSeq (ctrSeq t s p)) (2*u+1) := (S.vscale.div (hp.pow 2)).eq (by push_cast;ring)

lemma win_mem {n B : ℕ} {c : ℝ} : n ∈ win B c ↔ |(n:ℝ) - (⌊c⌋₊:ℝ)| ≤ B := by
  rw [win,mem_Icc,abs_le]
  have : (n:ℝ) ≤ (⌊c⌋₊:ℝ)+B ↔ n ≤ ⌊c⌋₊+B := by norm_cast
  have h' : (⌊c⌋₊:ℝ) ≤ n+(B:ℝ) ↔ ⌊c⌋₊ ≤ n+B := by norm_cast
  rw [Nat.sub_le_iff_le_add,← this,←h'];constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma band_near (hc : Sz X (ofSeq c) a) (hb : Sz X (N B) b) (hb' : 0 < b)
    (hn : n ∈ᵤ band B c) : Up X (N n-ofSeq c) b := by
  rw [← sub_add_sub_cancel _ (N (fun i => ⌊c i⌋₊))]
  refine Up.add (hb.up.le ?_) ((nat_floor_est hc.pos).mono hb'.le)
  change |⟪i ↦ (n i:ℝ) - (⌊c i⌋₊:ℝ)⟫| ≤ _
  rw [seq_abs];exact ofSeq_le_ofSeq.mpr (hn.mono fun _ h => win_mem.mp h)
lemma band_range (hc : Sz X (ofSeq c) a) (hb : Sz X (N B) b) (hb' : 0 < b) (ha : b < a) :
    Range X (band B c) a := fun _ hn => hc.close (band_near hc hb hb' hn) ha
lemma band_size (hc : Sz X (ofSeq c) a) (hb : Sz X (N B) b) (hb' : 0 < b) :
    Up X (num (band B c)) b := by
  refine nat_count hb'.le fun n hn p hp => ?_
  simpa using (band_near hc hb hb' hn).sub (band_near hc hb hb' hp)

lemma Scene.offset (S : Scene X y u t s) (hp : Sz X (N p) 1) (hn : Sz X (N n) (2*u+1)) :
    ∃ r, Sz X r (-2*u) ∧ ⟪i ↦ principal (t i) (s i) (n i)⟫ - N p =
      r*(ofSeq (ctrSeq t s p)-N n) := by
  have hc := S.center hp
  refine ⟨_,(hp.div ((hc.sqrt.sum hn.sqrt).mul hn.sqrt)).eq (by linarith),?_⟩
  have he : ⟪i ↦ step (t i) (s i)⟫ = N p * ⟪i ↦ √(ctrSeq t s p i)⟫ := by
    apply seq_eq.mpr
    filter_upwards [S.gap.evt,hp.evt] with i h hp
    change step _ _ = (p i:ℝ) * √(step (t i) (s i)^2/(p i:ℝ)^2)
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq h.le,Real.sqrt_sq hp.le,mul_div_cancel₀ _ hp.ne']
  change ⟪i ↦ step (t i) (s i)⟫ / ⟪i ↦ √(n i:ℝ)⟫ - _ = _
  have h := congrArg (fun x => x * (⟪i ↦ √(ctrSeq t s p i)⟫ + ⟪i ↦ √(n i:ℝ)⟫)) (sqrt_diff hc hn)
  rw [div_mul_cancel₀ _ (hc.sqrt.sum hn.sqrt).ne] at h
  rw [he,← h];field_simp [(hc.sqrt.sum hn.sqrt).ne,hn.sqrt.ne]

lemma Scene.in_band (S : Scene X y u t s) (hp : Sz X (N p) 1) (hb : Sz X (N B) b)
    (h0 : 0 < b) (h1 : b < 2*u) (hn : n ∈ᵤ band B (ctrSeq t s p)) :
    ∀ᶠ i in 𝓤, key (t i) (s i) (n i) = p i := by
  have hx := S.center hp
  have h := band_near hx hb h0 hn
  obtain ⟨r,hr,he⟩ := S.offset hp (hx.close h (by linarith))
  have ht := hr.up.mul h.flip
  rw [←he] at ht
  exact (ht.evt (by linarith) (by norm_num : 0 < (1:ℝ)/2)).mono fun _ hi => key_eq hi

lemma low_close {x y : ℝ*} (hx : Low X x a) (he : Up X (y-x) b) (hb : b < a) :
    Low X y a ∧ (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  rcases hx.ne.lt_or_gt with hp|hp
  · have hl : Low X (-x) a := fun _ h => by rw [abs_neg]; exact hx h
    have h := low_positive (y := -y) hl (neg_pos.mpr hp) (by rw [neg_sub_neg]; exact he.flip) hb
    exact ⟨fun _ h' => by simpa using h.2 h',fun h => (hp.not_gt h).elim,fun _ => neg_pos.mp h.1⟩
  have h := low_positive hx hp he hb
  exact ⟨h.2,fun _ => h.1,fun h => (hp.not_gt h).elim⟩

lemma Scene.near_kl (S : Scene X y u t s) (M : ℕ → ℝ)
    (hn : Sz X (N n) (2*u+1)) (he : ∀ᶠ i in 𝓤, key (t i) (s i) (n i) = p i) :
    ∀ᶠ i in 𝓤, |inc (t i) (s i) (M i) (n i)-p i| ≤ 3/4 := by
  filter_upwards [(S.inc_est M hn).evt (by linarith [S.u0]) (by norm_num : (0:ℝ) < 1/4),he,S.gap.evt]
    with i hi h hg
  rw [← h,←sub_add_sub_cancel _ (principal (t i) (s i) (n i))]
  exact (abs_add_le ..).trans (by linarith [key_approx hg (n i)])

lemma Scene.far_kl (S : Scene X y u t s) (hp : Sz X (N p) 1) (M : ℕ → ℝ)
    (hn : Sz X (N n) (2*u+1)) (hb : Sz X (N B) b) (h0 : 0 < b)
    (hf : ∀ᶠ i in 𝓤, n i ∉ band B (ctrSeq t s p) i) :
    let k := N fun i => ⌊ctrSeq t s p i⌋₊
    let D := ⟪i ↦ inc (t i) (s i) (M i) (n i)⟫ - N p
    Low X D (-(2*u-b)) ∧ (N n < k → 0 < D) ∧ (k < N n → D < 0) := by
  let k := N fun i => ⌊ctrSeq t s p i⌋₊
  have hl : Low X (k-N n) b := by
    refine hb.lo.trans ?_
    rw [abs_of_pos hb.pos,abs_sub_comm]
    change _ ≤ |⟪i ↦ (n i:ℝ)-(⌊ctrSeq t s p i⌋₊:ℝ)⟫|
    rw [seq_abs]; exact ofSeq_le_ofSeq.mpr (hf.mono fun _ h => le_of_not_ge (mt win_mem.mpr h))
  obtain ⟨r,hr,he⟩ := S.offset hp hn
  have hu := (S.inc_est M hn).add ((hr.up.mul (nat_floor_est (S.center hp).pos).flip).mono (by linarith))
  have he' : ⟪i ↦ inc (t i) (s i) (M i) (n i)⟫ - N p - r*(k-N n) =
      ⟪i ↦ inc (t i) (s i) (M i) (n i)⟫ - ⟪i ↦ principal (t i) (s i) (n i)⟫ +
      r*(ofSeq (ctrSeq t s p)-k) := by linear_combination he
  rw [← he'] at hu
  obtain ⟨h1,h2,h3⟩ := low_close (hr.lo.mul hl) hu
    (by linarith)
  exact ⟨h1.mono (by linarith),fun h => h2 (mul_pos hr.pos (sub_pos.mpr h)),
    fun h => h3 (mul_neg_of_pos_of_neg hr.pos (sub_neg.mpr h))⟩

def atom (t s M : ℝ) (n : ℕ) := wave (phase t s M n)
variable {J : Fam ℕ} {M : ℕ → ℝ}

lemma Scene.outside (S : Scene X y u t s) (hp : Sz X (N p) 1) (M : ℕ → ℝ)
    (hb : Sz X (N B) b) (h0 : 0 < b) (h1 : b < 2*u) (hJ : ∀ᶠ i in 𝓤, Seg (J i))
    (hj : Range X J (2*u+1)) (he : ∀ᶠ i in 𝓤, ∀ n ∈ J i, key (t i) (s i) n = p i) :
    Up X (size fun i => ∑ n ∈ J i \ band B (ctrSeq t s p) i, atom (t i) (s i) (M i) n) (2*u-b) := by
  let k := fun i => ⌊ctrSeq t s p i⌋₊
  let I := fun i => J i \ band B (ctrSeq t s p) i
  have h {V : Fam ℕ} (hs : V ⊆ᵤ I) (hv : ∀ᶠ i in 𝓤, Seg (V i))
      (hd : (∀ᶠ i in 𝓤, ∀ n ∈ V i, n < k i) ∨ (∀ᶠ i in 𝓤, ∀ n ∈ V i, k i < n)) :
      Up X (size fun i => ∑ n ∈ V i, atom (t i) (s i) (M i) n) (2*u-b) := by
    have hV : V ⊆ᵤ J := sub_tr hs (.of_forall fun _ => sdiff_subset)
    have hR : Range X V (2*u+1) := fun _ hn => hj _ (mem_of hn hV)
    have hf (n) (hn : n ∈ᵤ V) := S.far_kl hp M (hR _ hn) hb h0
      ((mem_of hn hs).mono fun _ h => (mem_sdiff.mp h).2)
    let f := fun i (n : ℕ) => phase (t i) (s i) (M i) n
    have hr (n) (hn : n ∈ᵤ V) : ⟪i ↦ delta (f i) (n i)⟫ = ⟪i ↦ inc (t i) (s i) (M i) (n i)⟫ := by
      apply seq_eq.mpr;exact .of_forall fun _ => by simp [delta,f,inc]
    refine kusmin_up f (fun i => p i) (by linarith) hv ?_ ?_ ?_
    · filter_upwards [S.hs.evt,S.order,hR.positive] with i hi ho hp
      intro n hn _;simpa [delta,f,inc] using inc_anti (M := M i) hi ho (hp _ hn)
    · intro n hn
      rw [hr n hn,← N_cast]
      refine ⟨(hf n hn).1,?_⟩
      have hu := S.near_kl M (hR _ hn) ((he.and (mem_of hn hV)).mono fun _ h => h.1 _ h.2)
      simpa [inc,f,delta] using hu
    · rcases hd with hd|hd
      · left; intro n hn;rw [hr n hn,←N_cast]
        exact (sub_pos.mp ((hf n hn).2.1 (ofSeq_lt_ofSeq.mpr ((hd.and hn).mono fun _ h => Nat.cast_lt.mpr (h.1 _ h.2))))).le
      right; intro n hn;rw [hr n hn,←N_cast]
      exact (sub_neg.mp ((hf n hn).2.2 (ofSeq_lt_ofSeq.mpr ((hd.and hn).mono fun _ h => Nat.cast_lt.mpr (h.1 _ h.2))))).le
  refine csplit (s := I) (fun i => atom (t i) (s i) (M i)) (fun i n => n < k i) ?_ ?_
  · refine h (.of_forall fun _ => filter_subset ..) ?_ (.inl (.of_forall fun _ _ hm => (mem_filter.mp hm).2))
    filter_upwards [hJ] with i hi
    intro x hx y hy z hz
    have hz' := hi (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_sdiff.mp (mem_filter.mp hy).1).1 hz
    simp only [I,mem_filter,Finset.mem_sdiff,band,win,mem_Icc,k] at *; exact ⟨⟨hz',by omega⟩,by omega⟩
  refine h (.of_forall fun _ => filter_subset ..) ?_ (.inr (.of_forall fun i n hn => ?_))
  · filter_upwards [hJ] with i hi
    intro x hx y hy z hz
    have hz' := hi (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_sdiff.mp (mem_filter.mp hy).1).1 hz
    simp only [I,mem_filter,Finset.mem_sdiff,band,win,mem_Icc,k] at *; exact ⟨⟨hz',by omega⟩,by omega⟩
  simp only [I,mem_filter,Finset.mem_sdiff,band,win,mem_Icc,k] at *; omega

lemma Scene.cell_bound (S : Scene X y u t s) (hp : Sz X (N p) 1) (M : ℕ → ℝ)
    (hJ : ∀ᶠ i in 𝓤, Seg (J i)) (hj : Range X J (2*u+1))
    (he : ∀ᶠ i in 𝓤, ∀ n ∈ J i, key (t i) (s i) n = p i) :
    Up X (size fun i => ∑ n ∈ J i, atom (t i) (s i) (M i) n) u := by
  have hu : 0 < u := by linarith [S.u0]
  obtain ⟨B,hB⟩ := pick_N X hu
  have h := (S.outside hp M hB hu (by linarith) hJ hj he).mono (by linarith : 2*u-u ≤ u)
  have hb : Up X (num fun i => J i ∩ band B (ctrSeq t s p) i) u :=
    (band_size (S.center hp) hB hu).pos (num_nn _) (num_le (.of_forall fun _ => inter_subset_right))
  have ht := h.cadd (csum_wave (fun i (n : ℕ) => phase (t i) (s i) (M i) n) hb)
  apply ht.congr_c
  filter_upwards with i
  rw [add_comm]; exact (sum_inter_add_sum_sdiff _ _ (atom (t i) (s i) (M i))).symm

end Averaged
