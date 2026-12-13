module
public import Averaged.Flat

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-- Conditions for the two spacing estimates, with `a` an upper bound
for the exponent of a two-variable collision count. -/
structure Scheme (d : ℕ) (K h a : ℝ) : Prop where
  degree : 2 ≤ d
  h0 : 0 < h
  h1 : h < 1
  hK : h < K
  eqn : ((d:ℝ)+1)*h = 3*K
  diag : 1-h ≤ a
  branch : (2*K < 1 ∧ K < 2*h ∧ 1+h-K+max 0 (1-3*K) ≤ a) ∨
    (2*h < 1 ∧ 1+h < 3*K ∧ max (2*h) (2-3*K+h) ≤ a)

variable {X : Scale} {d : ℕ} {K h a : ℝ} {z w : ℝ*} {s : Fam Point}

def Located (X : Scale) (s : Fam Point) := ∀ x, x ∈ᵤ s → Sz X (n x) 1 ∧ Sz X (m x) 1

def Match (X : Scale) (d : ℕ) (h : ℝ) (z w : ℝ*) (s : Fam Point) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ d → ∃ f : Label, ∀ x, x ∈ᵤ s →
    Up X (R (j+1) z (n x) - R (j+1) w (m x) - val f x) (-j*h)

lemma off_count (sc : Scheme d K h a) (hz : Sz X z (d+2-3*K)) (hw : Sz X w (d+2-3*K))
    (loc : Located X s) (ht : Match X d h z w s) (off : ∀ x, x ∈ᵤ s → n x ≠ m x) : Up X (num s) a := by
  have hd := sc.degree
  obtain ⟨f,hf⟩ := ht (d-1) (by omega) (by omega)
  obtain ⟨g,hg⟩ := ht d (by omega) le_rfl
  let G : Label := fun i p => -(d:ℤ)*g i p
  let F' : Label := fun i p => f i p - G i p * p.2
  have hs : Source X d K h z w := ⟨by omega,sc.h0,sc.hK,hz,hw⟩
  have hit (x) (hx : x ∈ᵤ s) : Hit X d K h z w (val G x) F' x := by
    refine ⟨(loc x hx).1,(loc x hx).2,off x hx,?_,?_⟩
    · have e : val G x = -(d:ℝ*) * val g x := by
        rw [← map_natCast (Hyperreal.coeRingHom) d]
        exact seq_eq.mpr (.of_forall fun _ => by simp [seq,G])
      convert ((Sz.nat X hs.d0).toOrd.neg.up.mul (hg x hx)).mono
        (by linarith [sc.eqn] : 0 + -↑d*h ≤ h-3*K) using 1
      unfold E D; rw [e]; ring
    · have e : val F' x = val f x - val G x * m x := seq_eq.mpr (.of_forall fun _ => by simp [seq,F'])
      have h1 := hf x hx
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h1
      convert h1.mono (by linarith [sc.eqn] : -(↑d-1)*h ≤ 2*h-3*K) using 1
      unfold F; rw [e]; ring
  rcases sc.branch with ⟨hk,hh,ha⟩|⟨hh,hk,ha⟩
  · exact (stationary hs hk hh hit).mono ha
  exact (flat hs hh hk hit).mono ha

private lemma some_level {r : ℝ} (hl : 2-h < r)
    (hu : r ≤ 1+((d:ℝ)+1)*(1-h)) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ d ∧
    1+(j:ℝ)*(1-h) < r ∧ r ≤ 1+((j:ℝ)+1)*(1-h) := by
  induction d with
  | zero => norm_num at hu; linarith
  | succ d ih =>
    rcases le_or_gt r (1+((d:ℝ)+1)*(1-h)) with hr|hr
    · obtain ⟨j,hj,hj',h,h'⟩ := ih hr
      exact ⟨j,hj,hj'.trans (Nat.le_succ d),h,h'⟩
    exact ⟨d+1,by omega,le_rfl,by rwa [Nat.cast_succ],hu⟩

private lemma diag_R {r : ℝ} {j : ℕ} {f : Label}
    (hj : 1 ≤ j) (hl : 1+(j:ℝ)*(1-h) < r) (hu : r ≤ 1+((j:ℝ)+1)*(1-h))
    (h0 : 0 ≤ h) (hw : Ord X z r) (loc : Located X s)
    (hf : ∀ x, x ∈ᵤ s → Up X (R (j+1) z (n x) - val f x) (-j*h))
    (diag : ∀ x, x ∈ᵤ s → n x = m x) : Up X (num s) (1-h) := by
  have hr (x) (hx : x ∈ᵤ s) : Ord X (R (j+1) z (n x)) (r-j-1) :=
    (hw.div ((loc x hx).1.pow (j+1)).toOrd).eq (by push_cast; ring)
  have hv (x) (hx : x ∈ᵤ s) : Ord X (val f x) (r-j-1) :=
    (hf x hx).flip.sub_iff (by linarith) (hr x hx)
  have hz : Sz X |z| r := ⟨hw.abs,abs_pos.mpr hw.ne⟩
  have hmul := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by exact_mod_cast hj) h0
  refine cases_mem fun x hx => ?_
  have ha := (Z_low (hv x hx).ne).le (hv x hx).up
  refine Up.mono (a := r-j-1+((-j*h-(r-j-2))+0)) ?_ (by linarith)
  refine fibres f (int_bound _ ha fun x hx => (hv x hx).up) ?_
  intro t ht ht'
  refine point_count (by linarith) le_rfl ?_ ?_
  · intro x hx y hy
    have hy' := mem_of hy ht
    have hx' := mem_of hx ht
    have huv := (hf y hy').sub (hf x hx')
    rw [show val f y = val f x from Z_eq.mpr (ht' y hy x hx),sub_sub_sub_cancel_right] at huv
    have he : Up X (R (j+1) |z| (n y)-R (j+1) |z| (n x)) (-j*h) := by
      rcases le_total 0 z with hp|hp
      · rwa [abs_of_nonneg hp]
      rw [abs_of_nonpos hp]
      unfold R at huv ⊢; rw [neg_div,neg_div,neg_sub_neg]; exact huv.flip
    exact (invR hz (loc x hx').1 (loc y hy').1 he (Nat.succ_pos j)).mono (by push_cast; linarith)
  intro x hx y hy he
  rw [← diag x (mem_of hx ht),← diag y (mem_of hy ht),he,sub_self]; exact Up.zero0 _ _

lemma diag_count (sc : Scheme d K h a) (hz : Sz X z (d+2-3*K)) (hw : Sz X w (d+2-3*K))
    (loc : Located X s) (ht : Match X d h z w s) (diag : ∀ x, x ∈ᵤ s → n x = m x)
    (sep : Low X (z-w) (2-h/2)) : Up X (num s) a := by
  obtain ⟨r,hr,hr',ho⟩ := Ord.exists_between sep (hz.up.sub hw.up)
  obtain ⟨j,hj,hj',hl,hu⟩ := some_level (d := d) (h := h) (r := r) (by linarith [sc.h0])
    (by linarith [sc.eqn])
  obtain ⟨f,hf⟩ := ht j hj hj'
  refine (diag_R (f := f) hj hl hu sc.h0.le ho loc ?_ diag).mono sc.diag
  intro x hx
  have h := hf x hx
  unfold R at h ⊢; rw [diag x hx] at h ⊢
  rwa [sub_div]

lemma diag_simple (loc : Located X s) (diag : ∀ x, x ∈ᵤ s → n x = m x) : Up X (num s) 1 := by
  rw [← add_zero (1:ℝ)]
  refine point_count zero_le_one le_rfl (fun x hx y hy => (loc y hy).1.up.sub (loc x hx).1.up) ?_
  intro x hx y hy h; rw [← diag x hx,← diag y hy,h,sub_self]; exact Up.zero0 _ _

/-- Coincidence of the coefficient cells of two reciprocal phases. -/
def Collide (d H : ℕ) (v w : ℝ) (n m : ℕ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ d → ∃ k : ℤ,
    |v/(n:ℝ)^(j+1)-w/(m:ℝ)^(j+1)-k| ≤ 2*((H:ℝ)^j)⁻¹

lemma match_of_collide {z w : ℕ → ℝ} {H : ℕ → ℕ} (hh : Sz X ⟪i ↦ (H i:ℝ)⟫ h)
    (hc : ∀ᶠ i in 𝓤, ∀ p ∈ s i, Collide d (H i) (z i) (w i) p.1 p.2) :
    Match X d h (ofSeq z) (ofSeq w) s := by
  intro j hj hd
  choose! k hk using show ∀ i (p : Point), (∀ p ∈ s i, Collide d (H i) (z i) (w i) p.1 p.2) →
    p ∈ s i → ∃ r : ℤ, |z i/(p.1:ℝ)^(j+1)-w i/(p.2:ℝ)^(j+1)-r| ≤ 2*((H i:ℝ)^j)⁻¹
    from fun _ p h hp => h p hp j hj hd
  refine ⟨k,?_⟩
  intro x hx
  refine (((X.const 2).div (hh.pow j).lo).mono (by linarith : 0-j*h ≤ -↑j*h)).le ?_
  change |⟪i ↦ z i/((x i).1:ℝ)^(j+1)-w i/((x i).2:ℝ)^(j+1)-k i (x i)⟫| ≤ _
  rw [seq_abs]
  apply ofSeq_le_ofSeq.mpr
  exact (hc.and hx).mono fun i h => by simpa only [div_eq_mul_inv] using! hk i _ h.1 h.2

lemma fixed_count {z w : ℕ → ℝ} {H : ℕ → ℕ} (sc : Scheme d K h a)
    (hz : Sz X (ofSeq z) (d+2-3*K)) (hw : Sz X (ofSeq w) (d+2-3*K))
    (hh : Sz X ⟪i ↦ (H i:ℝ)⟫ h) (loc : Located X s)
    (hc : ∀ᶠ i in 𝓤, ∀ p ∈ s i, Collide d (H i) (z i) (w i) p.1 p.2)
    {b : ℝ} (hb : a ≤ b) (hd : 1 ≤ b ∨ Low X (ofSeq z - ofSeq w) (2-h/2)) :
    Up X (num s) b := by
  have hs {u : Fam Point} (hu : u ⊆ᵤ s) : Match X d h (ofSeq z) (ofSeq w) u :=
    match_of_collide hh ((hc.and hu).mono fun _ h p hp => h.1 p (h.2 hp))
  refine Averaged.split (fun _ p => p.1 = p.2) ?_ ?_
  · intro t ht he
    have hl : Located X t := fun x hx => loc x (mem_of hx ht)
    have hd' (x) (hx : x ∈ᵤ t) : n x = m x := seq_eq.mpr <| (he x hx).mono fun _ h => congrArg Nat.cast h
    rcases hd with h|h
    · exact (diag_simple hl hd').mono h
    exact (diag_count sc hz hw hl (hs ht) hd' h).mono hb
  intro t ht he
  refine (off_count sc hz hw (fun x hx => loc x (mem_of hx ht)) (hs ht) ?_).mono hb
  intro x hx h
  exact (Ultrafilter.eventually_not.mp (he x hx)) ((seq_eq.mp h).mono fun _ h => Nat.cast_injective h)

end Averaged
