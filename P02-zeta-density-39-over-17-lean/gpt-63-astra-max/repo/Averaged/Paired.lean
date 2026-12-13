module
public import Averaged.Powers

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-!
Two reciprocal phases on the dual block. `d` will be 3 or 4. `R d z`
and its derivative are the last two coordinates of the Vinogradov cells
(up to sign and a factor d). We group by the integer `j` nearest to
the slope difference. For each pair the residual in the vertical
coordinate is within `H²/K³` of an integer.
-/

abbrev Point := ℕ × ℕ
abbrev Track := ℕ → Point
abbrev Label := ℕ → Point → ℤ

def val (f : Label) (x : Track) : ℝ* := Z (seq f x)
def n (x : Track) : ℝ* := ⟪i ↦ ((x i).1:ℝ)⟫
def m (x : Track) : ℝ* := ⟪i ↦ ((x i).2:ℝ)⟫
def gap : Label := fun _ p => (p.1:ℤ)-p.2
lemma gap_eq (x : Track) : val gap x = n x - m x := seq_eq.mpr <| .of_forall fun _ => by simp [seq,gap]

def F (d : ℕ) (z w j : ℝ*) (x : Track) := R d z (n x)-R d w (m x)-j*m x
def E (d : ℕ) (z w j : ℝ*) (x : Track) := D d z (n x)-D d w (m x)-j
def C (d : ℕ) (z w : ℝ*) (x : Track) := B d z (n x)-B d w (m x)

def chord (d : ℕ) (z w j : ℝ*) (x y : Track) :=
  F d z w j y - F d z w j x - D d z (n x)*(val gap y - val gap x)

structure Source (X : Scale) (d : ℕ) (K h : ℝ) (z w : ℝ*) : Prop where
  d0 : 0 < d
  h0 : 0 < h
  hK : h < K
  z0 : Sz X z (d+2-3*K)
  w0 : Sz X w (d+2-3*K)

structure Hit (X : Scale) (d : ℕ) (K h : ℝ) (z w j : ℝ*) (f : Label) (x : Track) : Prop where
  hn : Sz X (n x) 1
  hm : Sz X (m x) 1
  off : n x ≠ m x
  near : Up X (E d z w j x) (h-3*K)
  pos : Up X (F d z w j x - val f x) (2*h-3*K)

variable {X : Scale} {d : ℕ} {K h b e a l : ℝ} {z w j : ℝ*} {x y : Track} {f : Label} {s : Fam Point}

lemma Hit.diff (hx : Hit X d K h z w j f x) (hy : Hit X d K h z w j f y)
    (hf : val f x = val f y) : Up X (F d z w j y-F d z w j x) (2*h-3*K) := by
  have ht := hy.pos.sub hx.pos
  rw [hf, sub_sub_sub_cancel_right] at ht
  exact ht

lemma Hit.sep (hx : Hit X d K h z w j f x) : Low X (n x-m x) 0 := by
  rw [← gap_eq]
  exact Z_low (show val gap x ≠ 0 by rw [gap_eq]; exact sub_ne_zero.mpr hx.off)

private lemma count_tracks (ha : 0 ≤ a)
    (h : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (n x-n y) a ∧ val gap x = val gap y) :
    Up X (num s) a := by
  let p : Label := fun _ x => x.1
  have he (x : Track) : Z (seq p x) = n x := seq_eq.mpr (.of_forall fun _ => by simp [seq,p])
  have hi : Up X (num (img s p)) a := by
    refine int_img p ha ?_
    intro x hx y hy
    change Up X (Z (seq p x) - Z (seq p y)) _
    rw [he,he]; exact (h x hx y hy).1
  rw [← add_zero a]
  refine fibres p hi fun t ht hp => single ?_
  intro x hx y hy
  have hg := Z_eq.mp (h x (mem_of hx ht) y (mem_of hy ht)).2
  filter_upwards [hp x hx y hy,hg] with i h₁ h₂
  simp [seq,p,gap] at h₁ h₂
  exact Prod.ext h₁ (by omega)

lemma sign_cases (g : ℕ → Point → ℝ) (T : Track → ℝ*)
    (hg : ∀ x, T x = ofSeq (seq g x))
    (hp : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ y, y ∈ᵤ t → |T x| ≤ |T x + T y|) → Up X (num t) a) :
    Up X (num s) a := by
  refine Averaged.split (fun i p => 0 ≤ g i p) ?_ ?_ <;> intro t ht hs <;> refine hp t ht ?_
  · have nn (x) (hx : x ∈ᵤ t) : 0 ≤ T x := by rw [hg]; exact ofSeq_le_ofSeq.mpr (hs x hx)
    intro x hx y hy; rw [abs_of_nonneg (nn x hx)]
    exact (le_add_of_nonneg_right (nn y hy)).trans (le_abs_self _)
  · have nn (x) (hx : x ∈ᵤ t) : T x ≤ 0 := by
      rw [hg]; exact ofSeq_le_ofSeq.mpr ((hs x hx).mono fun _ h => (lt_of_not_ge h).le)
    intro x hx y hy; rw [abs_of_nonpos (nn x hx)]
    exact (neg_le_neg (add_le_of_nonpos_right (nn y hy))).trans (neg_le_abs _)

lemma cells (hs : Source X d K h z w) (hk : 2*K < 1) (hl : l ≤ 1)
    (hb : 2*b+l ≤ 3*K) (hK : b ≤ K) (he : e ≤ 2*h)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w j f x)
    (close : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (n y-n x) l →
      Up X (val gap y-val gap x) b ∧ Up X (chord d z w j x y) (-K))
    (tight : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (n y-n x) l →
      val gap y = val gap x → val f y = val f x → Up X (n y-n x) (2*h-e)) :
    Up X (num s) (1-l+(2*h-e)) := by
  have hc (x) (hx : x ∈ᵤ s) (y) (hy : y ∈ᵤ s) (hxy : Up X (n y-n x) l) :
      Up X (val gap y-val gap x) b ∧
      Up X (val f y-val f x - D d z (n x)*(val gap y-val gap x)) (-K) := by
    obtain ⟨hg,hd⟩ := close x hx y hy hxy
    refine ⟨hg,?_⟩
    have ht := ((hit y hy).pos.sub (hit x hx).pos).mono
      (show 2*h-3*K ≤ -K from by linarith [hs.hK])
    unfold chord at hd
    convert hd.sub ht using 1; ring
  refine cell_bound (s := s) (fun _ p => p.1) gap f (fun x => D d z (n x)) hl hk hb hK
    (fun x hx => (hit x hx).hn.up) (fun x hx => (hs.z0.D (hit x hx).hn hs.d0).eq (by ring)) ?_ ?_ ?_
  · intro x hx y hy r h
    exact (invD hs.z0 (hit y hy).hn (hit x hx).hn h hs.d0).mono (by linarith)
  · intro x hx y hy h
    obtain ⟨hg,hu⟩ := hc x hx y hy (Up.flip (x := n x) (y := n y) h)
    refine ⟨hg.flip,?_⟩
    convert hu.neg using 1; change val f x - val f y - D d z (n x)*(val gap x-val gap y) = _; ring
  · intro t ht hf
    refine count_tracks (by linarith) ?_
    intro y hy x hx
    obtain ⟨hn,he⟩ := hf y hy x hx
    have h1 := (hc x (mem_of hx ht) y (mem_of hy ht) hn).2
    change val gap y = val gap x at he
    rw [he,sub_self,mul_zero,sub_zero] at h1
    exact ⟨tight _ (mem_of hx ht) _ (mem_of hy ht) hn he
      (Z_same h1 (by linarith [hs.h0,hs.hK])),he⟩

end Averaged
