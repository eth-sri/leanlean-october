module
public import Averaged.Exclusion

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-!
The whole range of six new estimates is covered by two chords in the
`(D,g)` plane. Here `D` bounds the log dual length at the top index
scale, and `g` is the log smoothing width, to base the height. The
conclusion uses the dual length itself as base.
-/
structure Profile (D g : ℝ) : Prop where
  g0 : 0.2807 ≤ g
  g1 : g ≤ 0.295
  d0 : 0.13 ≤ D
  d1 : D ≤ 0.2155
  chord : 0.17752*D+0.257343 ≤ g ∨ 0.13114*D+0.265947 ≤ g

variable {D g u δ w r : ℝ}

private lemma admit3 (hu : 0.4 < u) (hu' : 2*u+2 ≤ 3.273)
    (hd' : δ < 0.1) (hw : 0 ≤ w) (hr : u+w ≤ r)
    (hvm : 1+(3-(2*u+1))/3-(3-(2*u+1))/4-((2*u+2)-3) > 12*δ)
    (hvm' : 1+(3-(2*u+1))/3-(3-(2*u+1))/4 > 12*δ) :
    Admits u δ (1-w/2) r := by
  let h := (3-(2*u+1))/4
  let K := (3-(2*u+1))/3
  refine ⟨hu,hd',by linarith,3,K,h,1+h-K+max 0 (1-3*K),
    ⟨by decide,?_,?_,?_,?_,?_,.inl ⟨?_,?_,le_rfl⟩⟩,?_,?_,?_⟩ <;>
    norm_num [h,K,max_def] <;> (try split_ifs) <;> linarith

private lemma admit4 (hu : 3.273 ≤ 2*u+2) (hu' : 2*u+2 < 4.58)
    (hd' : δ < 0.1) (hw : 0 ≤ w)
    (hc : 1+(2*δ+1-(1-w/2))-r < 2-20*δ)
    (hg : 20*δ < 1+(4-(2*u+1))/5)
    (hvm : 3.6 ≤ 2*u+2 → 20*δ < 1+(4-(2*u+1))/3-(4-(2*u+1))/5)
    (hvm' : 3.6 ≤ 2*u+2 → 20*δ < 1+(4-(2*u+1))/3-(4-(2*u+1))/5-(2*u+2-4))
    (hm : 2*u+2 ≤ 3.6 → 20*δ < 4*((4-(2*u+1))/5))
    (hl : 2*u+2 ≤ 3.6 → 20*δ < 2-2*((4-(2*u+1))/5)) :
    Admits u δ (1-w/2) r := by
  let h := (4-(2*u+1))/5
  let K := (4-(2*u+1))/3
  let A := if 3.6 ≤ 2*u+2 then 1+h-K+max 0 (1-3*K) else max (2*h) (2-3*K+h)
  refine ⟨by linarith,hd',by linarith,4,K,h,max (1-h) A,
    ⟨by decide,?_,?_,?_,?_,le_max_left _ _,?_⟩,?_,?_,?_⟩
  all_goals try (norm_num [h,K];linarith)
  · unfold A
    split
    · left;refine ⟨?_,?_,le_max_right _ _⟩ <;> dsimp [K,h] <;> linarith
    · right;refine ⟨?_,?_,le_max_right _ _⟩ <;> dsimp [K,h] <;> linarith
  norm_num [h,K,A,max_lt_iff]
  refine ⟨⟨by linarith,?_⟩,by linarith⟩
  split
  · rename_i h
    have := hvm (by linarith)
    have := hvm' (by linarith)
    rw [max_def];split <;> linarith
  · rename_i h
    exact max_lt (by linarith [hl (by linarith)]) (by linarith [hm (by linarith)])

set_option maxHeartbeats 1500000 in
lemma normalized {G Y : ℝ} (h0 : 0.2807*Y ≤ G)
    (hD : 1-w/2 ≤ 0.2155*Y)
    (hprof : 0.17752*(1-w/2)+0.257343*Y ≤ G ∨ 0.13114*(1-w/2)+0.265947*Y ≤ G)
    (hw : 0 ≤ w) (hw' : w = Y-2*G-(2*u+1))
    (hδ : δ = 1+u-G) (hd : 0 ≤ δ) (hbaa : G ≤ (2+4*(2*u+1))/7)
    (hr : u+w ≤ r) :
    4*u+2.8 ≤ Y ∧ Admits u δ (1-w/2) r := by
  have he : δ < 0.1 := by rcases hprof with h|h <;> linarith
  refine ⟨by linarith,?_⟩
  cases le_total (2*u+2) 3.273 with
  | inl h =>
    apply admit3 (by rcases hprof with h|h <;> linarith) h he hw hr <;>
      rcases hprof with h|h <;> linarith
  | inr h =>
    apply admit4 h (by linarith) he hw <;> (try intro) <;>
      rcases hprof with h|h <;> linarith

lemma Profile.admit {n m q : ℝ} (h : Profile D g) (hm : m ≤ 1-2*g)
    (hn : n = q-(1+m)/2) (hL : q ≤ 1-g+D) (hr : 1-2*g ≤ r+(n+m)/2)
    (hh : g ≤ (n+m)/2) (hb : g ≤ (2*n+4*m)/7) :
    0 < n ∧ 4*((m-n)/2/n)+2.8 ≤ 1/n ∧
    Admits ((m-n)/2/n) (1+(m-n)/2/n-g/n) (1-(1-2*g-m)/n/2) (r/n) := by
  have hp : 0 < n := by linarith [h.g0]
  refine ⟨hp,normalized (G := g/n) ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_⟩
  · field_simp;linarith [h.g0]
  · field_simp;linarith [h.d1]
  · rcases h.chord with h|h
    · left;field_simp;linarith
    · right;field_simp;linarith
  all_goals field_simp; linarith

end Averaged
