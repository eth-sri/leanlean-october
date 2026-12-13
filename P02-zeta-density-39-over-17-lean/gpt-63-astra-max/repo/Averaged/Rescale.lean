module
public import Averaged.Admissible
public import LaterPairs.Native.ClassicalSecondDerivativePair
public import LaterPairs.Native.ExponentPairAProcess
public import TaoTrudgianYang2025.ExponentPairBProcess

@[expose] public section
noncomputable section
open Filter Hyperreal Finset MathCollab.Density.Stronger.Atkinson TaoTrudgianYang2025
namespace Averaged

variable {X : Scale} {n m q r g D a b : ℝ} {x : ℝ*} {t s z : ℕ → ℝ} {W : Fam ℝ} {M : ℕ → ℕ}

lemma baa : ExponentPair (2/7) (4/7) := by
  convert exponentPair_half_half.aProcess.aProcess.bProcess using 1 <;> norm_num

lemma Scale.height (X : Scale) : Sz X (ofSeq X.t) 1 :=
  ⟨X.base,(ofSeq_lt_ofSeq (f := fun _ => 0)).mpr <| X.large.mono fun _ h => by linarith⟩

def Scale.raise (X : Scale) (h : 0 < n) : Scale :=
  ⟨fun i => X.t i ^ n,(tendsto_rpow_atTop h).comp X.top⟩
lemma Scale.raised (X : Scale) (h : 0 < n) (a : ℝ) : (X.raise h).p a = X.p (a*n) := by
  apply seq_eq.mpr
  filter_upwards [X.large] with i hi
  rw [mul_comm,Real.rpow_mul (by linarith : 0 ≤ X.t i)];rfl
lemma Up.raise (hx : Up X x a) (hn : 0 < n) : Up (X.raise hn) x (a/n) := fun _ h => by
  rw [X.raised]; exact hx ((div_lt_iff₀ hn).mp h)
lemma Low.raise (hx : Low X x a) (hn : 0 < n) : Low (X.raise hn) x (a/n) := fun _ h => by
  rw [X.raised]; exact hx ((lt_div_iff₀ hn).mp h)
lemma Ord.raise (hx : Ord X x a) (hn : 0 < n) : Ord (X.raise hn) x (a/n) := ⟨hx.up.raise hn,hx.lo.raise hn⟩
lemma Sz.raise (hx : Sz X x a) (hn : 0 < n) : Sz (X.raise hn) x (a/n) := ⟨hx.toOrd.raise hn,hx.pos⟩

def Box (X : Scale) (t : ℕ → ℝ) := ∀ᶠ i in 𝓤, X.t i ≤ t i ∧ t i ≤ 2*X.t i
lemma Box.size (ht : Box X t) : Sz X (ofSeq t) 1 := by
  have h := (Sz.std X (by norm_num : (0:ℝ)<2)).mul X.height
  exact X.height.between (h.eq (zero_add 1)) (ofSeq_le_ofSeq.mpr (ht.mono fun _ h => h.1))
    (ofSeq_le_ofSeq.mpr (ht.mono fun _ h => h.2))

lemma peak_bound {k l : ℝ} (pair : ExponentPair k l) (hm : Sz X (N M) m) (hm' : m < 1)
    (ht : Box X t) (hs : Box X s) (hq : Ord X (ofSeq s-ofSeq t) q) (hn : n = q-(1+m)/2) :
    Up X ⟪i ↦ peak (M i) (s i) (t i)⟫ (max (k*n+l*m) (-n)) := by
  intro d hd
  obtain ⟨hd1,hd2⟩ := max_lt_iff.mp hd
  obtain ⟨e,hep,heq⟩ := exists_between (show 0 < (d-(k*n+l*m))/(|n+m|+1) from
    div_pos (by linarith) (by positivity))
  obtain ⟨η,hη,C,_,hc⟩ := pair.atkinson_prefixGramMax_bound hep
  have hu : Up X ⟪i ↦ Real.pi * (M i:ℝ)/(2*X.t i)⟫ (m-1) :=
    ((hm.up.const_mul Real.pi).div ((Sz.std X (by norm_num : (0:ℝ)<2)).mul X.height).lo).mono (by linarith)
  let R := fun i => √(X.t i * M i)
  have hR : Sz X (ofSeq R) ((1+m)/2) := (X.height.mul hm).sqrt
  have hq' : Sz X ⟪i ↦ |s i-t i|⟫ q := by
    rw [←seq_abs];exact ⟨hq.abs,abs_pos.mpr hq.ne⟩
  have he := (hq'.div hR).eq hn.symm
  have he' := (hR.div hq').eq (by linarith : (1+m)/2-q = -n)
  have hT := (((he.rpow (b := k+e) (by linarith [pair.inTriangle.1])).mul
    (hm.rpow (b := l+e) (by linarith [pair.inTriangle.2.2.1]))).up.plus he'.up).const_mul C
  refine (hT.pos ?_ ?_) (max_lt ?_ hd2)
  · exact (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun i => atkinsonPrefixGramMax_nonneg ..)
  · apply ofSeq_le_ofSeq.mpr
    filter_upwards [ht,hs,hq'.evt,X.height.evt,N_pos.mp hm.pos,hu.evt (by linarith) hη] with i ht hs hg hx hm hi
    exact hc _ _ _ _ hx hm hs.1 hs.2 ht.1 ht.2 (sub_ne_zero.mp (abs_pos.mp hg)) (lt_of_abs_lt hi)
  · nlinarith only [(lt_div_iff₀ (by positivity : 0 < |n+m|+1)).mp heq,
      mul_le_mul_of_nonneg_left (le_abs_self (n+m)) hep.le, hep]

lemma step_low (ht : Sz X (ofSeq t) 1) (hs : Sz X (ofSeq s) 1)
    (h : Low X (ofSeq t-ofSeq s) g) : Low X ⟪i ↦ step (t i) (s i)⟫ (g-1/2) := by
  rw [step_eq ht hs]
  have hk := Sz.std X (by positivity : 0 < 2*Real.pi)
  exact ((h.div hk.up hk.ne).div (ht.rt.sum hs.rt).up (ht.rt.sum hs.rt).ne).mono (by linarith)

def Fixed (f : ℕ → ℝ → ℝ) := ∀ x y, seq f x = seq f y

lemma sep_freq {t s : ℕ → ℝ → ℝ}
    (ht : ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq t x)) 1) (hs : ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq s x)) 1)
    (he : Fixed t ∧ Sep X W s g ∨ Fixed s ∧ Sep X W t g)
    (hq : ∀ x, x ∈ᵤ W → Sz X ⟪i ↦ step (t i (x i)) (s i (x i))⟫ (q-1/2)) :
    Sep X W (fun i x => freq (t i x) (s i x)) (q+g-1) := by
  intro x hx z hz hne
  let d (x : ℕ → ℝ) := ⟪i ↦ step (t i (x i)) (s i (x i))⟫
  have hd : Low X (d x-d z) (g-1/2) := by
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · have h := step_low (hs z hz) (hs x hx) (h2 z hz x hx (hne.mono fun _ h => Ne.symm h))
      change Low X (⟪i ↦ rootT (t i (x i))⟫-⟪i ↦ rootT (s i (x i))⟫ -
        (⟪i ↦ rootT (t i (z i))⟫-⟪i ↦ rootT (s i (z i))⟫)) _
      rw [show ⟪i ↦ rootT (t i (x i))⟫ = ⟪i ↦ rootT (t i (z i))⟫ from
        congrArg (fun f => ⟪i ↦ rootT (f i)⟫) (h1 x z),sub_sub_sub_cancel_left]; exact h
    have h := step_low (ht x hx) (ht z hz) (h2 x hx z hz hne)
    change Low X (⟪i ↦ rootT (t i (x i))⟫-⟪i ↦ rootT (s i (x i))⟫ -
      (⟪i ↦ rootT (t i (z i))⟫-⟪i ↦ rootT (s i (z i))⟫)) _
    rw [show ⟪i ↦ rootT (s i (x i))⟫ = ⟪i ↦ rootT (s i (z i))⟫ from
      congrArg (fun f => ⟪i ↦ rootT (f i)⟫) (h1 x z),sub_sub_sub_cancel_right]; exact h
  change Low X (d x^2-d z^2) _
  rw [sq_sub_sq]; exact (((hq x hx).sum (hq z hz)).lo.mul hd).mono (by linarith)

lemma exclude_peak {t s : ℕ → ℝ → ℝ} (pr : Profile D g) (hm : Sz X (N M) m) (hm' : m ≤ 1-2*g)
    (ht : ∀ x, x ∈ᵤ W → Box X (seq t x)) (hs : ∀ x, x ∈ᵤ W → Box X (seq s x))
    (he : Fixed t ∧ Sep X W s g ∨ Fixed s ∧ Sep X W t g)
    (hq : ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq t x)-ofSeq (seq s x)) q) (hL : q ≤ 1-g+D)
    (hw : Ord X (num W) r) (hn : n = q-(1+m)/2) (hr : 1-2*g ≤ r+(n+m)/2)
    (hh : g ≤ (n+m)/2) (hb : g ≤ (2*n+4*m)/7)
    (hl : ∀ x, x ∈ᵤ W → Low X ⟪i ↦ peak (M i) (t i (x i)) (s i (x i))⟫ g) : False := by
  obtain ⟨hp,hy,hA⟩ := pr.admit hm' hn hL hr hh hb
  have hstep (x) (hx : x ∈ᵤ W) : Sz X ⟪i ↦ step (t i (x i)) (s i (x i))⟫ (q-1/2) := by
    refine ⟨step_size (ht x hx).size (hs x hx).size (hq x hx).toOrd,?_⟩
    exact (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr (((hs x hx).size.evt.and (hq x hx).evt).mono
      fun _ h => step_pos h.1 (sub_pos.mp h.2))
  refine exclude (y := 1/n) (t := t) (s := s) hA (hw.raise hp) ((hm.raise hp).eq (by field_simp;ring)) ?_ ?_ ?_ ?_
  · exact fun x hx => ⟨hA.1,hy,(ht x hx).size.raise hp,(hs x hx).size.raise hp,
      ((hstep x hx).raise hp).eq (by field_simp;linarith)⟩
  · intro x _ z _; exact he.imp (fun h => h.1 x z) (fun h => h.1 x z)
  · intro x hx z hz hne
    exact ((sep_freq (fun x h => (ht x h).size) (fun x h => (hs x h).size) he hstep x hx z hz hne).raise hp).mono
      (by field_simp;linarith)
  · exact fun x hx => ((hl x hx).raise hp).mono (by linarith)

end Averaged
