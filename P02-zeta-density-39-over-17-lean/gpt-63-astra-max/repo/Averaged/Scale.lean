module
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith

/-!
# Power scales

To prove uniform bounds with an arbitrary power loss we argue by contradiction,
along a sequence of putative counterexamples. `X` is the sequence of heights.
`Up X x a` abbreviates `|x| ≤ X^{a+o(1)}`. Working along an ultrafilter
lets us pigeonhole and compare powers without subsequence bookkeeping.
All estimates concern ordinary finite sets and sums at each index.
-/
@[expose] public section
noncomputable section
open Filter Hyperreal
namespace Averaged
scoped notation "𝓤" => (hyperfilter ℕ : Filter ℕ)
scoped macro "⟪" i:ident " ↦ " t:term "⟫" : term => `(Hyperreal.ofSeq (fun $i => $t))

theorem seq_eq {f g : ℕ → ℝ} : ofSeq f = ofSeq g ↔ ∀ᶠ i in 𝓤, f i = g i := Germ.coe_eq

theorem seq_abs (x : ℕ → ℝ) : |ofSeq x| = ⟪i ↦ |x i|⟫ := by
  rcases le_total 0 (ofSeq x) with hx | hx
  · rw [abs_of_nonneg hx]
    exact seq_eq.mpr (((ofSeq_le_ofSeq (f := fun _ => 0) (g := x)).mp hx).mono fun i h => (abs_of_nonneg h).symm)
  · rw [abs_of_nonpos hx]
    exact seq_eq.mpr (((ofSeq_le_ofSeq (g := fun _ => 0) (f := x)).mp hx).mono fun i h => (abs_of_nonpos h).symm)

structure Scale where
  t : ℕ → ℝ
  top : Tendsto t 𝓤 atTop

def Scale.p (X : Scale) (a : ℝ) : ℝ* := ⟪i ↦ X.t i ^ a⟫

variable {X : Scale} {x y : ℝ*} {a b : ℝ}

lemma Scale.large (X : Scale) : ∀ᶠ i in 𝓤, 1 < X.t i := X.top.eventually_gt_atTop _
lemma Scale.pos (X : Scale) (a : ℝ) : 0 < X.p a :=
  (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr <| X.large.mono fun _ h => Real.rpow_pos_of_pos (by linarith) _

@[simp] lemma Scale.zero (X : Scale) : X.p 0 = 1 :=
  (seq_eq (g := fun _ => 1)).mpr (.of_forall fun _ => Real.rpow_zero _)

lemma Scale.plus (X : Scale) (a b : ℝ) : X.p (a+b) = X.p a * X.p b :=
  seq_eq.mpr <| X.large.mono fun _ h => Real.rpow_add (by linarith) _ _

lemma Scale.lt (X : Scale) (h : a < b) : X.p a < X.p b :=
  ofSeq_lt_ofSeq.mpr <| X.large.mono fun _ h' => Real.rpow_lt_rpow_of_exponent_lt h' h

lemma Scale.big (X : Scale) (h : 0 < a) (c : ℝ) : (c:ℝ*) < X.p a :=
  (ofSeq_lt_ofSeq (f := fun _ => c)).mpr <|
    ((tendsto_rpow_atTop h).comp X.top).eventually_gt_atTop _

def Up (X : Scale) (x : ℝ*) (a : ℝ) := ∀ ⦃b⦄, a < b → |x| ≤ X.p b

def Low (X : Scale) (x : ℝ*) (a : ℝ) := ∀ ⦃b⦄, b < a → X.p b ≤ |x|

structure Ord (X : Scale) (x : ℝ*) (a : ℝ) : Prop where
  up : Up X x a
  lo : Low X x a

lemma Up.mono (hx : Up X x a) (h : a ≤ b) : Up X x b := fun _ h' => hx (h.trans_lt h')
lemma Low.mono (hx : Low X x a) (h : b ≤ a) : Low X x b := fun _ h' => hx (h'.trans_le h)
lemma Up.trans (hx : Up X x a) (h : |y| ≤ |x|) : Up X y a := fun _ h' => h.trans (hx h')
lemma Up.le (hx : Up X x a) (h : |y| ≤ x) : Up X y a := hx.trans (h.trans (le_abs_self _))
lemma Up.pos (hx : Up X x a) (hy : 0 ≤ y) (h : y ≤ x) : Up X y a := hx.le (by rwa [abs_of_nonneg hy])
lemma Low.trans (hx : Low X x a) (h : |x| ≤ |y|) : Low X y a := fun _ h' => (hx h').trans h
lemma Low.ne (hx : Low X x a) : x ≠ 0 := abs_pos.mp <| (X.pos (a-1)).trans_le (hx (by linarith))
lemma Ord.ne (hx : Ord X x a) : x ≠ 0 := hx.lo.ne
lemma Ord.pos (hx : Ord X x a) (h : 0 ≤ x) : 0 < x := lt_of_le_of_ne h hx.ne.symm
lemma Up.lt (hx : Up X x a) (hy : Low X y b) (h : a < b) : |x| < |y| := by
  obtain ⟨r,ha,hb⟩ := exists_between h
  obtain ⟨s,hr,hs⟩ := exists_between hb
  exact (hx ha).trans_lt ((X.lt hr).trans_le (hy hs))
lemma Low.cmp (hx : Low X x a) (hy : Up X y b) (h : |x| ≤ |y|) : a ≤ b :=
  le_of_not_gt fun h' => (hy.lt hx h').not_ge h
lemma Low.le (hx : Low X x a) (hy : Up X x b) : a ≤ b := hx.cmp hy le_rfl
lemma Ord.unique (hx : Ord X x a) (hy : Ord X x b) : a = b :=
  le_antisymm (hx.lo.le hy.up) (hy.lo.le hx.up)
lemma Up.mul (hx : Up X x a) (hy : Up X y b) : Up X (x*y) (a+b) := by
  intro r hr
  rw [abs_mul, show r = (a+(r-(a+b))/2)+(b+(r-(a+b))/2) by ring, X.plus]
  exact mul_le_mul (hx (by linarith)) (hy (by linarith)) (abs_nonneg _) (X.pos _).le
lemma Low.mul (hx : Low X x a) (hy : Low X y b) : Low X (x*y) (a+b) := by
  intro r hr
  rw [abs_mul, show r = (a+(r-(a+b))/2)+(b+(r-(a+b))/2) by ring, X.plus]
  exact mul_le_mul (hx (by linarith)) (hy (by linarith)) (X.pos _).le (abs_nonneg _)
lemma Ord.mul (hx : Ord X x a) (hy : Ord X y b) : Ord X (x*y) (a+b) :=
  ⟨hx.up.mul hy.up,hx.lo.mul hy.lo⟩
lemma Up.div (hx : Up X x a) (hy : Low X y b) : Up X (x/y) (a-b) := by
  intro r hr
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hy.ne)]
  calc
    _ ≤ X.p (r + (a-r+b)/2) := hx (by linarith)
    _ ≤ _ := by rw [X.plus]; exact mul_le_mul_of_nonneg_left (hy (by linarith)) (X.pos _).le
lemma Low.div (hx : Low X x a) (hy : Up X y b) (hn : y ≠ 0) : Low X (x/y) (a-b) := by
  intro r hr
  rw [abs_div, le_div_iff₀ (abs_pos.mpr hn)]
  calc
    _ ≤ X.p (r+(a-r+b)/2) := by rw [X.plus]; exact mul_le_mul_of_nonneg_left (hy (by linarith)) (X.pos _).le
    _ ≤ _ := hx (by linarith)
lemma Ord.div (hx : Ord X x a) (hy : Ord X y b) : Ord X (x/y) (a-b) :=
  ⟨hx.up.div hy.lo,hx.lo.div hy.up hy.ne⟩
lemma Scale.const (X : Scale) (c : ℝ) : Up X (c:ℝ*) 0 := by
  intro r hr; rw [← coe_abs]; exact (X.big hr _).le
lemma Up.zero0 (X : Scale) (a : ℝ) : Up X 0 a := fun _ _ => by rw [abs_zero]; exact (X.pos _).le
lemma Ord.one (X : Scale) : Ord X 1 0 :=
  ⟨X.const 1,fun _ h => by rw [abs_one]; simpa using (X.lt h).le⟩
lemma Scale.k (X : Scale) {c : ℝ} (hc : c ≠ 0) : Ord X (c:ℝ*) 0 := by
  refine ⟨X.const c,?_⟩
  have h := (Ord.one X).lo
  rw [show (1:ℝ*) = (c:ℝ*)*(↑(c⁻¹):ℝ*) by exact_mod_cast (mul_inv_cancel₀ hc).symm] at h
  have he := h.div (X.const c⁻¹) (by exact_mod_cast inv_ne_zero hc)
  simpa [hc] using he
lemma Scale.order (X : Scale) (a : ℝ) : Ord X (X.p a) a := by
  constructor <;> intro b h <;> rw [abs_of_pos (X.pos _)] <;> exact (X.lt h).le

lemma Up.neg (hx : Up X x a) : Up X (-x) a := fun _ h => by rw [abs_neg]; exact hx h
lemma Up.abs (hx : Up X x a) : Up X |x| a := fun _ h => by rw [abs_abs]; exact hx h
lemma Ord.abs (hx : Ord X x a) : Ord X |x| a := ⟨hx.up.abs,fun _ h => by rw [abs_abs]; exact hx.lo h⟩
lemma Up.add (hx : Up X x a) (hy : Up X y a) : Up X (x+y) a := by
  have hm : Up X (max |x| |y|) a := fun _ h => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    exact max_le (hx h) (hy h)
  apply Up.le ((X.const 2).mul hm |>.mono (by simp : 0+a ≤ a))
  rw [coe_ofNat,two_mul]
  exact (abs_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
lemma Up.sub (hx : Up X x a) (hy : Up X y a) : Up X (x-y) a := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma Up.plus (hx : Up X x a) (hy : Up X y b) : Up X (x+y) (max a b) :=
  (hx.mono (le_max_left _ _)).add (hy.mono (le_max_right _ _))
lemma Up.minus (hx : Up X x a) (hy : Up X y b) : Up X (x-y) (max a b) :=
  (hx.mono (le_max_left _ _)).sub (hy.mono (le_max_right _ _))
lemma Ord.pow (hx : Ord X x a) (n : ℕ) : Ord X (x^n) (n*a) := by
  induction n with
  | zero => simpa using Ord.one X
  | succ n h => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact h.mul hx
lemma Up.pow (hx : Up X x a) (n : ℕ) : Up X (x^n) (n*a) := by
  induction n with
  | zero => simpa using (Ord.one X).up
  | succ n h => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact h.mul hx

lemma not_up {x : ℝ*} (h : ¬Up X x a) : ∃ b > a, Low X x b := by
  unfold Up at h
  push Not at h
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,fun _ h' => (X.lt h').le.trans h.le⟩

lemma Ord.exists_between (hl : Low X x a) (hu : Up X x b) :
    ∃ r : ℝ, a ≤ r ∧ r ≤ b ∧ Ord X x r := by
  let A := {d | X.p d ≤ |x|}
  have h : ∀ d ∈ A, d ≤ b := fun d hd =>
    le_of_not_gt fun h => by
      obtain ⟨y,h1,h2⟩ := _root_.exists_between h
      exact (X.lt h2).not_ge (hd.trans (hu h1))
  have hb : BddAbove A := ⟨b,h⟩
  have hn : A.Nonempty := ⟨a-1,hl (by linarith)⟩
  have ha : a ≤ sSup A := le_of_not_gt fun h => by
    obtain ⟨y,h1,h2⟩ := _root_.exists_between h
    exact h1.not_ge (le_csSup hb (hl h2))
  refine ⟨sSup A,ha,csSup_le hn h,?_,?_⟩
  · exact fun _ h => le_of_not_gt fun h' => h.not_ge (le_csSup hb h'.le)
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hn hy
    exact (X.lt hz').le.trans hz


lemma Up.dominated (hx : Up X x a) (h : |y| ≤ x) (ha : a ≤ b) : Up X y b := (hx.le h).mono ha
lemma Up.under (hx : Up X x a) (hy : Ord X y b) (h : a < b) (hp : 0 ≤ y) : |x| < y :=
  (hx.lt hy.lo h).trans_eq (abs_of_nonneg hp)
lemma Ord.neg (hx : Ord X x a) : Ord X (-x) a := ⟨hx.up.neg,fun _ h => by rw [abs_neg]; exact hx.lo h⟩
lemma Ord.add (hx : Ord X x a) (hy : Up X y b) (h : b < a) : Ord X (x+y) a := by
  refine ⟨hx.up.add (hy.mono h.le), fun c hc => ?_⟩
  by_contra! hh
  have h' : Up X (x+y) c := fun _ h' => hh.le.trans (X.lt h').le
  have := h'.minus hy
  rw [add_sub_cancel_right] at this
  exact (max_lt hc h).not_ge (hx.lo.le this)
lemma Ord.sub (hx : Ord X x a) (hy : Up X y b) (h : b < a) : Ord X (x-y) a := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg h
lemma Up.log {f : ℕ → ℝ} (hf : Up X (ofSeq f) a) (h : 1 ≤ ofSeq f) : Up X ⟪i ↦ Real.log (f i)⟫ 0 := by
  intro r hr
  rw [seq_abs]
  apply ofSeq_le_ofSeq.mpr
  let b := max 1 (a+1)
  have hb : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb1 : 1 ≤ b := le_max_left _ _
  filter_upwards [X.large, (ofSeq_le_ofSeq (f := fun _ => 1) (g := f)).mp h,
    ofSeq_le_ofSeq.mp ((le_abs_self _).trans (hf hb)),
    X.top.eventually ((isLittleO_log_rpow_atTop hr).bound (show 0 < 1/b by positivity))]
    with i ht h1 h2 h3
  have hp : 0 < X.t i := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht.le),Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp r)] at h3
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  refine (Real.log_le_log (by linarith : 0 < f i) h2).trans ?_
  rw [Real.log_rpow hp]
  exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans_eq (by field_simp)

end Averaged
