module
public import Averaged.Cells

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-- Positive quantity on a power scale. -/
structure Sz (X : Scale) (x : ℝ*) (a : ℝ) : Prop extends Ord X x a where
  pos : 0 < x

variable {X : Scale} {a b c d : ℝ} {x y z : ℝ*} {k : ℕ}
lemma Sz.mul (hx : Sz X x a) (hy : Sz X y b) : Sz X (x*y) (a+b) :=
  ⟨hx.toOrd.mul hy.toOrd, mul_pos hx.pos hy.pos⟩
lemma Sz.div (hx : Sz X x a) (hy : Sz X y b) : Sz X (x/y) (a-b) :=
  ⟨hx.toOrd.div hy.toOrd, div_pos hx.pos hy.pos⟩
lemma Sz.pow (hx : Sz X x a) (j : ℕ) : Sz X (x^j) (j*a) :=
  ⟨hx.toOrd.pow j, pow_pos hx.pos j⟩
lemma Sz.one (X : Scale) : Sz X 1 0 := ⟨Ord.one X,one_pos⟩
lemma Sz.std (X : Scale) {x : ℝ} (hx : 0 < x) : Sz X (x:ℝ*) 0 := ⟨X.k hx.ne',coe_pos.mpr hx⟩
lemma Sz.nat (X : Scale) {k : ℕ} (hk : 0 < k) : Sz X (k:ℝ*) 0 := by
  have h := Sz.std X (show 0 < (k:ℝ) by positivity)
  rw [← map_natCast (Hyperreal.coeRingHom) k]
  exact h
lemma Sz.scale (X : Scale) (a : ℝ) : Sz X (X.p a) a := ⟨X.order a,X.pos _⟩
lemma Ord.eq (h : Ord X x a) (e : a = b) : Ord X x b := e ▸ h
lemma Sz.eq (h : Sz X x a) (e : a = b) : Sz X x b := e ▸ h
lemma Low.pow (h : Low X x a) (k : ℕ) : Low X (x^k) (k*a) := by
  induction k with
  | zero => simpa using (Ord.one X).lo
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h
lemma Sz.root (hx : Sz X x 0) (hk : 0 < k) : ∃ u : ℝ*, Sz X u 0 ∧ u ^ k = x := by
  obtain ⟨f,rfl⟩ := ofSeq_surjective x
  let u := ⟪i ↦ f i ^ (1/(k:ℝ))⟫
  have h := (ofSeq_lt_ofSeq (f := fun _ => 0)).mp hx.pos
  have he : u^k = ofSeq f := seq_eq.mpr (h.mono fun i hi => by
    change (f i ^ (1/(k:ℝ)))^k = _
    rw [← Real.rpow_mul_natCast hi.le,one_div_mul_cancel (by positivity),Real.rpow_one])
  have hp : 0 < u := (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr <| h.mono fun _ hi => Real.rpow_pos_of_pos hi _
  refine ⟨u,⟨⟨?_,?_⟩,hp⟩,he⟩
  · intro r hr
    by_contra! hn
    have hlo : Low X u r := fun _ ht => ((X.lt ht).trans hn).le
    have h1 := hlo.pow k
    rw [he] at h1
    exact (h1.le hx.up).not_gt (by positivity)
  · intro r hr
    by_contra! hn
    have hu : Up X u r := fun _ ht => (hn.trans (X.lt ht)).le
    have := hu.pow k
    rw [he] at this
    exact (hx.lo.le this).not_gt (mul_neg_of_pos_of_neg (by positivity) hr)

lemma Sz.low_mul (hx : Sz X x a) (hy : Low X y b) : Low X (x*y) (a+b) := hx.lo.mul hy

lemma Ord.sub_symm (h : Ord X (x-y) a) : Ord X (y-x) a := by simpa using h.neg
lemma Up.mul_mono (hx : Up X x a) (hy : Up X y b) (h : a+b ≤ c) : Up X (x*y) c := (hx.mul hy).mono h
lemma Up.div_mono (hx : Up X x a) (hy : Low X y b) (h : a-b ≤ c) : Up X (x/y) c := (hx.div hy).mono h
lemma Up.const_mul (h : Up X x a) (r : ℝ) : Up X ((r:ℝ*)*x) a := by simpa using (X.const r).mul h
lemma Up.half (h : Up X x a) : Up X (x/2) a := by simpa using h.div (X.k (by norm_num : (2:ℝ) ≠ 0)).lo

/-- Inverse powers, and their first two Taylor coefficients. -/
def R (k : ℕ) (z x : ℝ*) := z / x ^ k
def D (k : ℕ) (z x : ℝ*) := -(k:ℝ*) * R (k+1) z x
def B (k : ℕ) (z x : ℝ*) := (k:ℝ*)*(k+1) * R (k+2) z x / 2

lemma Sz.R (hz : Sz X z a) (hx : Sz X x 1) (k : ℕ) : Sz X (Averaged.R k z x) (a-k) :=
  (hz.div (hx.pow k)).eq (by ring)
lemma Sz.D (hz : Sz X z a) (hx : Sz X x 1) (hk : 0 < k) : Ord X (Averaged.D k z x) (a-k-1) :=
  ((Sz.nat X hk).toOrd.neg.mul (hz.R hx (k+1)).toOrd).eq (by push_cast; ring)
lemma Sz.B (hz : Sz X z a) (hx : Sz X x 1) (hk : 0 < k) : Sz X (Averaged.B k z x) (a-k-2) := by
  have h := (((Sz.nat X hk).mul (Sz.nat X (Nat.succ_pos k))).mul
    (hz.R hx (k+2))).div (Sz.nat X (by decide : 0 < 2))
  push_cast at h
  exact h.eq (by ring)

lemma taylor3 (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (k : ℕ) :
    Up X (R k z y-R k z x-D k z x*(y-x)-B k z x*(y-x)^2) (a-k-3+3*b) := by
  induction k with
  | zero => simp [R,D,B,Up.zero0]
  | succ k ih =>
    let r := fun j => R j z y-R j z x-D j z x*(y-x)-B j z x*(y-x)^2
    have hr : r (k+1) = (r k - B (k+1) z x * (y-x)^3)/y := by
      have x0 := hx.ne
      have y0 := hy.ne
      unfold r B D R; push_cast; field_simp; ring
    rw [show R (k+1) z y-R (k+1) z x-D (k+1) z x*(y-x)-B (k+1) z x*(y-x)^2 = _ from hr]
    refine ((ih.sub (((hz.B hx (Nat.succ_pos k)).up.mul (h.pow 3)).mono ?_)).div hy.lo).mono ?_
    all_goals push_cast; linarith

lemma taylor2 (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (hb : b ≤ 1) (hk : 0 < k) :
    Up X (R k z y-R k z x-D k z x*(y-x)) (a-k-2+2*b) := by
  have h' := (taylor3 hz hx hy h k).mono (by linarith : a-k-3+3*b ≤ a-k-2+2*b)
  simpa using h'.add (((hz.B hx hk).up.mul (h.pow 2)).mono (by push_cast; linarith))

lemma diffR (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (hk : 0 < k) : Up X (R k z y - R k z x) (a-k-1+b) := by
  by_cases hb : b ≤ 1
  · have h' := (taylor2 hz hx hy h hb hk).mono (by linarith : a-k-2+2*b ≤ a-k-1+b)
    simpa using h'.add ((hz.D hx hk).up.mul h)
  exact ((hz.R hy k).up.sub (hz.R hx k).up).mono (by linarith)

lemma taylorD (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (hb : b ≤ 1) (hk : 0 < k) :
    Up X (D k z y-D k z x-2*B k z x*(y-x)) (a-k-3+2*b) := by
  have he : D k z y-D k z x-2*B k z x*(y-x) =
      -(k:ℝ*) * (R (k+1) z y-R (k+1) z x-D (k+1) z x*(y-x)) := by
    unfold D B; push_cast; ring
  rw [he]
  exact ((Sz.nat X hk).toOrd.neg.up.mul (taylor2 hz hx hy h hb (Nat.succ_pos k))).mono
    (by push_cast; linarith)

lemma trapezoid (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (hb : b ≤ 1) (hk : 0 < k) :
    Up X (R k z y-R k z x-(D k z x+D k z y)*(y-x)/2) (a-k-3+3*b) := by
  have ht := ((taylorD hz hx hy h hb hk).mul h).half.mono
    (by linarith : a-k-3+2*b+b ≤ a-k-3+3*b)
  convert (taylor3 hz hx hy h k).sub ht using 1; ring

lemma diffD (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (y-x) b) (hk : 0 < k) : Up X (D k z y - D k z x) (a-k-2+b) := by
  unfold D; rw [← mul_sub]
  exact ((Sz.nat X hk).toOrd.neg.up.mul (diffR hz hx hy h (Nat.succ_pos k))).mono
    (by push_cast; linarith)

private lemma monoR (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1) (hxy : x ≤ y)
    (h : Up X (R k z y - R k z x) b) (hk : 0 < k) : Up X (y-x) (b-(a-k-1)) := by
  have h0 := hx.pos
  have h1 := hy.pos
  have h2 := hz.pos
  have ht : R k z y*(y-x)/x ≤ R k z x - R k z y := by
    have hp : x^k*y ≤ y^k*x := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hxy j) (mul_nonneg h0.le h1.le)]
    unfold R
    field_simp
    nlinarith
  have he := (h.flip.pos (div_nonneg
    (mul_nonneg (hz.R hy k).pos.le (sub_nonneg.mpr hxy)) h0.le) ht).of_div hx.toOrd
  rw [mul_comm] at he
  exact (he.of_mul (hz.R hy k).lo).mono (by linarith)

lemma invR (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (R k z y - R k z x) b) (hk : 0 < k) : Up X (y-x) (b-(a-k-1)) := by
  rcases le_total x y with ht|ht
  · exact monoR hz hx hy ht h hk
  exact (monoR hz hy hx ht h.flip hk).flip
lemma invD (hz : Sz X z a) (hx : Sz X x 1) (hy : Sz X y 1)
    (h : Up X (D k z y - D k z x) b) (hk : 0 < k) : Up X (y-x) (b-(a-k-2)) := by
  unfold D at h
  rw [← mul_sub,mul_comm] at h
  exact (invR hz hx hy (h.of_mul (Sz.nat X hk).toOrd.neg.lo) (Nat.succ_pos k)).mono (by push_cast; linarith)

lemma Sz.bend (hz : Sz X z a) (hx : Sz X x 1) (hk : 0 < k) : Sz X (2*Averaged.B k z x) (a-k-2) := by
  simpa using (Sz.std X (show (0:ℝ) < 2 by norm_num)).mul (hz.B hx hk)

end Averaged
