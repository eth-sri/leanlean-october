module
public import ImprovedExponents.Power.Accumulate

@[expose] public section
namespace ImprovedExponents.Power
open Light Finset ThreeSumApsp Batch
variable {lim : Limits} {P : Program} {s : Code} {o c k U p q w d i j : ℕ}
  {z : ℤ} {X Y : Data} {μ : Memory}

theorem digits {a i : ℕ} (hi : i < a^(k+1)) (ha : 0 < a) :
    ∃ g u, g < a ∧ u < a^k ∧ i = g*a^k+u := by
  rw [pow_succ'] at hi
  exact ⟨_,_,Nat.div_lt_of_lt_mul' hi,Nat.mod_lt i (Nat.pow_pos ha), (Nat.div_add_mod' i _).symm⟩

set_option maxHeartbeats 500000 in
theorem calculate (code : Reader P s c o) (ih : Correct lim P s o c k)
    (h : View lim s c (k+1) U p q w z X Y μ) (hr : Kids s c k w z.toNat X Y μ)
    (hd : d+2*k+1 ≤ lim.depth) (hi : i < s.a^(k+1)) (hj : j < s.a^(k+1)) :
    Meets lim P (o+4) d ((query s (k+1) p q w z).cell i j) μ (calcT s k z.toNat)
      (Reads (dot (s.d^(k+1)) X Y i j) μ) := by
  have hb := h.big
  obtain ⟨a,u,ha,hu,rfl⟩ := digits hi hb.apos
  obtain ⟨b,v,hb',hv,rfl⟩ := digits hj hb.apos
  have := hb.base
  have := hb.fit k
  have := hb.child_width k
  have := (hb.region (h.size.down (by omega))).1
  have hw : ↑(s.a*s.a^k:ℕ) ≤ lim.word := by rw [← pow_succ'];omega
  refine .of_body code.expand ?_
  unfold Lookup.expand calcT calcCharge Args.cell query
  light_call (power_meets code.power hb.apos (k := k) (by omega) (by omega)) with _ _ ⟨rfl,rfl⟩
  light_call (power_meets code.power (b := c) (k := k+1) (by omega) (by omega)
    (by change (V c k:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
  light_set 0
  light_set 0
  refine Ends.seq (s.a*6 + (s.a*6 + (s.r*100 + peak s (fun l => getT s k (z.toNat-s.deg l)))))
    2 ?_ (by light_time)
  refine run_cases ha hu (by simp) (by light_side) hw le_rfl ?_
  refine run_cases hb' hv (by simp) (by light_side) hw le_rfl ?_
  have hs := accumulate ih h hr hd ha hb' hu hv
  simp only [acc,query,Args.cell,Nat.cast_pow] at hs
  refine hs.mono le_rfl ?_
  rintro ⟨l,m⟩ e
  exact Ends.setLast (by simpa [Reads] using e)

set_option maxHeartbeats 500000 in
theorem lookup_correct (code : Reader P s c o) (k : ℕ) : Correct lim P s o c k := by
  induction k with
  | zero =>
    intro U p q w z X Y μ d i j h _ _ hi hj
    simp at hi hj
    subst i j
    have hx : μ p = X 0 0 := h.a
    have hy : μ q = Y 0 0 := h.b
    have he := h.big.dotBound h.x h.y (i := 0) (j := 0) (by simp) (by simp)
    have := h.big.base
    have hm := he.trans ((le_mul_of_one_le_right (by positivity)
      (show (1:ℤ) ≤ c by omega)).trans h.size.room)
    simp [dot,abs_le,-abs_mul] at hm
    have := h.size.sp
    have := h.xl
    have := h.yl
    have := h.room
    have := h.big.fit 0
    refine .of_body code.get ?_
    simp only [Lookup.get,Args.cell,query,getT,pow_zero,Nat.cast_zero,dot,sum_range_one]
    light_if e e : (0:ℤ) = 0
    · light_set (X 0 0 * Y 0 0) using hx,hy
      simp [Reads]
    · contradiction
  | succ k ih =>
    intro U p q w z X Y μ d i j h hr hd hi hj
    rw [Ready] at hr
    have := h.size.sp
    have := h.room
    have := h.big.fit (k+1)
    have := h.big.base
    refine .of_body code.get ?_
    unfold Lookup.get Args.cell query
    rw [getT]
    light_if e e : k+1 = 0
    · omega
    light_if ht ht : z < 1
    · have hz : z.toNat = 0 := by omega
      have hmul := Nat.mul_add_lt_mul hi hj
      have : (i:ℤ)*s.a^(k+1) = ↑(i*s.a^(k+1):ℕ) := by simp
      have read : μ (↑(w+(i*s.a^(k+1)+j):ℕ):ℤ).toNat = dot (s.d^(k+1)) X Y i j := by
        rw [Int.toNat_natCast];exact hr.1 hz _ hi _ hj
      push_cast at read
      light_set (dot (s.d^(k+1)) X Y i j) using read
      simp [Reads]
    · rw [if_neg (by omega : z.toNat ≠ 0)]
      light_call (calculate code ih h hr.2 (by omega) hi hj) using query,Args.cell,calcT with _ _ ⟨rfl,rfl⟩
      simp [Reads]
end ImprovedExponents.Power
