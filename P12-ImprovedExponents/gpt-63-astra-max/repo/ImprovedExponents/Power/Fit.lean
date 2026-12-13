module
public import ImprovedExponents.Power.Scale

@[expose] public section
namespace ImprovedExponents.Power
open ThreeSumApsp Finset Filter

/-- A certificate for repeating a block on inputs of width `n^k`.
The query rate is `q`, the preprocessing rate (per matrix cell) is `q/S`. -/
structure Fit (s : Code) (n S q : ℕ) extends Code.Sound s where
  Npos : 1 < n
  Spos : 0 < S
  qpos : 0 < q
  small : s.a ≤ n
  large : n ≤ s.a*q
  E : ℝ
  B : ℝ
  x : ℝ
  y : ℝ
  xp : 0 < x
  xs : x ≤ 1
  yb : 1 ≤ y
  input : (s.a:ℝ)*s.d ≤ E
  rank : (s.r:ℝ) ≤ E
  square : (s.a:ℝ)^2 ≤ B
  cutoff : y^s.m ≤ B
  prep : ∑ i ∈ range s.r, y^s.deg i ≤ B
  atLeast : 1 ≤ q * x^s.t
  find : ∀ i j, ∑ l ∈ s.terms i j, x^s.deg l ≤ q * x^s.t
  enc : E*S ≤ s.a*n*(q:ℝ)
  tile : B*S ≤ (s.a:ℝ)^2*q*y^s.t

variable {l m t n w q : ℕ} {x : ℝ}

theorem base_size (hm : m ≤ l) :
    ((bandSize l m:ℝ)^2 ≤ M l m) ∧ ((M l m:ℝ) ≤ 4*(bandSize l m:ℝ)^2) := by
  have h : K0 l m * K0 l m ≤ K l m := Nat.sqrt_le _
  have h' : K l m < (K0 l m + 1)^2 := Nat.lt_succ_sqrt' _
  have := K0_pos hm
  unfold M bandSize
  exact_mod_cast show (K0 l m*N0 l m)^2 ≤ K l m *N0 l m^2 ∧
      K l m *N0 l m^2 ≤ 4*(K0 l m*N0 l m)^2 by
    have : K l m ≤ 4*(K0 l m)^2 := by nlinarith
    constructor <;> linarith only [Nat.mul_le_mul_right (N0 l m^2) h,Nat.mul_le_mul_right (N0 l m^2) this]

theorem budget_fit (h : Budget l m t n w q x) (hn : 1 < n) (hw : 0 < w) (hq : 0 < q) :
    ∃ s : Code, s.d = D m ∧ Nonempty (Fit s n w q) := by
  have ht := h.tall
  have hc := h.cut
  have hm : m ≤ l := by omega
  obtain ⟨b⟩ := layout hm
  have h0 := point_ge (m := m) (l := l) (by omega) ht
  have h1 := point_ge (m := m-t) (l := l) (by omega) (by omega)
  let y := point l (m-t)
  have hy : 1 ≤ y := h1
  have hD : 0 < M l m := Nat.mul_pos (Nat.choose_pos hm) (Nat.pow_pos (N0_pos ..))
  have ha := bandSize_pos hm
  have hF := at_point (m := m) (l := l) (by omega) (by omega)
  have hh : F l m y = ratio l (m-t)*y^t := by
    rw [← at_point (by omega) (by omega)]
    change _ = F l (m-t) y*y^t
    rw [F,F,show l-(m-t) = l-m+t by omega,pow_add];field_simp
  have hA := (base_size hm).1
  have hA' := ratio_le hm
  have hi := M_le hm (lt_of_lt_of_le zero_lt_one h0)
  rw [hF] at hi
  have hb := hA.trans hi
  have hg : ratio l m ≤ (bandSize l m:ℝ)^2 * (4*((l:ℝ)+1)) := by
    linarith only [hA',mul_le_mul_of_nonneg_left (base_size hm).2 (by positivity : (0:ℝ) ≤ l+1)]
  have hdt : (D m) ≤ bandSize l m := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (K0_pos hm))
    calc 4^m ≤ (3^2)^m := by gcongr;decide
         _ ≤ 3^(l-m) := by rw [← pow_mul];gcongr <;> omega
  refine ⟨fromLayout b t,rfl,⟨sound b t,hn,hw,hq,?_,?_,ratio l m,F l m y,x,y,
    h.xp,h.xs,hy,?_,?_,hA.trans (M_le hm (by positivity)),?_,mass b t (by positivity),
    (one_le_pow₀ (by linarith [h.xp] : 1 ≤ 1+9*x)).trans h.ask,
    fun i j => (query_mass b t h.xp i j).trans_le h.ask,?_,?_⟩⟩
  · exact_mod_cast le_of_sq_le_sq (hb.trans h.size) (by positivity)
  · have hs : (n:ℝ)^2 ≤ ((bandSize l m:ℝ)*q)^2 := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 4*(l+1) by positivity)
      linarith only [h.scan,mul_le_mul_of_nonneg_right hg (sq_nonneg (q:ℝ))]
    exact_mod_cast le_of_sq_le_sq hs (by positivity)
  · change (bandSize l m:ℝ) * D m ≤ _
    rw [sq] at hb
    exact le_trans (by gcongr) hb
  · refine le_trans ?_ ((mass b t (lt_of_lt_of_le zero_lt_one h0)).trans_eq hF)
    simpa using sum_le_sum (s := range (fromLayout b t).r)
      (fun i _ => one_le_pow₀ h0 (n := (fromLayout b t).deg i))
  · change y^m ≤ _
    rw [F,le_div_iff₀ (by positivity),← pow_add,Nat.add_sub_of_le hm];gcongr;linarith
  · change _ ≤ (bandSize l m:ℝ) * n * q
    apply le_of_sq_le_sq _ (by positivity)
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 4*(l+1) by positivity)
    linarith only [mul_le_mul_of_nonneg_left h.enc (ratio_pos l m).le,
      mul_le_mul_of_nonneg_right hg (sq_nonneg ((n:ℝ)*q))]
  · change _ ≤ (bandSize l m:ℝ)^2 * q * y^t
    rw [hh,mul_right_comm (ratio ..)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 4*(l+1) by positivity)
    linarith only [h.tile,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg q)]
end ImprovedExponents.Power
