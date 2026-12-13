module
public import ImprovedExponents.Power.Evaluate

@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp Finset LinCell

variable {lim : Limits} {P : Program} {σ : State} {s : Code} {c p d k i j l U : ℕ}
  {X : Data} {μ : Memory} {b : Bool}

private theorem collect {n : ℕ} {f : ℕ → Expr} {z : ℕ → ℤ} (a : ℕ → ℤ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i ∈ range n, a i ≤ lim.word)
    (h : ∀ i < n, a i ≤ lim.word → (f i).Gives lim σ (z i) ∧ |z i| ≤ a i) :
    (addAll f n).Gives lim σ (∑ i ∈ range n, z i) ∧ |∑ i ∈ range n, z i| ≤ ∑ i ∈ range n, a i := by
  have hx i (hi : i ∈ range n) := h i (mem_range.mp hi)
    ((single_le_sum (f := a) (fun j _ => ha j) hi).trans hs)
  have hh := sum_le_sum (s := range n) fun i hi => (hx i hi).2
  exact ⟨addGives (hh.trans hs) (fun i hi => (hx i (mem_range.mpr hi)).1),
    (abs_sum_le_sum_abs ..).trans hh⟩

private theorem scale_get (z v : ℤ) (hu : 0 < U) (hw : |z| *U ≤ lim.word) {e : Expr}
    (he : e.Gives lim σ v) (hv : |v| ≤ U) :
    (scaled z e).Gives lim σ (z*v) ∧ |z*v| ≤ |z| *U := by
  have h : |z*v| ≤ |z| *U := by rw [abs_mul];gcongr
  have := le_mul_of_one_le_right (abs_nonneg z) (show (1:ℤ) ≤ U by omega)
  have hle := abs_le.mp (this.trans hw)
  have hz : (z.toNat:ℤ) - (-z).toNat = z := by omega
  exact ⟨by simp only [scaled,Expr.Gives,Expr.Safe,he.1,Expr.val,Op.eval,he.2,hz,and_true,true_and];omega,h⟩

theorem evaluate (h : Big s c) (r : Space lim c (k+1) U)
    (hp : p+s.a^(k+1)*s.d^(k+1) ≤ lim.space) (ha : ArrayAt X μ p (s.a^(k+1)) (s.d^(k+1)))
    (hx : Bounded s (k+1) U X) (hl : l < s.r) (hi : i < s.a^k) (hj : j < s.d^k) :
    (eval s b l).Gives lim ⟨frame ((linArgs s b l k p).cell i j),μ⟩ (s.child b k l X i j) := by
  have hc := (mul_le_mul_of_nonneg_right (h.coef b l hl) (Nat.cast_nonneg U)).trans (h.region r).2
  simp only [sum_mul] at hc
  refine (collect (fun g => ∑ q ∈ range s.d, |s.coef b l g q| *U) (by intros; positivity)
    hc fun g hg hv => collect (fun q => |s.coef b l g q| *U) (by intros;positivity)
      hv fun q hq hs => scale_get _ _ r.up hs (entry_get h r hp ha l b hi hj hg hq) ?_).1
  exact hx _ (by rw [pow_succ'];exact Nat.mul_add_lt_mul hg hi)
    _ (by rw [pow_succ'];exact Nat.mul_add_lt_mul hq hj)

def linTime (s : Code) := s.r*6+s.a*(s.d*32+2)+10

theorem lin_cell {o} (code : P[o]? = some (LinCell.body s))
    (h : Big s c) (r : Space lim c (k+1) U)
    (hp : p+s.a^(k+1)*s.d^(k+1) ≤ lim.space) (ha : ArrayAt X μ p (s.a^(k+1)) (s.d^(k+1)))
    (hx : Bounded s (k+1) U X) (hl : l < s.r) (hi : i < s.a^k) (hj : j < s.d^k) :
    Meets lim P o d ((linArgs s b l k p).cell i j) μ (linTime s) (Reads (s.child b k l X i j) μ) := by
  have := (h.fit (k+1)).2.2.2.2
  have := h.base
  have := (h.region r).1
  refine .of_body code ?_
  unfold LinCell.body linTime
  cases b <;> refine Ends.iteLast ?_ ?_ <;> intro e
  · simp [linArgs,Args.cell] at e
  · refine run_cases hl (show 0 < 1 by decide) (by simp [linArgs,Args.cell]) (by light_side)
      (by simp;omega) (t := s.a*(s.d*32+2)+2) (by light_time) ?_
    exact Ends.setTo _ ⟨rfl,rfl⟩ (evaluate h r hp ha hx hl hi hj) (by have := eval_cost s false l;omega)
  · refine run_cases hl (show 0 < 1 by decide) (by simp [linArgs,Args.cell]) (by light_side)
      (by simp;omega) (t := s.a*(s.d*32+2)+2) (by light_time) ?_
    exact Ends.setTo _ ⟨rfl,rfl⟩ (evaluate h r hp ha hx hl hi hj) (by have := eval_cost s true l;omega)
  · simp [linArgs,Args.cell] at e
end ImprovedExponents.Power
