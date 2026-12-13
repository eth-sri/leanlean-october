module
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Lang.Lib.NextPair
public import ImprovedExponents.Power.Product

/-! Static loops and case splits for the finite alphabet of one fixed block.
These generate ordinary Light statements; neither the block coefficients nor
any combinatorial tables have to be computed by the machine. -/
@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp Finset

def each (body : ℕ → Stmt) : ℕ → Stmt
  | 0 => .skip
  | k+1 => each body k ;; body k

def casesOf (i : ℕ) (width : Expr) (f : ℕ → Stmt) : ℕ → Stmt
  | 0 => .skip
  | k+1 => .ite (v i <' Expr.const k *' width) (casesOf i width f k) (f k)

variable {lim : Limits} {P : Program} {d n T : ℕ} {f : ℕ → Stmt} {σ : State} {Q : State → Prop}

theorem run_each (I : ℕ → State → Prop) (t : ℕ → ℕ) (init : I 0 σ)
    (step : ∀ i < n, ∀ s, I i s → Ends lim P d (f i) s (t i) (I (i+1)))
    (done : ∀ s, I n s → Q s) (ht : ∑ i ∈ range n, t i ≤ T) : Ends lim P d (each f n) σ T Q := by
  suffices h : Ends lim P d (each f n) σ (∑ i ∈ range n, t i) (I n) from h.mono ht done
  clear ht done
  induction n with
  | zero => simpa [each] using Ends.skip (lim := lim) (P := P) (d := d) (T := 0) init
  | succ n ih =>
    rw [each,sum_range_succ]
    exact Ends.seq _ (t n) ((ih (fun i hi => step i (by omega))).mono le_rfl
      (step n (by omega))) le_rfl

theorem run_cases {i j u r} {width : Expr} (h : j < n) (hr : r < u)
    (hi : σ.loc i = ↑(j*u+r:ℕ)) (hu : width.Gives lim σ u)
    (hw : ↑(n*u:ℕ) ≤ lim.word) {t : ℕ} (ht : n*(width.cost+5)+t ≤ T)
    (run : Ends lim P d (f j) σ t Q) : Ends lim P d (casesOf i width f n) σ T Q := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    have hp : 0 < u := by omega
    have hd := Nat.le_mul_of_pos_right n hp
    rw [Nat.succ_mul] at hw
    rw [Nat.succ_mul] at ht
    obtain ⟨hs,hv⟩ := hu
    rw [casesOf]
    refine Ends.iteLast ?_ ?_ (by light_side [hs,hv]) (by light_time)
    · intro hlt
      simp [hi,hv] at hlt
      exact ih (by by_contra! he; have := Nat.mul_le_mul_right u he;omega) (by omega) (by light_time)
    · intro hge
      simp [hi,hv] at hge
      have : j = n := by
        by_contra! hne
        have := Nat.mul_add_lt_mul (show j < n by omega) hr
        omega
      subst j; exact run.mono (by light_time) (by simp)
end ImprovedExponents.Power
