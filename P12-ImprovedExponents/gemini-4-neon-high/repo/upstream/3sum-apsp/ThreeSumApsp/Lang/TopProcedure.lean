module

public import ThreeSumApsp.Lang.RowMajor
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Lang.Tasks
public import ThreeSumApsp.Lang.ToMachine
public import ThreeSumApsp.Machine.Realized
public import ThreeSumApsp.Util.Flag

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

variable {lim : Limits} {P : Program} {d : ℕ}

def powStmt : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => powStmt κ ;; .set 2 (v 2 *' v 1)

def topBody (κ p : ℕ) (args : List Expr) (dec : Bool) : Stmt :=
  .set 1 (M (k 0)) ;;
  Stmt.iteNe (v 1) (k 0)
    (.set 2 (k 1) ;; powStmt κ ;; .set 3 (v 1 *' v 1) ;; .call p args 0 ;;
      (if dec then .skip else .set 0 (k 1)))
    (.set 0 (k (if dec then 0 else 1)))

private theorem pow_spec {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (μ : ℕ → ℤ) : ∀ κ : ℕ, ((n ^ κ : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d (powStmt κ) ⟨frame [a, n, 1], μ⟩ (4 * κ) (· = ⟨frame [a, n, ((n ^ κ : ℕ) : ℤ)], μ⟩)
  | 0, _ => Ends.skip (by simp)
  | κ + 1, hw => by
    have hle : ((n ^ κ : ℕ) : ℤ) ≤ ((n ^ (κ + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hn (by omega)
    have hval : ((n ^ κ : ℕ) : ℤ) * n = ((n ^ (κ + 1) : ℕ) : ℤ) := by push_cast; ring
    refine Ends.next (4 * κ) ((pow_spec hn a μ κ (hle.trans hw)).mono le_rfl ?_)
    rintro _ rfl
    exact Ends.setTo ((n ^ (κ + 1) : ℕ) : ℤ) rfl ⟨by light_norm; change |((n ^ κ : ℕ) : ℤ) * n| ≤ _; rw [hval, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw, hval⟩

theorem safe_fourAddresses {c : ℕ} (hc : c ≤ 4) {n : ℕ} {lim : Limits} {σ : State}
    (h3 : σ.loc 3 = ((n * n : ℕ) : ℤ)) (hw : ((8 * (n * n + 1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ e ∈ [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k c *' v 3], e.Safe lim σ := by
  have hnn : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have hcn : (c : ℤ) * ((n : ℤ) * n) ≤ 4 * ((n : ℤ) * n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnn
  have hcn0 : (0 : ℤ) ≤ (c : ℤ) * ((n : ℤ) * n) := by positivity
  have hc' : (c : ℤ) ≤ 4 := by exact_mod_cast hc
  push_cast at hw h3
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Expr.Safe, Expr.val, Op.eval, h3, true_and, Nat.cast_ofNat, Nat.cast_one, abs_le]
  omega

theorem verdictOf_flag (p : Prop) : verdictOf true (ThreeSumApsp.flag p) = true ↔ p := by
  by_cases h : p <;> simp [verdictOf, ThreeSumApsp.flag, h]

structure Wrap (Q : EndStatement.Problem) (task : Task) (dec : Bool) where
  cst : ℕ := 8
  cst_pos : 1 ≤ cst := by omega
  args : List Expr
  inst : Bounded Q → task.Inst
  fr : Bounded Q → ℕ
  size_eq : ∀ x : Bounded Q, task.size (inst x) = x.n
  bound_eq : ∀ x : Bounded Q, task.bound (inst x) = x.U
  fr_pos : ∀ x : Bounded Q, 1 ≤ fr x
  fr_le : ∀ x : Bounded Q, fr x ≤ cst * (x.n * x.n + 1)
  vals : ∀ (x : Bounded Q) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → args.map (·.val σ) = task.args (inst x) ++ [(fr x : ℤ)]
  safe : ∀ (x : Bounded Q) (lim : Limits) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → ((cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word →
    ∀ e ∈ args, e.Safe lim σ
  zero : ∀ x : Bounded Q, x.n = 0 → ∀ out, (ofEnd Q).IsAnswer x (!dec) out
  pre : ∀ x : Bounded Q, 1 ≤ x.n → 1 ≤ x.U → task.Pre (inst x) (memOf ((ofEnd Q).input x)) (fr x)
  post : ∀ (x : Bounded Q) r μ', 1 ≤ x.n →
    task.Post (inst x) (memOf ((ofEnd Q).input x)) (fr x) r μ' →
    (ofEnd Q).IsAnswer x (verdictOf dec (if dec then r else 1)) fun i =>
      μ' (((ofEnd Q).input x).length + i)

namespace Wrap

variable {Q : EndStatement.Problem} {task : Task} {dec : Bool}

def bodySteps (w : Wrap Q task dec) (κ : ℕ) : ℕ := 4 * κ + (w.args.map Expr.cost).sum + 20
def extra (w : Wrap Q task dec) (κ : ℕ) : ℕ := w.bodySteps κ + 4

def limits (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) : Limits :=
  { word := ((need x.n x.U).word + (w.fr x + (need x.n x.U).cells) + w.cst * (x.n * x.n + 1) +
      x.U + x.n + 1 : ℕ)
    space := w.fr x + (need x.n x.U).cells
    depth := (need x.n x.U).depth + 2 }

theorem realized (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} (h : SolvedIn task T) : Realized Q T := by
  obtain ⟨P, p, Tn, need, ⟨s, k, hpoly⟩, hsol, hT⟩ := h
  intro κ
  set r := (κ + 1) * k + κ + 2
  have htop : ProgramSolves (ofEnd Q) (P ++ [topBody κ p w.args dec]) P.length dec
      (s + k + 5 + Nat.size w.cst) r (fun x => x.U = x.n ^ κ)
      fun x => max (T x.n x.U) 0 + w.extra κ := by
    intro x hU
    set lim := w.limits need x
    have hfr1 := w.fr_pos x
    have hcells : ((w.cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word := by simp only [lim, limits]; omega
    have hbound : ((x.U + 1 : ℕ) : ℤ) ≤ lim.word := by simp only [lim, limits]; omega
    have hsp : 1 ≤ lim.space := by simp only [lim, limits]; omega
    have hdp : 2 ≤ lim.depth := by simp only [lim, limits]; omega
    have hsok : (need x.n x.U).Ok lim (w.fr x) 2 := ⟨by simp only [lim, limits]; omega,
      by simp only [lim, limits]; omega, by simp only [lim, limits]; omega, by simp only [lim, limits]; omega⟩
    have hcell0 : (M (.const 0)).Gives lim ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ x.n :=
      ⟨by light_norm; exact ⟨by omega, le_rfl, by omega⟩, by simp [memOf]⟩
    have hsmall : Small (s + k + 5 + Nat.size w.cst) r [x.n] lim := by
      obtain ⟨hw, hc, hd⟩ := hpoly x.n x.U
      have hpos : 1 ≤ x.n + 1 := by omega
      have hUle : x.n ^ κ + 1 ≤ 2 * (x.n + 1) ^ κ := by
        have := Nat.pow_le_pow_left (by omega : x.n ≤ x.n + 1) κ
        have := Nat.one_le_pow κ (x.n + 1) hpos; omega
      have hneed : polyBound s k [x.n, x.U] ≤ 2 ^ (s + k) * (x.n + 1) ^ r := by
        rw [hU]; unfold polyBound
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc 2 ^ s * ((x.n + 1) * (x.n ^ κ + 1)) ^ k
            ≤ 2 ^ s * ((x.n + 1) * (2 * (x.n + 1) ^ κ)) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hUle) k)
          _ = 2 ^ (s + k) * (x.n + 1) ^ ((κ + 1) * k) := by
              rw [show (x.n + 1) * (2 * (x.n + 1) ^ κ) = 2 * (x.n + 1) ^ (κ + 1) by ring,
                mul_pow, ← pow_mul, pow_add]; ring
          _ ≤ 2 ^ (s + k) * (x.n + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))
      have hsq : x.n * x.n + 1 ≤ (x.n + 1) ^ r :=
        (by nlinarith : x.n * x.n + 1 ≤ (x.n + 1) ^ 2).trans (Nat.pow_le_pow_right hpos (by omega))
      have hbd : x.U ≤ (x.n + 1) ^ r :=
        hU ▸ (Nat.pow_le_pow_left (by omega) κ).trans (Nat.pow_le_pow_right hpos (by omega))
      have hsz : x.n + 1 ≤ (x.n + 1) ^ r := Nat.le_self_pow (by omega) _
      have hfr := w.fr_le x
      have hXZ : (x.n + 1) ^ r ≤ 2 ^ (s + k) * (x.n + 1) ^ r := Nat.le_mul_of_pos_left _ (by positivity)
      have hgoal : polyBound (s + k + 5 + Nat.size w.cst) r [x.n] =
          32 * (2 ^ Nat.size w.cst * (2 ^ (s + k) * (x.n + 1) ^ r)) := by
        unfold polyBound
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [pow_add 2 (s + k + 5) (Nat.size w.cst), pow_add 2 (s + k) 5]; ring
      generalize 2 ^ (s + k) * (x.n + 1) ^ r = Z at *
      generalize (x.n + 1) ^ r = X at *
      have hcst := Nat.mul_le_mul (Nat.lt_size_self w.cst).le (hsq.trans hXZ)
      have hZY : Z ≤ 2 ^ Nat.size w.cst * Z := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      generalize 2 ^ Nat.size w.cst * Z = Y at *
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lim, limits, hgoal] <;> omega
    have hinput : ∀ a ∈ (ofEnd Q).input x, |a| ≤ lim.word := fun a ha => by
      have : |a| ≤ ((x.n + x.U + 1 : ℕ) : ℤ) := by
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [abs_of_nonneg (by positivity)]; push_cast; omega
        · have := Bounded.abs_le ha; push_cast; omega
      exact this.trans (by simp only [lim, limits]; omega)
    let Ans : State → Prop := fun σ =>
      (ofEnd Q).IsAnswer x (verdictOf dec (σ.loc 0)) fun i => σ.mem (((ofEnd Q).input x).length + i)
    have hwrap : ∀ {tb : ℕ}, Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
        ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ tb Ans →
        Ends lim (P ++ [topBody κ p w.args dec]) 0 (mainStmt P.length)
          ⟨frame [0, 0, 0], memOf ((ofEnd Q).input x)⟩ (tb + 4) Ans :=
      fun hb => Ends.call _ (by simp) (by simp) (by simp only [lim, limits]; omega)
        (hb.mono le_rfl fun _ hσ => by simpa [Ans] using hσ) (by light_time)
    rcases Nat.eq_zero_or_pos x.n with hn | hn
    · have hb : Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
          ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ 9 Ans := by
        push_cast at hbound; unfold topBody
        refine Ends.setToThen (x.n : ℤ) ?_ hcell0
        refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [hn]) h)
        have ha := w.zero x hn
        cases dec <;> exact Ends.set (by simp; omega) (by light_time) (by simpa [Ans, verdictOf] using ha _)
      obtain ⟨σ', c, hrun, hc, hans⟩ := hwrap hb
      have hc' : (c : ℝ) ≤ w.extra κ := by exact_mod_cast hc.trans (by unfold extra bodySteps; omega)
      exact ⟨lim, σ', c, hrun, by linarith [le_max_right (T x.n x.U) 0], hinput, hsmall, hans⟩
    · have hb : Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
          ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ (Tn x.n x.U + w.bodySteps κ) Ans := by
        have hcst : x.n * x.n + 1 ≤ w.cst * (x.n * x.n + 1) := Nat.le_mul_of_pos_left _ w.cst_pos
        have hsquare : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hcells
        have hU1 : 1 ≤ x.U := hU ▸ Nat.one_le_pow _ _ hn
        push_cast at hbound hsquare; unfold topBody bodySteps
        refine Ends.setToThen (x.n : ℤ) ?_ hcell0
        refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
        light_set 1
        refine Ends.next (4 * κ) ((pow_spec hn 0 _ κ (by rw [← hU]; omega)).mono le_rfl ?_)
        rintro _ rfl; rw [← hU]
        light_set (x.n * x.n : ℕ)
        refine Ends.callToThen (hsol.meets _ (w.inst x) (w.fr x) (w.pre x hn hU1)
          (by rw [w.size_eq, w.bound_eq]; exact hsok)) ?_
          ⟨w.safe x lim _ rfl rfl rfl hcells, w.vals x _ rfl rfl rfl⟩ (by omega)
          (by rw [w.size_eq, w.bound_eq]; light_time)
        intro r' μ' hpost
        rw [w.size_eq, w.bound_eq]
        have ha := w.post x r' μ' hn hpost
        cases dec
        · exact Ends.set (by light_norm; omega) (by light_time) (by simpa [Ans] using ha)
        · exact Ends.skip (by simpa [Ans] using ha)
      obtain ⟨σ', c, hrun, hc, hans⟩ := hwrap hb
      have hc' : (c : ℝ) ≤ (Tn x.n x.U : ℝ) + w.extra κ := by exact_mod_cast hc.trans (by unfold extra; omega)
      have hTn := hT x.n x.U x.U hn (hU ▸ Nat.one_le_pow _ _ hn) le_rfl
      exact ⟨lim, σ', c, hrun, by linarith [le_max_left (T x.n x.U) 0], hinput, hsmall, hans⟩
  refine ⟨_, _, (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) * (w.extra κ + 1), by positivity,
    (solves_of_programSolves htop (r := 1) fun _ => by simp).mono le_rfl (fun _ hx => hx) fun x _ => ?_⟩
  have hT0 : (0 : ℝ) ≤ max (T x.n x.U) 0 := le_max_right _ _
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ (w.extra κ : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) hT0]

end Wrap

end Light
