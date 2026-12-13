module

public import OAI.LinearAlgebra.MatrixMultiplication.Model
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Character.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

public section

@[expose] section

namespace OAI.MatrixMultiplication.Arithmetic

noncomputable section

open scoped BigOperators
open AuxiliarySeparation Finset Real

variable {F : Type*} [Ring F]

private theorem Program.append_subst {Input Mid : Type*} {r : ℕ}
    (p : Program F Input r) (wire : Mid → Option (Input ⊕ Fin r)) {s : ℕ} (q : Program F Mid s) :
    ∃ (k : ℕ) (p' : Program F Input k) (emb : Fin r → Fin k) (out : Fin s → Fin k),
      p'.cost ≤ p.cost + q.cost ∧
      ∀ inp, (∀ i, p'.eval inp (emb i) = p.eval inp i) ∧
        ∀ j, p'.eval inp (out j) = q.eval (fun m => (wire m).elim 0 (Sum.elim inp (p.eval inp))) j := by
  let ew (inp : Input → F) (m : Mid) : F := (wire m).elim 0 (Sum.elim inp (p.eval inp))
  induction q with
  | nil => exact ⟨r, p, id, Fin.elim0, le_rfl, fun _ => ⟨fun _ => rfl, fun j => j.elim0⟩⟩
  | step q g ih =>
    obtain ⟨k, p', emb, out, hc, he⟩ := ih
    by_cases h : ∃ m i, g = .input m ∧ wire m = some (.inr i)
    · rcases h with ⟨m, i, rfl, hwm⟩
      exact ⟨k, p', emb, Fin.cases (emb i) out, by simp [Program.cost, Gate.cost, hc],
        fun inp => ⟨(he inp).1, Fin.cases (by simp [Program.eval, Gate.eval, hwm, (he inp).1]) (he inp).2⟩⟩
    · suffices ∃ g' : Gate F Input (Fin k), g'.cost ≤ g.cost ∧
          ∀ inp, g'.eval inp (p'.eval inp) = g.eval (ew inp) (q.eval (ew inp)) by
        obtain ⟨g', hg, hv⟩ := this
        exact ⟨k + 1, p'.step g', Fin.succ ∘ emb, Fin.cases 0 (Fin.succ ∘ out), by simp only [Program.cost]; omega,
          fun inp => ⟨fun i => (he inp).1 i, Fin.cases (by simp [Program.eval, hv, ew]) (fun j => (he inp).2 j)⟩⟩
      cases g with
      | input m =>
        rcases hwm : wire m with _ | a | i
        · exact ⟨.constant 0, by simp [Gate.cost], fun inp => by simp [Gate.eval, ew, hwm]⟩
        · exact ⟨.input a, by simp [Gate.cost], fun inp => by simp [Gate.eval, ew, hwm]⟩
        · exact (h ⟨m, i, rfl, hwm⟩).elim
      | constant z => exact ⟨.constant z, le_rfl, fun _ => rfl⟩
      | add i j => exact ⟨.add (out i) (out j), le_rfl, fun inp => by simp [Gate.eval, ew, (he inp).2]⟩
      | sub i j => exact ⟨.sub (out i) (out j), le_rfl, fun inp => by simp [Gate.eval, ew, (he inp).2]⟩
      | mul i j => exact ⟨.mul (out i) (out j), le_rfl, fun inp => by simp [Gate.eval, ew, (he inp).2]⟩

private theorem linearProg {Term : Type*} [Fintype Term] (a : Term → F) :
    ∃ (r : ℕ) (p : Program F Term r) (o : Unit → Fin r),
      p.cost ≤ 2 * Fintype.card Term ∧ ∀ inp (_ : Unit), p.eval inp (o ()) = ∑ t, a t * inp t := by
  suffices ∀ {n : ℕ} (w : Fin n → Term),
      ∃ (r : ℕ) (p : Program F Term r) (o : Fin r), p.cost ≤ 2 * n ∧ ∀ inp, p.eval inp o = ∑ i, a (w i) * inp (w i) by
    let e := (Fintype.equivFin Term).symm
    obtain ⟨r, p, o, hc, he⟩ := this e
    exact ⟨r, p, fun _ => o, hc, fun inp _ => (he inp).trans (e.sum_comp fun t => a t * inp t)⟩
  intro n; induction n with
  | zero => exact fun _ => ⟨1, .step .nil (.constant 0), 0, by simp [Program.cost, Gate.cost], fun _ => by simp [Program.eval, Gate.eval]⟩
  | succ n ih =>
    intro w; obtain ⟨r, p, o, hc, he⟩ := ih (w ∘ Fin.succ)
    let p₄ := (((p.step (.constant (a (w 0)))).step (.input (w 0))).step (.mul (0 : Fin (r + 1)).succ 0)).step (.add 0 o.succ.succ.succ)
    exact ⟨r + 4, p₄, 0, by simp only [p₄, Program.cost, Gate.cost]; omega, fun inp => by
      simp only [p₄, Program.eval, Gate.eval, Fin.cases_zero, Fin.cases_succ, he inp, Fin.sum_univ_succ, Function.comp_apply]⟩

private theorem appendFamily {Input Mid Out ι : Type*} [Fintype ι] {r c : ℕ}
    (p : Program F Input r) (val : ι → Out → (Mid → F) → F)
    (hq : ∀ i, ∃ (s : ℕ) (q : Program F Mid s) (out : Out → Fin s), q.cost ≤ c ∧ ∀ inp o, q.eval inp (out o) = val i o inp)
    (wire : ι → Mid → Input ⊕ Fin r) :
    ∃ (r' : ℕ) (p' : Program F Input r') (out' : ι → Out → Fin r'),
      p'.cost ≤ p.cost + Fintype.card ι * c ∧
      ∀ inp i o, p'.eval inp (out' i o) = val i o (fun m => Sum.elim inp (p.eval inp) (wire i m)) := by
  suffices ∀ {n : ℕ} (f : Fin n → ι),
      ∃ (r' : ℕ) (p' : Program F Input r') (emb : Fin r → Fin r') (out' : Fin n → Out → Fin r'),
        p'.cost ≤ p.cost + n * c ∧
        ∀ inp, (∀ k, p'.eval inp (emb k) = p.eval inp k) ∧
          ∀ i o, p'.eval inp (out' i o) = val (f i) o (fun m => Sum.elim inp (p.eval inp) (wire (f i) m)) by
    obtain ⟨r', p', _, out', hc, he⟩ := this (Fintype.equivFin ι).symm
    exact ⟨r', p', out' ∘ Fintype.equivFin ι, hc, fun inp i o => by simpa using (he inp).2 (Fintype.equivFin ι i) o⟩
  intro n; induction n with
  | zero => exact fun _ => ⟨r, p, id, Fin.elim0, by simp, fun _ => ⟨fun _ => rfl, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro f
    obtain ⟨r1, p1, emb1, out1, hc1, he1⟩ := ih (f ∘ Fin.succ)
    obtain ⟨s, q, out, hqc, hqe⟩ := hq (f 0)
    obtain ⟨r2, p2, emb2, out2, hs, hev⟩ := p1.append_subst (fun m => some ((wire (f 0) m).map id emb1)) q
    refine ⟨r2, p2, emb2 ∘ emb1, Fin.cases (out2 ∘ out) (fun i o => emb2 (out1 i o)),
      by rw [Nat.succ_mul]; omega,
      fun inp => ⟨fun k => ((hev inp).1 _).trans ((he1 inp).1 k),
        Fin.cases (fun o => ?_) (fun i o => ((hev inp).1 _).trans ((he1 inp).2 i o))⟩⟩
    change p2.eval inp (out2 (out o)) = _; rw [(hev inp).2, hqe]
    congr 1; funext m; cases wire (f 0) m <;> simp [(he1 inp).1]

private theorem int_rank_block_step {n r m : ℕ}
    (hRank : Tensor.RankAtMost (Tensor.matrixCoefficients (Fin n) (Fin n) (Fin n)) r)
    (P : MatrixAlgorithm F m m m) (hP : P.Correct) :
    ∃ Q : MatrixAlgorithm F (n * m) (n * m) (n * m), Q.Correct ∧
      Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  rcases hRank with ⟨a, b, c, h⟩
  let join : Fin n → Fin m → Fin (n * m) := fun i s => finProdFinEquiv (i, s)
  obtain ⟨r1, p1, out1, hc1, he1⟩ := appendFamily (Out := Unit)
    (Program.nil (F := F) (Input := MatrixInput (n * m) (n * m) (n * m)))
    (fun (o : Fin r × MatrixInput m m m) _ (inp : Fin n × Fin n → F) =>
      ∑ x, (match o.2 with | .inl _ => (a o.1 x : F) | .inr _ => (b o.1 x : F)) * inp x)
    (fun o => linearProg _)
    (fun o x => .inl (match o.2 with
      | .inl p => .inl (join x.1 p.1, join x.2 p.2)
      | .inr p => .inr (join x.1 p.1, join x.2 p.2)))
  obtain ⟨r2, p2, out2, hc2, he2⟩ := appendFamily (Out := Fin m × Fin m) p1
    (fun (_ : Fin r) o (inp : MatrixInput m m m → F) => ∑ t, inp (.inl (o.1, t)) * inp (.inr (t, o.2)))
    (fun _ => ⟨P.registers, P.program, fun o => P.output o.1 o.2, le_rfl, fun inp o => by
      have hi : matrixInputs (fun i j => inp (.inl (i, j))) (fun j k => inp (.inr (j, k))) = inp :=
        funext fun x => by cases x <;> rfl
      change P.program.eval inp (P.output o.1 o.2) = _
      rw [← hi]; exact congrFun (congrFun (hP _ _) o.1) o.2⟩)
    (fun q x => .inr (out1 (q, x) ()))
  obtain ⟨r3, p3, out3, hc3, he3⟩ := appendFamily (Out := Unit) p2
    (fun (o : Fin (n * m) × Fin (n * m)) _ (inp : Fin r → F) =>
      ∑ q, (c q ((finProdFinEquiv.symm o.2).1, (finProdFinEquiv.symm o.1).1) : F) * inp q)
    (fun o => linearProg _)
    (fun o q => .inr (out2 q ((finProdFinEquiv.symm o.1).2, (finProdFinEquiv.symm o.2).2)))
  refine ⟨⟨r3, p3, fun i k => out3 (i, k) ()⟩, fun A B => funext fun o1 => funext fun o2 => ?_, ?_⟩
  · change p3.eval (matrixInputs A B) (out3 (o1, o2) ()) = _
    rw [he3]
    obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective o1
    obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective o2
    simp only [Equiv.symm_apply_apply, Sum.elim_inr, he2, he1, Sum.elim_inl]
    let inp := matrixInputs A B
    change (∑ q, (c q (k, i) : F) * ∑ t, (∑ x, (a q x : F) * inp (.inl (join x.1 s, join x.2 t))) *
      (∑ y, (b q y : F) * inp (.inr (join y.1 t, join y.2 u)))) = _
    rw [sum_congr rfl fun q _ => mul_sum _ _ _, sum_comm]
    have hbilin (L R : Fin n × Fin n → F) :
        (∑ q, (c q (k, i) : F) * ((∑ x, (a q x : F) * L x) * (∑ y, (b q y : F) * R y))) = ∑ j, L (i, j) * R (j, k) := by
      have hcent (u v w : ℤ) (x y : F) : (w : F) * ((u : F) * x * ((v : F) * y)) = ((u * v * w : ℤ) : F) * x * y := by
        rw [show u * v * w = w * u * v by ring]; simp only [Int.cast_mul, mul_assoc]
        rw [← mul_assoc x (v : F), ← Int.cast_comm v x, mul_assoc]
      simp only [sum_mul, mul_sum, hcent]
      rw [sum_comm]; simp_rw [sum_comm (s := univ (α := Fin r))]
      simp_rw [← sum_mul, ← Int.cast_sum, show ∀ x y, (∑ q, a q x * b q y * c q (k, i)) =
        Tensor.matrixCoefficients (Fin n) (Fin n) (Fin n) x y (k, i) from
          fun x y => (congrFun (congrFun (congrFun h x) y) (k, i)).symm]
      simp [Tensor.matrixCoefficients, Fintype.sum_prod_type, ite_and, ite_mul]
    calc _ = ∑ j, ∑ t, inp (.inl (join i s, join j t)) * inp (.inr (join j t, join k u)) :=
          (sum_congr rfl fun t _ => hbilin _ _).trans sum_comm
      _ = (A * B) (join i s) (join k u) :=
          (Fintype.sum_prod_type _).symm.trans (finProdFinEquiv.sum_comp fun j => A (join i s) j * B j (join k u))
  · simp only [MatrixAlgorithm.cost, Program.cost, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hc1 hc2 hc3 ⊢
    linarith [show r * (m * m + m * m) * (2 * (n * n)) + n * m * (n * m) * (2 * r) = 6 * r * n ^ 2 * m ^ 2 by ring]

private theorem exists_pad {n m : ℕ} (hnm : n ≤ m)
    (P : MatrixAlgorithm F m m m) (hP : P.Correct) :
    ∃ Q : MatrixAlgorithm F n n n, Q.Correct ∧ Q.cost ≤ P.cost := by
  let emb : Fin n → Fin m := Fin.castLE hnm
  let pick (p : Fin m × Fin m) : Option (Fin n × Fin n) :=
    if h : p.1.1 < n ∧ p.2.1 < n then some (⟨_, h.1⟩, ⟨_, h.2⟩) else none
  let wire : MatrixInput m m m → Option (MatrixInput n n n ⊕ Fin 0)
    | .inl p => (pick p).map (.inl ∘ .inl)
    | .inr p => (pick p).map (.inl ∘ .inr)
  obtain ⟨r, p, _, out, hs, hev⟩ := (Program.nil (F := F) (Input := MatrixInput n n n)).append_subst wire P.program
  refine ⟨⟨r, p, fun i k => out (P.output (emb i) (emb k))⟩,
    fun A B => funext fun i => funext fun k => ?_, by simpa [MatrixAlgorithm.cost, Program.cost] using hs⟩
  change p.eval (matrixInputs A B) (out (P.output (emb i) (emb k))) = _
  rw [(hev _).2]
  let pad (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin m) (Fin m) F := fun x y => (pick (x, y)).elim 0 fun q => M q.1 q.2
  have hinp : (fun x => (wire x).elim 0 (Sum.elim (matrixInputs A B) (Program.nil.eval (matrixInputs A B)))) =
      matrixInputs (pad A) (pad B) := by
    funext x; rcases x with p | p <;> cases h : pick p <;> simp [wire, pad, matrixInputs, h]
  rw [hinp]; refine (congrFun (congrFun (hP (pad A) (pad B)) (emb i)) (emb k)).trans ?_
  change (∑ j : Fin m, pad A (emb i) j * pad B j (emb k)) = ∑ j : Fin n, A i j * B j k
  rw [← sum_subset (subset_univ (univ.image emb)) fun j _ hj => by
    have h : ¬ j.1 < n := fun h' => hj (mem_image.mpr ⟨⟨j.1, h'⟩, mem_univ _, Fin.ext rfl⟩)
    simp [pad, pick, h], sum_image fun _ _ _ _ h => Fin.castLE_injective hnm h]
  exact sum_congr rfl fun j _ => by simp [pad, pick, emb, i.2, j.2, k.2]

theorem admissibleExponent_of_int_rank_bounds {τ : ℝ} (hτ : 2 ≤ τ)
    (hRank : ∀ ε : ℝ, 0 < ε → ∃ n r : ℕ, 2 ≤ n ∧
      Tensor.RankAtMost (Tensor.matrixCoefficients (Fin n) (Fin n) (Fin n)) r ∧
      (r : ℝ) ≤ (n : ℝ) ^ (τ + ε)) :
    AdmissibleExponent F τ := by
  intro ε hε
  obtain ⟨b, r, hb, hrank, hr⟩ := hRank (ε / 2) (half_pos hε)
  let K := 6 * r * b ^ 2
  let cost : ℕ → ℕ := Nat.rec 1 fun k c => r * c + K * (b ^ k) ^ 2
  have hpow : ∀ k, ∃ P : MatrixAlgorithm F (b ^ k) (b ^ k) (b ^ k), P.Correct ∧ P.cost ≤ cost k := fun k => by
    induction k with
    | zero =>
      refine ⟨⟨3, ((Program.nil.step (.input (.inl (0, 0)))).step (.input (.inr (0, 0)))).step (.mul 1 0),
        fun _ _ => 0⟩, fun A B => funext fun i => funext fun k => ?_, le_rfl⟩
      rw [Fin.eq_zero i, Fin.eq_zero k]
      change A 0 0 * B 0 0 = ∑ j : Fin 1, A 0 j * B j 0; simp; rfl
    | succ k ih =>
      obtain ⟨P, hP, hPc⟩ := ih; obtain ⟨Q, hQ, hQc⟩ := int_rank_block_step hrank P hP
      exact (pow_succ' b k).symm ▸ ⟨Q, hQ, hQc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left r hPc) _)⟩
  have hb1 : (1 : ℝ) < b := Nat.one_lt_cast.mpr (by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  set s := τ + ε; set q := (b : ℝ) ^ s
  have hrate : (r : ℝ) < q := hr.trans_lt (rpow_lt_rpow_of_exponent_lt hb1 (by linarith))
  have hquad : (b : ℝ) ^ (2 : ℕ) ≤ q := by rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le hb1.le (by dsimp [s]; linarith)
  have hgap : 0 < q - r := sub_pos.mpr hrate
  set C : ℝ := 1 + (K : ℝ) / (q - r)
  have hCbound (k : ℕ) : (Nat.cast (cost k) : ℝ) ≤ C * q ^ k := by
    induction k with
    | zero => dsimp [cost, C]; norm_num; positivity
    | succ k ih =>
      have hcoeff : (r : ℝ) * C + K ≤ C * q := by dsimp [C]; field_simp [hgap.ne']; nlinarith
      change ((r * cost k + K * (b ^ k) ^ 2 : ℕ) : ℝ) ≤ _
      push_cast; rw [← pow_mul, Nat.mul_comm k 2, pow_mul, pow_succ q k]
      nlinarith [pow_le_pow_left₀ (sq_nonneg (b : ℝ)) hquad k, pow_nonneg (by positivity : 0 ≤ q) k]
  refine ⟨C * q, by positivity, fun n hn => ?_⟩
  let k := Nat.log b n + 1
  have hnk : n ≤ b ^ k := (Nat.lt_pow_succ_log_self (by omega) n).le
  have hkn : b ^ k ≤ b * n := by rw [pow_succ']; exact Nat.mul_le_mul_left b (Nat.pow_log_le_self b (by omega))
  obtain ⟨P, hP, hPc⟩ := hpow k; obtain ⟨Q, hQ, hQP⟩ := exists_pad hnk P hP
  refine ⟨Q, hQ, ?_⟩
  calc (Q.cost : ℝ) ≤ (cost k : ℝ) := by exact_mod_cast hQP.trans hPc
    _ ≤ C * q ^ k := hCbound k
    _ = C * ((b ^ k : ℕ) : ℝ) ^ s := by rw [rpow_pow_comm hb0.le, Nat.cast_pow]
    _ ≤ C * ((b : ℝ) * n) ^ s := by gcongr; exact_mod_cast hkn
    _ = (C * q) * (n : ℝ) ^ s := by rw [mul_rpow hb0.le (Nat.cast_nonneg n)]; ring

private theorem Program.card_le_cost {Input : Type*} :
    ∀ {r : ℕ} (p : Program F Input r) (s : Finset (Fin r)),
      (∀ i ∈ s, (∀ z, ∃ inp, p.eval inp i ≠ z) ∧ (∀ a, ∃ inp, p.eval inp i ≠ inp a)) →
      s.card ≤ p.cost
  | 0, .nil, s, _ => by rw [eq_empty_of_isEmpty s]; simp
  | r + 1, .step p g, s, hs => by
    classical
    let t : Finset (Fin r) := univ.filter fun j => j.succ ∈ s
    have ht : t.card ≤ p.cost := p.card_le_cost t fun j hj => hs j.succ (mem_filter.mp hj).2
    have herase : (s.erase 0).card ≤ t.card := by
      rw [← card_image_of_injective t (Fin.succ_injective _)]
      exact card_le_card fun i hi => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp at hi
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hi).2⟩)
    by_cases h0 : (0 : Fin _) ∈ s
    · have hg : 1 ≤ g.cost := by
        cases g with
        | constant z => rcases (hs 0 h0).1 z with ⟨inp, h⟩; exact (h rfl).elim
        | input a => rcases (hs 0 h0).2 a with ⟨inp, h⟩; exact (h rfl).elim
        | add _ _ | sub _ _ | mul _ _ => exact le_rfl
      have := card_erase_add_one h0; simp only [Program.cost]; omega
    · rw [erase_eq_of_notMem h0] at herase; simp only [Program.cost]; omega

theorem admissibleExponent_two_le [Nontrivial F] {τ : ℝ} (hτ : AdmissibleExponent F τ) : 2 ≤ τ := by
  classical
  have hcost_ge {n : ℕ} (hn : 1 ≤ n) (P : MatrixAlgorithm F n n n) (hP : P.Correct) : n ^ 2 ≤ P.cost := by
    let j0 : Fin n := ⟨0, by omega⟩
    let eL (i : Fin n) : Matrix (Fin n) (Fin n) F := fun x y => if x = i ∧ y = j0 then 1 else 0
    let eR (k : Fin n) : Matrix (Fin n) (Fin n) F := fun y z => if z = k ∧ y = j0 then 1 else 0
    have heLR (i k x z : Fin n) : (eL i * eR k) x z = if (x, z) = (i, k) then 1 else 0 := by
      change ∑ y, eL i x y * eR k y z = _
      by_cases hi : x = i <;> by_cases hk : z = k <;> simp [eL, eR, hi, hk]
    let f : Fin n × Fin n → Fin P.registers := fun o => P.output o.1 o.2
    have hev (A B : Matrix (Fin n) (Fin n) F) (o : Fin n × Fin n) :
        P.program.eval (matrixInputs A B) (f o) = (A * B) o.1 o.2 := congrFun (congrFun (hP A B) o.1) o.2
    have hfinj : Function.Injective f := fun x y hxy => by
      have heq : (eL x.1 * eR x.2) x.1 x.2 = (eL x.1 * eR x.2) y.1 y.2 := by rw [← hev, ← hev, hxy]
      rw [heLR, heLR] at heq; by_contra hne; simp [Ne.symm hne] at heq
    have hcard := P.program.card_le_cost (univ.image f) fun r hr => by
      obtain ⟨o, _, rfl⟩ := mem_image.mp hr
      refine ⟨fun z => ?_, fun a => ?_⟩
      · by_cases hz : z = 0
        · exact ⟨matrixInputs (eL o.1) (eR o.2), by rw [hev, heLR, hz]; simp⟩
        · exact ⟨matrixInputs 0 0, by rw [hev]; simpa using Ne.symm hz⟩
      · cases a
        · exact ⟨matrixInputs (Matrix.of fun _ _ => 1) 0, by rw [hev]; simp [matrixInputs]⟩
        · exact ⟨matrixInputs 0 (Matrix.of fun _ _ => 1), by rw [hev]; simp [matrixInputs]⟩
    simpa [card_image_of_injective _ hfinj, pow_two, MatrixAlgorithm.cost] using hcard
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨C, _, hbound⟩ := hτ ε hε
  exact rpow_exponent_le_of_nat_bound (C := C) fun n hn => by
    obtain ⟨P, hP, hcost⟩ := hbound n hn
    rw [rpow_two]
    exact (by exact_mod_cast hcost_ge hn P hP : (n : ℝ) ^ 2 ≤ P.cost).trans hcost

end
end OAI.MatrixMultiplication.Arithmetic
