module

public import MIPStarRE.LDT.Test.MainTheorem.MainFormal
public import QPBT.Palomar.PauliCompleteness

/-!
# Low-degree soundness

The `k` answer polynomials are combined into one polynomial with `k` further variables in which it
is linear, so the upstream single-polynomial theorem applies to the dilated strategy with `m + k`
variables.  The coefficients of the combining variables recover the tuple.
-/

@[expose] public section

open scoped ComplexOrder Matrix Kronecker MatrixOrder BigOperators
open Finset Matrix MIPStarRE.LDT

namespace MIPStarRE.QPBT.Palomar

noncomputable section

section
section
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X] [Nonempty Y]

open Classical in
/-- Weight of the answer pairs violating a predicate. -/
def loss (w : A → B → ℝ) (r : A → B → Prop) : ℝ := ∑ a, ∑ b, if r a b then 0 else w a b

theorem loss_mono {w : A → B → ℝ} {r r' : A → B → Prop} (hw : ∀ a b, 0 ≤ w a b) (hr : ∀ a b, r' a b → r a b) :
    loss w r ≤ loss w r' :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => by grind

theorem loss_nonneg {w : A → B → ℝ} {r : A → B → Prop} (hw : ∀ a b, 0 ≤ w a b) : 0 ≤ loss w r :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by grind

omit [Nonempty X] in
theorem loss_expect (w : X → A → B → ℝ) (r : A → B → Prop) : loss (fun a b => 𝔼 x, w x a b) r = 𝔼 x, loss (w x) r := by
  simp only [loss, expect_sum_comm]
  congr! 4; split_ifs <;> simp

open Classical in
/-- Random coarse readouts detect a violated predicate up to the collision probability. -/
theorem recover (w : X → A → B → ℝ) (hw : ∀ x a b, 0 ≤ w x a b) (h1 : ∀ x, ∑ a, ∑ b, w x a b = 1)
    (r : X → A → B → Prop) (r' : X → Y → A → B → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x a b, ¬ r x a b → 𝔼 y, (if r' x y a b then 1 else 0 : ℝ) ≤ c) :
    𝔼 x, loss (w x) (r x) ≤ 𝔼 x, 𝔼 y, loss (w x) (r' x y) + c := by
  rw [← Fintype.expect_const (ι := X) c, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [← mul_one c, ← h1 x]
  simp only [loss, expect_sum_comm, mul_sum, ← sum_add_distrib]
  gcongr with a _ b
  split_ifs with hr
  · exact add_nonneg (expect_nonneg fun _ _ => by grind) (mul_nonneg hc (hw ..))
  · calc _ ≤ (1 - 𝔼 y, (if r' x y a b then 1 else 0 : ℝ) + c) * w x a b := le_mul_of_one_le_left (hw ..) (by linarith [h x a b hr])
      _ = _ := by
        rw [← Fintype.expect_const (ι := Y) (1 : ℝ), ← expect_sub_distrib, add_mul, expect_mul]
        exact congrArg (· + _) (expect_congr rfl fun y _ => by split_ifs <;> simp)
end
end

section
variable {Q A B O V W : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype A] [Fintype B] [Fintype O]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Joint outcome weights of two projective measurements. -/
def wt (φ : QuantumState (V × W)) (M : ProjMeas A V) (N : ProjMeas B W) (a : A) (b : B) : ℝ := ev φ (opTensor (M.outcome a) (N.outcome b))

theorem wt_nonneg (φ : QuantumState (V × W)) (M : ProjMeas A V) (N : ProjMeas B W) (a b) : 0 ≤ wt φ M N a b :=
  ev_nonneg_of_psd _ _ (opTensor_nonneg (M.outcome_pos a) (N.outcome_pos b))

theorem ev_sums (φ : QuantumState (V × W)) (M : A → Matrix V V ℂ) (N : B → Matrix W W ℂ) (s : Finset A) (t : Finset B) :
    ev φ (opTensor (∑ a ∈ s, M a) (∑ b ∈ t, N b)) = ∑ a ∈ s, ∑ b ∈ t, ev φ (opTensor (M a) (N b)) := by
  simp only [opTensor_sum_left_finset, opTensor_sum_right_finset, ev_finset_sum]
  exact sum_comm

theorem wt_sum (φ : QuantumState (V × W)) (M : ProjMeas A V) (N : ProjMeas B W) : ∑ a, ∑ b, wt φ M N a b = ev φ 1 := by
  simp only [wt, ← ev_sums, M.sum_eq_total, M.total_eq_one, N.sum_eq_total, N.total_eq_one]
  rw [opTensor, kronecker, one_kronecker_one]

omit [DecidableEq Q] in
/-- Upstream uniform averages. -/
theorem avg_eq [DecidableEq Q] (f : Q → ℝ) : avgOver (uniformDistribution Q) f = 𝔼 q, f q := by
  simp [avgOver, uniformDistribution, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

open Classical in
/-- Upstream consistency errors are average losses of equality tests. -/
theorem cons_loss (φ : QuantumState (V × W)) (F : Q → ProjMeas O V) (G : Q → ProjMeas O W) :
    bipartiteConsError φ (uniformDistribution Q) (fun q => (F q).toSubMeas) (fun q => (G q).toSubMeas) = 𝔼 q, loss (wt φ (F q) (G q)) Eq := by
  rw [bipartiteConsError, avg_eq]
  refine expect_congr rfl fun q _ => ?_
  have h : ev φ 1 - ∑ o, wt φ (F q) (G q) o o = loss (wt φ (F q) (G q)) Eq := by
    rw [← wt_sum φ (F q) (G q), loss, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [← (sum_ite_eq univ o (wt φ (F q) (G q) o)).trans (if_pos (mem_univ o)), ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [qBipartiteConsDefect, (F q).total_eq_one, (G q).total_eq_one, opTensor, kronecker, one_kronecker_one]
  exact (congrArg _ h).trans (max_eq_right (loss_nonneg (wt_nonneg φ _ _)))
end

section
section
variable {A B O V W : Type} [Fintype A] [Fintype B] [Fintype O] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Losses of a coarse-grained left measurement. -/
theorem loss_postL (φ : QuantumState (V × W)) (M : ProjMeas A V) (N : ProjMeas B W) (f : A → O) (r : O → B → Prop) :
    loss (wt φ (M.postprocess f) N) r = loss (wt φ M N) fun a => r (f a) := by
  classical
  have h o b : wt φ (M.postprocess f) N o b = ∑ a with f a = o, wt φ M N a b := by
    simp only [wt, ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_outcome, opTensor_sum_left_finset, ev_finset_sum]
  simp only [loss, h]
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with h1
  · exact (sum_eq_zero fun a ha => if_pos ((mem_filter.1 ha).2 ▸ h1)).symm
  · exact sum_congr rfl fun a ha => (if_neg ((mem_filter.1 ha).2 ▸ h1)).symm

/-- Losses of a coarse-grained right measurement. -/
theorem loss_postR (φ : QuantumState (V × W)) (M : ProjMeas A V) (N : ProjMeas B W) (g : B → O) (r : A → O → Prop) :
    loss (wt φ M (N.postprocess g)) r = loss (wt φ M N) fun a b => r a (g b) := by
  classical
  have h a o : wt φ M (N.postprocess g) a o = ∑ b with g b = o, wt φ M N a b := by
    simp only [wt, ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_outcome, opTensor_sum_right_finset, ev_finset_sum]
  simp only [loss, h]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun o _ => ?_
  split_ifs with h1
  · exact (sum_eq_zero fun b hb => if_pos ((mem_filter.1 hb).2 ▸ h1)).symm
  · exact sum_congr rfl fun b hb => (if_neg ((mem_filter.1 hb).2 ▸ h1)).symm

/-- The upstream state of a vector. -/
def qs (ψ : EuclideanSpace ℂ (V × W)) : QuantumState (V × W) :=
  ⟨pureDensity ψ, ((posSemidef_vecMulVec_self_star _).smul (Nat.cast_nonneg _)).nonneg⟩

theorem ev_qs (ψ : EuclideanSpace ℂ (V × W)) (X : Matrix (V × W) (V × W) ℂ) : ev (qs ψ) X = (inner ℂ ψ (toEuclideanLin X ψ)).re := by
  rcases isEmpty_or_nonempty (V × W) with h | h
  · simp [ev, Subsingleton.elim ψ 0, MIPStarRE.Quantum.normalizedTrace]
  · have : (Fintype.card (V × W) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [ev, qs, pureDensity, MIPStarRE.Quantum.normalizedTrace, smul_mul, trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ this,
      vecMulVec_mul, trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]; rfl
end
end

section
variable {A O T I J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Average of measurements over a uniform seed. -/
def avgP (M : T → POVM A I) : POVM A I where
  effect a := averageOperatorOverDistribution (uniformDistribution T) fun t => (M t).effect a
  pos a := Matrix.nonneg_iff_posSemidef.1 (averageOperatorOverDistribution_nonneg _ _ fun t => ((M t).pos a).nonneg)
  sum_eq_one := by
    rw [← averageOperatorOverDistribution_sum]
    simp only [(M _).sum_eq_one]
    exact averageOperatorOverDistribution_const_of_isProbability _ (uniformDistribution_isProbability _) _

/-- A projective dilation of the seed-averaged measurement. -/
def mA (M : T → POVM A I) : ProjMeas A (I ⊕ I × A) :=
  let D := (exists_dilation (avgP M)).choose
  { outcome a := D (Pi.single a 1)
    total := 1
    outcome_pos a := ((toPOVM D).pos a).nonneg
    sum_eq_total := (toPOVM D).sum_eq_one
    total_le_one := le_rfl
    total_eq_one := rfl
    proj a := (toPOVM_proj D a).1 }

theorem mA_comp (M : T → POVM A I) (a : A) : (inc I A)ᴴ * (mA M).outcome a * inc I A = (avgP M).effect a := by
  rw [inc_mul]; exact ((exists_dilation (avgP M)).choose_spec _).trans (by simp [Pi.single_apply])

theorem ev_comp {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (I × J)) (X : Matrix V I ℂ) (Y : Matrix W J ℂ) (M N) :
    ev (qs (kv X Y ψ)) (opTensor M N) = ev (qs ψ) (opTensor (Xᴴ * M * X) (Yᴴ * N * Y)) := by
  rw [ev_qs, ev_qs]
  change (inner ℂ _ (kv M N _)).re = (inner ℂ ψ (kv _ _ ψ)).re
  rw [kv_kv, kv_inner, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Dilated weights are averages of the original ones over both seeds. -/
theorem wt_eq (ψ : EuclideanSpace ℂ (I × J)) (M : T → POVM A I) (N : T → POVM A J) (a b) :
    wt (qs (kv (inc I A) (inc J A) ψ)) (mA M) (mA N) a b = 𝔼 t, 𝔼 s, ev (qs ψ) (opTensor ((M t).effect a) ((N s).effect b)) := by
  rw [wt, ev_comp, mA_comp, mA_comp]
  simp only [avgP, ev_opTensor_averageOperatorOverDistribution_left, ev_opTensor_averageOperatorOverDistribution_right, avg_eq]
  exact expect_comm _ _ _
end

section
variable {A O X I J V W : Type} [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O] [Fintype X] [Nonempty X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Compression of a projective measurement. -/
def cps (G : ProjMeas O V) (K : Matrix V I ℂ) (hK : Kᴴ * K = 1) : POVM O I where
  effect o := Kᴴ * G.outcome o * K
  pos o := (Matrix.nonneg_iff_posSemidef.1 (G.outcome_pos o)).conjTranspose_mul_mul_same K
  sum_eq_one := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, G.sum_eq_total, G.total_eq_one, Matrix.mul_one, hK]

theorem post_comp (M : POVM A I) (G : ProjMeas A V) (K : Matrix V I ℂ) (h : ∀ a, M.effect a = Kᴴ * G.outcome a * K) (f : A → O) (o : O) :
    postprocessEffect M f o = Kᴴ * (G.postprocess f).outcome o * K := by
  simp [postprocessEffect, h, Matrix.mul_sum, Matrix.sum_mul]

/-- The registered consistency defect of compressed measurements. -/
theorem cdef (ψ : EuclideanSpace ℂ (I × J)) (K : Matrix V I ℂ) (L : Matrix W J ℂ) (F : X → ProjMeas O V) (G : X → ProjMeas O W) :
    consistencyDefect (PMF.uniformOfFintype X) (fun x o => Kᴴ * (F x).outcome o * K) (fun x o => Lᴴ * (G x).outcome o * L) ψ =
      𝔼 x, loss (wt (qs (kv K L ψ)) (F x) (G x)) Eq := by
  calc _ = ∑ x, (PMF.uniformOfFintype X x).toReal * loss (wt (qs (kv K L ψ)) (F x) (G x)) Eq := by
        simp only [loss, wt, ev_comp]; simp only [ev_qs, consistencyDefect]
        congr! 8 with x _ a _ b _ h
        rw [← leftTensor_mul_rightTensor_eq_opTensor]; rfl
    _ = _ := by simp [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
end

section
/-- Parameters of the single-polynomial test with `k` extra variables. -/
@[reducible] def pr (P : LowDegreeParams) : Parameters where
  m := P.m + P.k
  q := P.q
  d := P.d
  hm := Nat.add_pos_left P.hm _
  hq := by obtain ⟨r, -, h⟩ := P.hq; rw [h]; positivity
  hqPrimePower := by obtain ⟨r, hr, h⟩ := P.hq; exact ⟨2, r, Nat.prime_two, hr.pos, h⟩

variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- Scalars of the chosen field model. -/
abbrev Kf (P : LowDegreeParams) [FieldModel.{0} P.q] := FieldModel.K P.q
/-- Coding of the scalars. -/
abbrev en : Kf P ≃ Fin P.q := FieldModel.equiv

/-- Original coordinates, in reversed order. -/
def px (z : Fin (P.m + P.k) → Kf P) : Fin P.m → Kf P := fun i => z (Fin.castAdd P.k i.rev)
/-- Combining coordinates. -/
def py (z : Fin (P.m + P.k) → Kf P) : Fin P.k → Kf P := fun r => z (Fin.natAdd P.m r)

/-- First nonzero coordinate. -/
def piv (v : Fin P.m → Kf P) : Fin P.m := if h : v = 0 then Fin.rev 0 else lowDegreePivot v h

theorem piv_ne {v : Fin P.m → Kf P} (h : v ≠ 0) : v (piv v) ≠ 0 := by
  rw [piv, dif_neg h, lowDegreePivot]
  exact (mem_filter.1 (min'_mem (univ.filter fun j => v j ≠ 0) _)).2

theorem piv_le {v : Fin P.m → Kf P} {j} (h : v j ≠ 0) : piv v ≤ j := by
  rw [piv, dif_neg (by rintro rfl; simp at h), lowDegreePivot]
  exact min'_le _ _ (by simp [h])

theorem piv_single (i : Fin P.m) : piv (Pi.single i 1 : Fin P.m → Kf P) = i := by
  by_contra h
  exact piv_ne (Pi.single_ne_zero_iff.2 one_ne_zero) (Pi.single_eq_of_ne (M := fun _ => Kf P) h 1)

/-- Parameter of a point relative to the canonical representative of its line. -/
def ofs (u v : Fin P.m → Kf P) : Kf P := u (piv v) / v (piv v)

theorem rep_eq (u v : Fin P.m → Kf P) : lowDegreeLineRep u v = u - ofs u v • v := by
  unfold lowDegreeLineRep ofs piv
  split_ifs with h
  · simp [h]
  · rfl

theorem ofs_add (u : Fin P.m → Kf P) {v : Fin P.m → Kf P} (h : v ≠ 0) (t : Kf P) : ofs (u + t • v) v = ofs u v + t := by
  have := piv_ne h
  simp only [ofs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp

theorem rep_add (u v : Fin P.m → Kf P) (t : Kf P) : lowDegreeLineRep (u + t • v) v = lowDegreeLineRep u v := by
  by_cases h : v = 0
  · simp [h]
  · rw [rep_eq, rep_eq, ofs_add u h]; module

open Polynomial in
/-- Polynomials read off an answer. -/
def rp (a : LowDegreeAnswer P (Kf P)) (r : Fin P.k) : (Kf P)[X] :=
  match a with
  | .inl a => C (a r)
  | .inr (.inl f) => ∑ i, C (f r i) * X ^ i.val
  | .inr (.inr f) => ∑ i, C (f r i) * X ^ i.val

/-- Along the zero direction only the value at zero matters. -/
def ap (v : Fin P.m → Kf P) (a : LowDegreeAnswer P (Kf P)) (r : Fin P.k) : Polynomial (Kf P) :=
  if v = 0 then .C ((rp a r).eval 0) else rp a r

open Polynomial in
/-- Combined polynomial along the line `z + t e`. -/
def lpol (z e : Fin (P.m + P.k) → Kf P) (a : LowDegreeAnswer P (Kf P)) : (Kf P)[X] :=
  ∑ r, (C (py z r) + C (py e r) * X) * (ap (px e) a r).comp (C (ofs (px z) (px e)) + X)

open Polynomial in
theorem lpol_shift (z e : Fin (P.m + P.k) → Kf P) (a) (t : Kf P) : (lpol z e a).comp (C t + X) = lpol (z + t • e) e a := by
  simp only [lpol, Polynomial.sum_comp, mul_comp, comp_assoc]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  · simp [py]; ring
  · by_cases h : px e = 0
    · simp [ap, h]
    · rw [show px (z + t • e) = px z + t • px e from rfl, ofs_add _ h]
      congr 1; simp; ring

/-- Combined value of a tuple. -/
def cb (y a : Fin P.k → Kf P) : Kf P := ∑ r, a r * y r

theorem lpol_eval (z e : Fin (P.m + P.k) → Kf P) (a : LowDegreeAnswer P (Kf P)) (b : Fin P.k → Kf P)
    (h : ∀ t, px z = lowDegreeLineRep (px z) (px e) + t • px e → ∀ j, (rp a j).eval t = b j) : (lpol z e a).eval 0 = cb (py z) b := by
  simp only [lpol, cb, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_comm, ap]
  split_ifs with hv
  · rw [Polynomial.eval_C, h 0 (by simp [hv, lowDegreeLineRep])]
  · rw [h _ (by rw [rep_eq]; module)]
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- Fiber register of the seed. -/
abbrev Sd (P : LowDegreeParams) := Fin (P.q / P.m)

instance : Nonempty (Sd P) := ⟨⟨0, Nat.div_pos (Nat.le_of_dvd (pr P).hq P.hdvd) P.hm⟩⟩
instance : Nonempty (LowDegreeAnswer P (Kf P)) := ⟨.inl 0⟩
instance anDec : DecidableEq (LowDegreeAnswer P (Kf P)) := inferInstance

/-- Seeds selecting the coordinate `i`. -/
def sd (i : Fin P.m) (t : Sd P) : Kf P := en.symm ((finProdFinEquiv (i, t)).cast (Nat.mul_div_cancel' P.hdvd))

theorem sd_chi (i : Fin P.m) (t) : lowDegreeChiIndex P en (sd i t) = i := by
  ext
  have h : (t.val + P.q / P.m * i.val) / (P.q / P.m) = i.val := by
    rw [Nat.add_mul_div_left _ _ t.pos, Nat.div_eq_of_lt t.isLt, zero_add]
  simp [lowDegreeChiIndex, sd, h, Nat.mod_eq_of_lt i.isLt]

/-- Question for a diagonal line through `z` in direction `e`. -/
def dq (z e : Fin (P.m + P.k) → Kf P) (t : Sd P) : LowDegreeQuestion P (Kf P) :=
  (.dline, ((lowDegreeLineRep (px z) (px e), sd (piv (px e)) t), px e))
/-- Question for an axis-parallel line; combining directions only need the point question. -/
def aq (z e : Fin (P.m + P.k) → Kf P) (t : Sd P) : LowDegreeQuestion P (Kf P) :=
  if px e = 0 then lowDegreePointQuestion P (px z) else (.aline, ((lowDegreeLineRep (px z) (px e), sd (piv (px e)) t), 0))

/-- Coordinate directions. -/
abbrev ax (j : Fin (P.m + P.k)) : Fin (P.m + P.k) → Kf P := Pi.single j 1

open Polynomial in
theorem lpol_degree (z e : Fin (P.m + P.k) → Kf P) (a) {c D : ℕ} (hc : ∀ r, (C (py z r) + C (py e r) * X).natDegree ≤ c)
    (h : ∀ r, (ap (px e) a r).natDegree ≤ D) : (lpol z e a).natDegree ≤ c + D :=
  natDegree_sum_le_of_forall_le _ _ fun r _ => natDegree_mul_le_of_le (hc r)
    (natDegree_comp_le.trans (by rw [add_comm, natDegree_X_add_C, mul_one]; exact h r))

theorem ap_degree (v) (a : LowDegreeAnswer P (Kf P)) (r) :
    (ap v a r).natDegree ≤ match a with | .inl _ => 0 | .inr (.inl _) => P.d | .inr (.inr _) => P.m * P.d := by
  have h {n} (f : Fin (n + 1) → Kf P) : (∑ i, Polynomial.C (f i) * Polynomial.X ^ i.val).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rcases a with a | a | a <;> simp only [ap, rp] <;> split_ifs <;> try simp only [Polynomial.natDegree_C, Nat.zero_le]
  all_goals exact h _

theorem px_ax (i : Fin P.m) : px (ax (P := P) (Fin.castAdd P.k i)) = Pi.single i.rev 1 := by
  funext l; by_cases h : l = i.rev
  · simp [px, h]
  · have : l.rev ≠ i := by aesop
    simp [px, h, this]
theorem px_ay (r : Fin P.k) : px (ax (P := P) (Fin.natAdd P.m r)) = 0 := by
  funext l; simp [px, Pi.single_apply, Fin.ext_iff]; omega
theorem px_dir {j : Fin (P.m + P.k)} (h : px (ax (P := P) j) ≠ 0) : Pi.single (piv (px (ax (P := P) j))) 1 = px (ax (P := P) j) := by
  induction j using Fin.addCases with
  | left i => rw [px_ax, piv_single]
  | right r => exact absurd (px_ay r) h
theorem py_ax (i : Fin P.m) : py (ax (P := P) (Fin.castAdd P.k i)) = 0 := by
  funext l; simp [py, Pi.single_apply, Fin.ext_iff]; omega

/-- Forget answers of the wrong degree. -/
def sn : LowDegreeAnswer P (Kf P) → LowDegreeAnswer P (Kf P)
  | .inr (.inr _) => .inl 0
  | a => a

def aa (ℓ : AxisParallelLine (pr P)) (a : LowDegreeAnswer P (Kf P)) : AxisLinePolynomial (pr P) where
  poly := lpol (decodePoint ℓ.base) (ax ℓ.direction) (sn a)
  degreeBounded := by
    refine Fin.addCases (fun j => ?_) (fun r => ?_) ℓ.direction
    · refine (lpol_degree _ _ _ (c := 0) (D := P.d) (fun r => ?_) fun r => (ap_degree ..).trans ?_).trans_eq (zero_add _)
      · erw [py_ax]; simp
      · rcases a with a | a | a <;> simp [sn]
    · exact (lpol_degree _ _ _ (c := 1) (D := 0) (fun _ => by compute_degree) (by simp [px_ay, ap])).trans P.hd

def da (ℓ : DiagonalLine (pr P)) (a : LowDegreeAnswer P (Kf P)) : DiagonalLinePolynomial (pr P) where
  poly := lpol (decodePoint ℓ.base) (decodePoint ℓ.direction) a
  degreeBounded := by
    refine (lpol_degree _ _ _ (c := 1) (D := P.m * P.d) (fun _ => by compute_degree) fun r => (ap_degree ..).trans ?_).trans ?_
    · rcases a with a | a | a
      · simp
      · exact Nat.le_mul_of_pos_left _ P.hm
      · rfl
    · change 1 + P.m * P.d ≤ (P.m + P.k) * P.d
      nlinarith [Nat.mul_pos P.hk P.hd]
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q] {I : Type} [Fintype I] [DecidableEq I] (A : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) I)

/-- Combined point answer. -/
def pa (u : Point (pr P)) (a : LowDegreeAnswer P (Kf P)) : Fq (pr P) := en (cb (py (decodePoint u)) (lowDegreePointValuesOrZero a))
/-- Point question at the original coordinates. -/
abbrev pq (u : Point (pr P)) (_ : Sd P) : LowDegreeQuestion P (Kf P) := lowDegreePointQuestion P (px (decodePoint u))

/-- Dilated measurement of a seeded question. -/
def mq (x : Sd P → LowDegreeQuestion P (Kf P)) := mA fun t => A (x t)

theorem dec_axis (ℓ : AxisParallelLine (pr P)) (t) : decodePoint (ℓ.pointAt t) = decodePoint ℓ.base + decodeScalar t • ax ℓ.direction := by
  funext i
  by_cases h : i = ℓ.direction <;> simp [decodePoint, decodeScalar, AxisParallelLine.pointAt, h, addCoord, encodeScalar]
theorem dec_diag (ℓ : DiagonalLine (pr P)) (t) : decodePoint (ℓ.pointAt t) = decodePoint ℓ.base + decodeScalar t • decodePoint ℓ.direction := by
  funext i
  simp [decodePoint, decodeScalar, DiagonalLine.pointAt, addPoint, smulPoint, addCoord, mulCoord, encodeScalar]

theorem dq_add (z e : Fin (P.m + P.k) → Kf P) (t : Kf P) : dq (z + t • e) e = dq z e := by
  funext s; simp only [dq, show px (z + t • e) = px z + t • px e from rfl, rep_add]
theorem aq_add (z e : Fin (P.m + P.k) → Kf P) (t : Kf P) : aq (z + t • e) e = aq z e := by
  funext s; simp only [aq, show px (z + t • e) = px z + t • px e from rfl, rep_add]
  split_ifs with h
  · simp [h]
  · rfl

theorem cov {O : Type} [Fintype O] {x x' : Sd P → LowDegreeQuestion P (Kf P)} (hx : x' = x) {g g' : LowDegreeAnswer P (Kf P) → O} (σ : O ≃ O)
    (h : ∀ a, g' a = σ (g a)) (f : O) : ((mq A x').postprocess g').outcome (σ f) = ((mq A x).postprocess g).outcome f := by
  classical
  subst hx; simp [h]

/-- The combined strategy of one player. -/
def aM (ℓ : AxisParallelLine (pr P)) := (mq A (aq (decodePoint ℓ.base) (ax ℓ.direction))).postprocess (aa ℓ)
def dM (ℓ : DiagonalLine (pr P)) := (mq A (dq (decodePoint ℓ.base) (decodePoint ℓ.direction))).postprocess (da ℓ)

theorem aM_cov : AxisParallelMeasurementReparamInvariant (pr P) (aM A) := fun ℓ t => by
  refine cov A ((congrArg (aq · _) (dec_axis ℓ t)).trans (aq_add ..)) (AxisLinePolynomial.reparamAtEquiv t) fun a => AxisLinePolynomial.ext ?_
  refine Eq.trans ?_ (lpol_shift ..).symm
  rw [← dec_axis]; rfl
theorem dM_cov : DiagonalMeasurementReparamInvariant (pr P) (dM A) := fun ℓ t => by
  refine cov A ((congrArg (dq · _) (dec_diag ℓ t)).trans (dq_add ..)) (DiagonalLinePolynomial.reparamAtEquiv t) fun a => DiagonalLinePolynomial.ext ?_
  refine Eq.trans ?_ (lpol_shift ..).symm
  rw [← dec_diag]; rfl
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) I) (B : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) J)
  (ψ : EuclideanSpace ℂ (I × J))

/-- Joint weights of the original strategy. -/
def ow (x y : LowDegreeQuestion P (Kf P)) (a b : LowDegreeAnswer P (Kf P)) : ℝ := ev (qs ψ) (opTensor ((A x).effect a) ((B y).effect b))

theorem ow_nonneg (x y a b) : 0 ≤ ow A B ψ x y a b := ev_nonneg_of_psd _ _ (opTensor_nonneg ((A x).pos a).nonneg ((B y).pos b).nonneg)

/-- Rejected weight of a question pair. -/
def rw' (x y : LowDegreeQuestion P (Kf P)) : ℝ := loss (ow A B ψ x y) fun a b => lowDegreeWin P en x y a b

/-- The dilated state. -/
def φs : QuantumState ((I ⊕ I × LowDegreeAnswer P (Kf P)) × (J ⊕ J × LowDegreeAnswer P (Kf P))) := qs (kv (inc I _) (inc J _) ψ)

/-- Readout mismatches are bounded by average rejection when acceptance forces agreement. -/
theorem loss_le {x y : Sd P → LowDegreeQuestion P (Kf P)} {r : LowDegreeAnswer P (Kf P) → LowDegreeAnswer P (Kf P) → Prop}
    (h : ∀ t s a b, lowDegreeWin P en (x t) (y s) a b → r a b) : loss (wt (φs ψ) (mq A x) (mq B y)) r ≤ 𝔼 t, 𝔼 s, rw' A B ψ (x t) (y s) := by
  rw [show wt (φs ψ) (mq A x) (mq B y) = fun a b => 𝔼 t, 𝔼 s, ow A B ψ (x t) (y s) a b from funext₂ (wt_eq ψ _ _), loss_expect fun t a b => 𝔼 s, ow A B ψ (x t) (y s) a b]
  refine expect_le_expect fun t _ => ?_
  rw [loss_expect fun s => ow A B ψ (x t) (y s)]
  exact expect_le_expect fun s _ => loss_mono (ow_nonneg A B ψ _ _) (h t s)

theorem win_symm (x y : LowDegreeQuestion P (Kf P)) (a b) : lowDegreeWin P en x y a b = lowDegreeWin P en y x b a := by
  obtain ⟨tx, x⟩ := x
  obtain ⟨ty, y⟩ := y
  cases tx <;> cases ty <;> rcases a with a | a | a <;> rcases b with b | b | b <;> simp [lowDegreeWin, validLowDegreeAnswer, eq_comm]

theorem point_ok {u : Point (pr P)} {t s a b} (h : lowDegreeWin P en (pq u t) (pq u s) a b) : pa u a = pa u b := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp_all [lowDegreeWin, validLowDegreeAnswer, lowDegreePointQuestion]

theorem axis_ok {u : Point (pr P)} {j} {t s a b} (h : lowDegreeWin P en (aq (decodePoint u) (ax j) t) (pq u s) a b) :
    aa ⟨u, j⟩ a zeroCoord = pa u b := by
  have e (p : AxisLinePolynomial (pr P)) : p zeroCoord = (en (P := P)) (p.poly.eval 0) := by
    simp [AxisLinePolynomial.toFun, evalLinePolynomialModel, encodeScalar, decodeScalar, zeroCoord]
  rw [e, pa]; congr 1
  refine lpol_eval _ _ _ _ fun t ht j' => ?_
  rw [aq] at h; split_ifs at h with hv
  · rcases a with a | a | a <;> rcases b with b | b | b <;> simp [lowDegreeWin, validLowDegreeAnswer, lowDegreePointQuestion] at h
    simp [sn, rp, h, lowDegreePointValuesOrZero]
  · rcases a with a | a | a <;> rcases b with b | b | b <;> simp [lowDegreeWin, validLowDegreeAnswer, lowDegreePointQuestion, sd_chi] at h
    simpa [sn, rp, lowDegreeEval, Polynomial.eval_finsetSum, lowDegreePointValuesOrZero] using h t (by rwa [px_dir hv]) j'

theorem diag_ok {u v : Point (pr P)} {t s a b} (h : lowDegreeWin P en (dq (decodePoint u) (decodePoint v) t) (pq u s) a b) :
    da ⟨u, v⟩ a zeroCoord = pa u b := by
  have e (p : DiagonalLinePolynomial (pr P)) : p zeroCoord = (en (P := P)) (p.poly.eval 0) := by
    simp [DiagonalLinePolynomial.toFun, evalLinePolynomialModel, encodeScalar, decodeScalar, zeroCoord]
  rw [e, pa]; congr 1
  refine lpol_eval _ _ _ _ fun t ht j' => ?_
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [dq, lowDegreeWin, validLowDegreeAnswer, lowDegreePointQuestion] at h
  simpa [rp, lowDegreeEval, Polynomial.eval_finsetSum, lowDegreePointValuesOrZero] using of_decide_eq_true h t ht j'
end

section
/-- A surjective additive map preserves uniform averages. -/
theorem expect_hom {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f) (g : B → ℝ) :
    𝔼 a, g (f a) = 𝔼 b, g b := by
  have h b : 𝔼 a, g (f a + b) = 𝔼 a, g (f a) := by
    obtain ⟨c, rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.addRight c) _ _ (by simp)
  calc _ = 𝔼 b : B, 𝔼 a, g (f a + b) := by simp_all
    _ = _ := (expect_comm ..).trans (by
        rw [← Fintype.expect_const (ι := A) (𝔼 b, g b)]
        exact expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.addLeft (f a)) _ _ (by simp))

variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- Averages over test points split into original points and combining values. -/
theorem expect_pe (g : (Fin P.m → Kf P) → (Fin P.k → Kf P) → ℝ) :
    𝔼 u : Point (pr P), g (px (decodePoint u)) (py (decodePoint u)) = 𝔼 x, 𝔼 y, g x y := by
  let e : Point (pr P) ≃ (Fin P.m → Kf P) × (Fin P.k → Kf P) :=
    { toFun := fun u => (px (decodePoint u), py (decodePoint u))
      invFun := fun p i => Fin.addCases (fun j => en (p.1 j.rev)) (fun r => en (p.2 r)) i
      left_inv := fun u => by
        funext i; refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp [px, py, decodePoint, decodeScalar]
      right_inv := fun p => by ext <;> simp [px, py, decodePoint, decodeScalar] }
  rw [← expect_prod fun p : (Fin P.m → Kf P) × (Fin P.k → Kf P) => g p.1 p.2]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem expect_point (g : (Fin P.m → Kf P) → ℝ) : 𝔼 u : Point (pr P), g (px (decodePoint u)) = 𝔼 x, g x := by
  simpa using expect_pe fun x _ => g x

theorem expect_seed (g : Kf P → ℝ) : 𝔼 i, 𝔼 t, g (sd i t) = 𝔼 s, g s := by
  rw [← expect_prod fun p => g (sd p.1 p.2)]
  exact Fintype.expect_equiv ((finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' P.hdvd))).trans en.symm) _ _ fun _ => rfl

theorem expect_split {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (g : Fin (m + k) → ℝ) (hg : ∀ i, 0 ≤ g i) :
    𝔼 i, g i ≤ 𝔼 i : Fin m, g (Fin.castAdd k i) + 𝔼 r : Fin k, g (Fin.natAdd m r) := by
  have h3 : 0 ≤ ∑ i : Fin m, g (Fin.castAdd k i) := by simp_all [sum_nonneg]
  have h4 : 0 ≤ ∑ i : Fin k, g (Fin.natAdd m i) := sum_nonneg (by simp_all)
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_add, add_div]
  bound

variable (R : LowDegreeQuestion P (Kf P) → LowDegreeQuestion P (Kf P) → ℝ)

/-- Average of a function of the two sampled questions for given types. -/
def tq (t t' : LowDegreeType) : ℝ := 𝔼 z : LowDegreeSpace P (Kf P), R (t, lowDegreeMap P en t z) (t', lowDegreeMap P en t' z)

theorem point_avg : 𝔼 u : Point (pr P), 𝔼 t, 𝔼 s, R (pq u t) (pq u s) = tq R .point .point := by
  simp only [pq, Fintype.expect_const]
  rw [expect_point fun x => R (lowDegreePointQuestion P x) (lowDegreePointQuestion P x), tq, expect_prod, expect_prod]
  simp [lowDegreeMap]; rfl

theorem axis_avg (hR : ∀ x y, 0 ≤ R x y) : 𝔼 u : Point (pr P), 𝔼 j, 𝔼 t, 𝔼 s, R (aq (decodePoint u) (ax j) t) (pq u s) ≤
    tq R .aline .point + tq R .point .point := by
  have : Nonempty (Fin P.k) := ⟨⟨0, P.hk⟩⟩
  let H x s := R (.aline, ((lowDegreeLineRep x (Pi.single (lowDegreeChiIndex P en s) 1), s), 0)) (lowDegreePointQuestion P x)
  simp only [pq, Fintype.expect_const]
  calc _ ≤ 𝔼 u : Point (pr P), (𝔼 j : Fin P.m, 𝔼 t, H (px (decodePoint u)) (sd j t) + 𝔼 t, 𝔼 s, R (pq u t) (pq u s)) := by
        refine expect_le_expect fun u _ => (expect_split P.hm P.hk _ (by simp_all [expect_nonneg])).trans (le_of_eq ?_)
        congr 1
        · refine Fintype.expect_equiv Fin.revPerm _ _ fun j => ?_
          simp [aq, H, sd_chi, px_ax, piv_single]
        · simp [aq, px_ay, pq]
    _ = _ := by
        rw [expect_add_distrib, point_avg, expect_point fun x => 𝔼 j, 𝔼 t, H x (sd j t)]
        simp only [expect_seed]
        congr 1
        rw [tq, expect_prod, expect_prod]
        simp [lowDegreeMap, Fintype.expect_const]; rfl
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- A fixed coordinate vanishes with probability `1/q`, independently of the others. -/
theorem coord_zero (i ) (h : (Fin P.m → Kf P) → ℝ) (hh : ∀ v c, h (v + Pi.single i c) = h v) :
    𝔼 v : Fin P.m → Kf P, (if v i = 0 then h v else 0) = (Fintype.card (Kf P) : ℝ)⁻¹ * 𝔼 v, h v := by
  have h1 c : 𝔼 v : Fin P.m → Kf P, (if v i = 0 then h v else 0) = 𝔼 v : Fin P.m → Kf P, if v i + c = 0 then h v else 0 :=
    (Fintype.expect_equiv (Equiv.addRight (Pi.single i c)) _ _ (by aesop)).symm
  calc _ = 𝔼 c : Kf P, 𝔼 v : Fin P.m → Kf P, if v i + c = 0 then h v else 0 := by simp  [← h1]
    _ = _ := (expect_comm ..).trans (by
        rw [mul_expect]
        refine expect_congr rfl fun v _ => ?_
        rw [Fintype.expect_eq_sum_div_card, sum_eq_single _ (fun c _ hc => if_neg fun h => hc (eq_neg_of_add_eq_zero_right h)) (by simp)]
        grind)

theorem prefix_zero {i } {v : Fin P.m → Kf P} (h : v i = 0) (hi ) :
    lowDegreePrefix i v = lowDegreePrefix ⟨i.val + 1, hi⟩ v := by
  grind [lowDegreePrefix]

theorem piv_prefix (i ) (v : Fin P.m → Kf P) (h : v i ≠ 0 ∨ i.val + 1 = P.m) : piv (lowDegreePrefix i v) = i := by
  by_cases hz : v i = 0
  · have : lowDegreePrefix i v = 0 := by
      funext j; simp  [lowDegreePrefix]
      grind
    grind [piv]
  · have h1 : lowDegreePrefix i v i ≠ 0 := by simpa [lowDegreePrefix]
    refine le_antisymm (piv_le h1) ?_
    by_contra h2
    exact piv_ne (fun h => h1 (congrFun h i)) (if_pos (not_le.1 h2))
/-- Reading the pivot instead of the sampled index at most doubles a nonnegative average. -/
theorem pivot_avg (G : Fin P.m → (Fin P.m → Kf P) → ℝ) (hG : ∀ i v, 0 ≤ G i v) :
    ∑ i, 𝔼 v, G (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) ≤ 2 * ∑ i, 𝔼 v, G i (lowDegreePrefix i v) := by
  let a n  := if h : n < P.m then 𝔼 v, G (piv (lowDegreePrefix ⟨n, h⟩ v)) (lowDegreePrefix ⟨n, h⟩ v) else 0
  have ha n : 0 ≤ a n := by
    grind [expect_nonneg]
  have hq : (Fintype.card (Kf P) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast Fintype.one_lt_card (α := Kf P))
  have h1 i : 𝔼 v, G (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) ≤
      𝔼 v, G i (lowDegreePrefix i v) + (Fintype.card (Kf P) : ℝ)⁻¹ * a (i.val + 1) := by
    by_cases hi : i.val + 1 < P.m
    · simp only [a, dif_pos hi]
      rw [← coord_zero i fun v => G (piv (lowDegreePrefix ⟨i.val + 1, hi⟩ v)) (lowDegreePrefix ⟨i.val + 1, hi⟩ v), ← expect_add_distrib]
      · grind [expect_le_expect, prefix_zero, piv_prefix]
      · intro v c
        have : lowDegreePrefix ⟨i.val + 1, hi⟩ (v + Pi.single i c) = lowDegreePrefix ⟨i.val + 1, hi⟩ v := by
          funext j; simp only [lowDegreePrefix]; split_ifs with h
          · rfl
          · rw [Pi.add_apply, Pi.single_eq_of_ne (by rintro rfl; simp at h), add_zero]
        simp_all
    · have : i.val + 1 = P.m := by omega
      simp only [a, dif_neg hi, mul_zero, add_zero, piv_prefix i _ (.inr this), le_refl]
  have h2 : ∑ i : Fin P.m, a (i.val + 1) ≤ ∑ i : Fin P.m, a i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun n => a (n + 1)), Fin.sum_univ_eq_sum_range a]
    have h3 := sum_range_succ' a P.m
    rw [sum_range_succ, show a P.m = 0 by simp [a]] at h3
    linarith [ha 0]
  have h4 : ∑ i : Fin P.m, a i.val = ∑ i, 𝔼 v, G (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) := by grind
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_add_distrib, ← mul_sum] at h5
  have h6 : 0 ≤ ∑ i : Fin P.m, a (i.val + 1) := by simp_all [sum_nonneg]
  nlinarith
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q] (R : LowDegreeQuestion P (Kf P) → LowDegreeQuestion P (Kf P) → ℝ)

/-- Direction with zero coordinates after `j`. -/
def exd (j : Fin (P.m + P.k)) (c : Fin (j.val + 1) → Fq (pr P)) : Point (pr P) :=
  fun k => if h : k.val ≤ j.val then c ⟨k.val, Nat.lt_succ_of_le h⟩ else zeroCoord
/-- Its original part. -/
abbrev ex (j : Fin (P.m + P.k)) (c : Fin (j.val + 1) → Fq (pr P)) : Fin P.m → Kf P := px (decodePoint (exd j c))

theorem ex_decode (j) (g : (Fin P.m → Kf P) → ℝ) :
    𝔼 c, g (ex j c) = 𝔼 c : Fin (j.val + 1) → Kf P, g fun i => if h : i.rev.val ≤ j.val then c ⟨i.rev.val, Nat.lt_succ_of_le h⟩ else 0 := by
  refine Fintype.expect_equiv (Equiv.piCongrRight fun _ => en.symm) _ _ fun c => ?_
  congr 1; funext i; simp [px, exd, decodePoint, decodeScalar]; split_ifs
  · rfl
  · exact FieldModel.equiv.symm_apply_apply 0

theorem ex_last (r) (g : (Fin P.m → Kf P) → ℝ) : 𝔼 c, g (ex (Fin.natAdd P.m r) c) = 𝔼 v, g v := by
  have hl (i : Fin P.m) : i.rev.val ≤ (Fin.natAdd P.m r).val := by grind
  let f : (Fin ((Fin.natAdd P.m r).val + 1) → Kf P) →+ (Fin P.m → Kf P) :=
    { toFun := fun c i => c ⟨i.rev.val, Nat.lt_succ_of_le (hl i)⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  rw [ex_decode, ← expect_hom f fun v => ⟨fun l => if h : l.val < P.m then v (Fin.rev ⟨l.val, h⟩) else 0, by
    funext i; exact (dif_pos i.rev.isLt).trans (congrArg v (Fin.rev_rev i))⟩]
  simp only [hl]; rfl

theorem ex_mid (i) (g : (Fin P.m → Kf P) → ℝ) : 𝔼 c, g (ex (Fin.castAdd P.k i.rev) c) = 𝔼 v, g (lowDegreePrefix i v) := by
  let f : (Fin P.m → Kf P) →+ Fin ((Fin.castAdd P.k i.rev).val + 1) → Kf P :=
    { toFun := fun v l => v (Fin.rev ⟨l.val, by grind⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  rw [ex_decode, ← expect_hom f fun c => ⟨fun k => if h : k.rev.val < (Fin.castAdd P.k i.rev).val + 1 then c ⟨k.rev.val, h⟩ else 0, by
    grind [AddMonoidHom.coe_mk, ZeroHom.coe_mk]⟩]
  refine expect_congr rfl fun v _ => ?_
  congr 1; funext k
  simp [lowDegreePrefix, f]
  grind

/-- Rejection of the diagonal question with index `i` and direction `v`, averaged over points and seeds. -/
def gd (i : Fin P.m) (v : Fin P.m → Kf P) : ℝ := 𝔼 x, 𝔼 t, R (.dline, ((lowDegreeLineRep x v, sd i t), v)) (lowDegreePointQuestion P x)

theorem ext_avg (j : Fin (P.m + P.k)) :
    𝔼 s : Point (pr P) × (Fin (j.val + 1) → Fq (pr P)), 𝔼 t, 𝔼 t', R (dq (decodePoint s.1) (decodePoint (exd j s.2)) t) (pq s.1 t') =
      𝔼 c, gd R (piv (ex j c)) (ex j c) := by
  rw [expect_prod, expect_comm]
  refine expect_congr rfl fun c _ => ?_
  simp only [pq, Fintype.expect_const]
  exact expect_point fun x => 𝔼 t, R (.dline, ((lowDegreeLineRep x (ex j c), sd (piv (ex j c)) t), ex j c)) (lowDegreePointQuestion P x)

theorem tq_dline : tq R .dline .point = 𝔼 i, 𝔼 v, gd R i (lowDegreePrefix i v) := by
  have h x : 𝔼 s, 𝔼 v, R (.dline, ((lowDegreeLineRep x (lowDegreePrefix (lowDegreeChiIndex P en s) v), s),
      lowDegreePrefix (lowDegreeChiIndex P en s) v)) (lowDegreePointQuestion P x) =
      𝔼 i, 𝔼 t, 𝔼 v, R (.dline, ((lowDegreeLineRep x (lowDegreePrefix i v), sd i t), lowDegreePrefix i v)) (lowDegreePointQuestion P x) := by
    grind [expect_seed, sd_chi]
  rw [tq, expect_prod, expect_prod]
  refine (expect_congr rfl fun x _ => h x).trans ((expect_comm ..).trans (expect_congr rfl fun i _ => ?_))
  rw [expect_congr rfl fun x _ => expect_comm ..]
  exact expect_comm ..

theorem diag_avg (hR : ∀ x y, 0 ≤ R x y) :
    1 / (P.m + P.k : ℕ) * ∑ j : Fin (P.m + P.k), 𝔼 c, gd R (piv (ex j c)) (ex j c) ≤ 2 * P.m * tq R .dline .point := by
  have hG i v : 0 ≤ gd R i v := expect_nonneg (by simp_all [expect_nonneg])
  have h2 := pivot_avg (gd R) hG
  have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have h3 : ∑ i, 𝔼 v, gd R i (lowDegreePrefix i v) = P.m * tq R .dline .point := by
    rw [tq_dline, Fintype.expect_eq_sum_div_card (fun i => 𝔼 v, gd R i (lowDegreePrefix i v)), Fintype.card_fin]; field_simp
  have h4 : 𝔼 v, gd R (piv v) v ≤ ∑ i, 𝔼 v, gd R (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => 𝔼 v, gd R (piv (lowDegreePrefix i v)) (lowDegreePrefix i v))
      (fun _ _ => expect_nonneg fun _ _ => hG _ _) (mem_univ ⟨0, P.hm⟩))
    exact expect_congr rfl fun v _ => by rw [show lowDegreePrefix ⟨0, P.hm⟩ v = v from funext fun j => if_neg (Nat.not_lt_zero _)]
  have h6 : ∑ j : Fin P.m, 𝔼 c, gd R (piv (ex (Fin.castAdd P.k j) c)) (ex (Fin.castAdd P.k j) c) =
      ∑ i, 𝔼 v, gd R (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun i _ => ex_mid i fun v => gd R (piv v) v
  rw [Fin.sum_univ_add, h6, sum_congr rfl fun r _ => ex_last r fun v => gd R (piv v) v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, inv_mul_le_iff₀ (by exact_mod_cast Nat.add_pos_left P.hm _)]
  have h7 : 0 ≤ ∑ i, 𝔼 v, gd R (piv (lowDegreePrefix i v)) (lowDegreePrefix i v) := sum_nonneg fun _ _ => expect_nonneg fun _ _ => hG _ _
  have h8 : (0 : ℝ) ≤ P.k := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h4 h8, mul_nonneg h8 h7]
end

section
theorem qs_norm {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {ψ : EuclideanSpace ℂ (V × W)} (h : ‖ψ‖ = 1) : (qs ψ).IsNormalized := by
  have : Nonempty (V × W) := by
    by_contra h'; rw [not_nonempty_iff] at h'; simp [Subsingleton.elim ψ 0] at h
  exact PureState.normalizedTrace_density ⟨ψ, (dotProduct_comm _ _).trans (inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) h)⟩

variable {P : LowDegreeParams} [FieldModel.{0} P.q] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) I) (B : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) J)
  (ψ : EuclideanSpace ℂ (I × J)) (hψ : ‖ψ‖ = 1)

instance : Nonempty (Fq (pr P)) := ⟨zeroCoord⟩

/-- The combined single-polynomial strategy. -/
def us : ProjStrat (pr P) (I ⊕ I × LowDegreeAnswer P (Kf P)) (J ⊕ J × LowDegreeAnswer P (Kf P)) where
  state := φs ψ
  isNormalized := qs_norm ((kv_norm _ _ inc_inc inc_inc _).trans hψ)
  pointMeasurementA u := (mq A (pq u)).postprocess (pa u)
  axisParallelMeasurementA := aM A
  axisParallelReparamInvariantA := aM_cov A
  diagonalMeasurementA := dM A
  diagonalReparamInvariantA := dM_cov A
  pointMeasurementB u := (mq B (pq u)).postprocess (pa u)
  axisParallelMeasurementB := aM B
  axisParallelReparamInvariantB := aM_cov B
  diagonalMeasurementB := dM B
  diagonalReparamInvariantB := dM_cov B

theorem cerr {Q O : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype O] {x y : Q → Sd P → LowDegreeQuestion P (Kf P)}
    {f g : Q → LowDegreeAnswer P (Kf P) → O} (h : ∀ q t s a b, lowDegreeWin P en (x q t) (y q s) a b → f q a = g q b) :
    bipartiteConsError (φs ψ) (uniformDistribution Q) (fun q => postprocess (mq A (x q)).toSubMeas (f q)) (fun q => postprocess (mq B (y q)).toSubMeas (g q)) ≤
      𝔼 q, 𝔼 t, 𝔼 s, rw' A B ψ (x q t) (y q s) := by
  refine (cons_loss (φs ψ) (fun q => (mq A (x q)).postprocess (f q)) fun q => (mq B (y q)).postprocess (g q)).trans_le ?_
  simp only [loss_postL, loss_postR]
  exact expect_le_expect fun q _ => loss_le A B ψ (h q)

/-- Rejection of an unordered question pair. -/
def rs (x y : LowDegreeQuestion P (Kf P)) : ℝ := rw' A B ψ x y + rw' A B ψ y x

/-- Both orders of a line-point test. -/
theorem two_err {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (x : Q → Sd P → LowDegreeQuestion P (Kf P)) (u : Q → Point (pr P))
    (f : Q → LowDegreeAnswer P (Kf P) → Fq (pr P)) (h : ∀ q t s a b, lowDegreeWin P en (x q t) (pq (u q) s) a b → f q a = pa (u q) b) :
    bipartiteConsError (φs ψ) (uniformDistribution Q) (fun q => postprocess (mq A (x q)).toSubMeas (f q)) (fun q => postprocess (mq B (pq (u q))).toSubMeas (pa (u q))) +
      bipartiteConsError (φs ψ) (uniformDistribution Q) (fun q => postprocess (mq A (pq (u q))).toSubMeas (pa (u q))) (fun q => postprocess (mq B (x q)).toSubMeas (f q)) ≤
      𝔼 q, 𝔼 t, 𝔼 s, rs A B ψ (x q t) (pq (u q) s) := by
  refine (add_le_add (cerr A B ψ h) (cerr A B ψ (x := fun q => pq (u q)) (y := x) fun q s t a b h' => (h q t s b a (by rwa [win_symm])).symm)).trans_eq ?_
  simp only [rs, expect_add_distrib]
  exact congrArg _ (expect_congr rfl fun q _ => expect_comm ..)

theorem fail_le {δ : ℝ} (h : ∀ t t', tq (rw' A B ψ) t t' ≤ δ) : (us A B ψ hψ).lowIndividualDegreeFailureProbability ≤ (3 + 2 * P.m) / 3 * δ := by
  have h0 x y : 0 ≤ rs A B ψ x y := add_nonneg (loss_nonneg (ow_nonneg _ _ _ _ _)) (loss_nonneg (ow_nonneg _ _ _ _ _))
  have h1 t t' : tq (rs A B ψ) t t' ≤ 2 * δ := by
    simp only [tq, rs, expect_add_distrib]; exact (add_le_add (h t t') (h t' t)).trans_eq (two_mul δ).symm
  simp only [ProjStrat.lowIndividualDegreeFailureProbability, us, aM, dM, ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp]
  rw [← mul_add, ← sum_add_distrib]
  have t1 := (two_err A B ψ (fun (s : Point (pr P) × Fin (P.m + P.k)) => aq (decodePoint s.1) (ax s.2)) (fun s => s.1)
    (fun s a => aa ⟨s.1, s.2⟩ a zeroCoord) fun s t t' a b h => axis_ok h).trans ((expect_prod _).trans_le (axis_avg _ h0))
  have t2 j := (two_err A B ψ (fun (s : Point (pr P) × (Fin (j.val + 1) → Fq (pr P))) => dq (decodePoint s.1) (decodePoint (exd j s.2))) (fun s => s.1)
    (fun s a => da ⟨s.1, exd j s.2⟩ a zeroCoord) fun s t t' a b h => diag_ok h).trans_eq
    (ext_avg _ j)
  have t3 := (cerr A B ψ (x := pq) (y := pq) (f := pa) (g := pa) fun u t t' a b h => point_ok h).trans (point_avg _).le
  have t4 := (mul_le_mul_of_nonneg_left (sum_le_sum fun j (_ : j ∈ univ) => t2 j) (by positivity : (0 : ℝ) ≤ 1 / (P.m + P.k : ℕ))).trans (diag_avg _ h0)
  have t5 := mul_le_mul_of_nonneg_left (h1 .dline .point) (by positivity : (0 : ℝ) ≤ 2 * P.m)
  refine (div_le_div_of_nonneg_right (add_le_add (add_le_add (div_le_div_of_nonneg_right t1 (by norm_num)) t3) (div_le_div_of_nonneg_right t4 (by norm_num))) (by norm_num)).trans ?_
  push_cast
  linarith [h1 .aline .point, h1 .point .point, h .point .point]
end

section
section
open MvPolynomial
variable {K : Type} [Field K] {m k : ℕ}

/-- Exponents of the original and of the combining variables. -/
def xp (s : Fin (m + k) →₀ ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => s (Fin.castAdd k i.rev)
def yp (s : Fin (m + k) →₀ ℕ)  := Finsupp.equivFunOnFinite.symm fun r => s (Fin.natAdd m r)

/-- Coefficient of the `r`-th combining variable. -/
def gr [DecidableEq K] (h : MvPolynomial (Fin (m + k)) K) (r )  :=
  ∑ s ∈ h.support with yp s = Finsupp.single r 1, monomial (xp s) (h.coeff s)
/-- Restriction to a point in the original variables. -/
def sl (h : MvPolynomial (Fin (m + k)) K) (x : Fin m → K)  :=
  ∑ s ∈ h.support, monomial (yp s) (h.coeff s * ∏ i, x i ^ xp s i)

theorem coeff_sl [DecidableEq K] (h : MvPolynomial (Fin (m + k)) K) (x r) : (sl h x).coeff (Finsupp.single r 1) = eval x (gr h r) := by
  simp  [sl, gr, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [eval_monomial]

theorem eval_sl (h : MvPolynomial (Fin (m + k)) K) (x : Fin m → K) (y : Fin k → K) :
    eval y (sl h x) = eval (Fin.addCases (fun i => x i.rev) y) h := by
  rw [sl, map_sum, eval_eq']
  refine sum_congr rfl fun s _ => ?_
  rw [eval_monomial, Fin.prod_univ_add, mul_assoc]
  simp  [xp, yp]
  rw [← Equiv.prod_comp Fin.revPerm]; simp

theorem deg_sl {d } (h : MvPolynomial (Fin (m + k)) K) (hd : ∀ i, degreeOf i h ≤ d) (x) : (sl h x).totalDegree ≤ k * d := by
  refine totalDegree_finsetSum_le fun s hs => (totalDegree_monomial_le ..).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine (sum_le_card_nsmul _ _ d fun r _ => ?_).trans_eq (by simp)
  exact (monomial_le_degreeOf _ hs).trans (hd _)

theorem gr_mem [DecidableEq K] {d } (h : MvPolynomial (Fin (m + k)) K) (hd : ∀ i, degreeOf i h ≤ d) (r) : gr h r ∈ restrictDegree (Fin m) K d := by
  refine Submodule.sum_mem _ fun s hs => ?_
  intro t ht i
  rw [mem_singleton.1 (support_monomial_subset ht)]
  exact (monomial_le_degreeOf _ (mem_filter.1 hs).1).trans (hd _)

/-- Two different linear forms in the combining variables rarely agree with the same slice. -/
theorem agree [Fintype K] [DecidableEq K] {d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (h : MvPolynomial (Fin (m + k)) K) (hd : ∀ i, degreeOf i h ≤ d)
    (x : Fin m → K) (a : Fin k → K) (hne : (fun r => eval x (gr h r)) ≠ a) :
    𝔼 y : Fin k → K, (if eval (Fin.addCases (fun i => x i.rev) y) h = ∑ r, a r * y r then (1 : ℝ) else 0) ≤ k * d / Fintype.card K := by
  let p := sl h x - ∑ r, C (a r) * X r
  have hp : p ≠ 0 := fun h0 => hne (funext fun r => by
    have := congrArg (fun q  => q.coeff (Finsupp.single r 1)) h0
    simp [p, coeff_sl] at this
    grind)
  have hdeg : p.totalDegree ≤ k * d := (totalDegree_sub _ _).trans (max_le (deg_sl h hd x)
    ((totalDegree_finsetSum_le fun r _ => (totalDegree_mul _ _).trans (by simp)).trans (Nat.mul_pos hk hd1)))
  have h1 := schwartz_zippel_totalDegree hp univ
  have h2 : (#{f : Fin k → K | eval f p = 0}) / (Fintype.card K) ^ k ≤ (p.totalDegree : ℝ) / Fintype.card K := by
    have := (NNRat.cast_le (K := ℝ)).2 h1
    simp_all
  have h3 y : eval (Fin.addCases (fun i => x i.rev) y) h = ∑ r, a r * y r ↔ eval y p = 0 := by
    grind [map_sum, eval_C, eval_X, eval_sl]
  simp  [h3, Fintype.expect_eq_sum_div_card]
  refine h2.trans ?_
  gcongr; exact_mod_cast hdeg
end
variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- Components of a combined polynomial. -/
def tup (h : MIPStarRE.LDT.Polynomial (pr P)) : LowDegreePolynomialTuple P (Kf P) := fun r => ⟨gr h.poly r, gr_mem h.poly h.lowIndividualDegree r⟩

/-- Value of a combined polynomial at separated coordinates. -/
def pv (h : MIPStarRE.LDT.Polynomial (pr P)) (x : Fin P.m → Kf P) (y : Fin P.k → Kf P) : Kf P :=
  MvPolynomial.eval (Fin.addCases (fun i => x i.rev) y) h.poly

theorem poly_eval (h : MIPStarRE.LDT.Polynomial (pr P)) (u : Point (pr P)) : h u = (en (P := P)) (pv h (px (decodePoint u)) (py (decodePoint u))) := by
  change (en (P := P)) (MvPolynomial.eval (decodePoint u) h.poly) = _
  refine congrArg _ (congrArg (fun f => MvPolynomial.eval f h.poly) (funext fun i => ?_))
  refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> simp [px, py]
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q]

/-- Reading combined values at random coefficients loses at most the collision probability. -/
theorem recover_tup {A : Type} [Fintype A] {w : (Fin P.m → Kf P) → A → MIPStarRE.LDT.Polynomial (pr P) → ℝ} (hw : ∀ x a h, 0 ≤ w x a h)
    (h1 : ∀ x, ∑ a, ∑ h, w x a h = 1) (f : A → Fin P.k → Kf P) :
    𝔼 x, loss (w x) (fun a h => f a = evalLowDegreePolynomialTuple x (tup h)) ≤
      𝔼 u : Point (pr P), loss (w (px (decodePoint u))) (fun a h => en (cb (py (decodePoint u)) (f a)) = h u) + P.k * P.d / P.q := by
  refine (recover w hw h1 _ (fun x y a h => cb y (f a) = pv h x y) (c := P.k * P.d / P.q) (by positivity) fun x a h hne => ?_).trans_eq ?_
  · have := agree P.hk P.hd h.poly h.lowIndividualDegree x (f a) (Ne.symm hne)
    rw [show Fintype.card (Kf P) = P.q by rw [Fintype.card_congr en, Fintype.card_fin]] at this
    refine le_trans (le_of_eq ?_) this
    exact expect_congr rfl fun y _ => by simp only [cb, pv, eq_comm]; congr
  · rw [← expect_pe]
    simp only [poly_eval, EmbeddingLike.apply_eq_iff_eq]
end

section
variable {P : LowDegreeParams} [FieldModel.{0} P.q] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) I) (B : LowDegreeQuestion P (Kf P) → POVM (LowDegreeAnswer P (Kf P)) J)
  (ψ : EuclideanSpace ℂ (I × J)) (hψ : ‖ψ‖ = 1)

theorem loss_swap {A B : Type} [Fintype A] [Fintype B] (w : A → B → ℝ) {r : A → B → Prop} {r' : B → A → Prop} (h : ∀ a b, r a b ↔ r' b a) :
    loss w r = loss (fun b a => w a b) r' := by
  obtain rfl : r = fun a b => r' b a := funext₂ fun _ _ => propext (h _ _)
  exact sum_comm

theorem mq_comp (x : LowDegreeQuestion P (Kf P)) (a) : (A x).effect a = (inc I (LowDegreeAnswer P (Kf P)))ᴴ * (mq A fun _ => x).outcome a * inc I (LowDegreeAnswer P (Kf P)) := by
  rw [mq, mA_comp]
  exact (averageOperatorOverDistribution_const_of_isProbability _ (uniformDistribution_isProbability (Sd P)) _).symm

/-- Global polynomial measurement of one player. -/
def gm (I : Type) [Fintype I] [DecidableEq I] (G : ProjMeas (MIPStarRE.LDT.Polynomial (pr P)) (I ⊕ I × LowDegreeAnswer P (Kf P))) : LowDegreePolynomialPOVM P (Kf P) I :=
  cps (G.postprocess tup) (inc I _) inc_inc

theorem pe_pt (x : LowDegreeQuestion P (Kf P)) (a) : postprocessEffect (A x) (lowDegreePointValuesOrZero (P := P) (K := Kf P)) a =
    (inc I (LowDegreeAnswer P (Kf P)))ᴴ * ((mq A fun _ => x).postprocess (lowDegreePointValuesOrZero (P := P) (K := Kf P))).outcome a * inc I (LowDegreeAnswer P (Kf P)) :=
  post_comp _ _ _ (mq_comp A x) _ _

theorem pe_gm (G : ProjMeas (MIPStarRE.LDT.Polynomial (pr P)) (I ⊕ I × LowDegreeAnswer P (Kf P))) (u : Fin P.m → Kf P) (a) : postprocessEffect (gm I G) (evalLowDegreePolynomialTuple (P := P) u) a =
    (inc I (LowDegreeAnswer P (Kf P)))ᴴ * ((G.postprocess (tup (P := P))).postprocess (evalLowDegreePolynomialTuple (P := P) u)).outcome a * inc I (LowDegreeAnswer P (Kf P)) :=
  post_comp _ _ _ (fun _ => rfl) _ _

include hψ in
theorem ld_plain {η : ℝ} (GA GB)
    (h1 : 𝔼 u : Point (pr P), loss (wt (φs ψ) (mq A (pq u)) GB) (fun a h => pa u a = h u) ≤ η)
    (h2 : 𝔼 u : Point (pr P), loss (wt (φs ψ) GA (mq B (pq u))) (fun h b => h u = pa u b) ≤ η) (h3 : loss (wt (φs ψ) GA GB) Eq ≤ η) :
    consistencyDefect (PMF.uniformOfFintype (Fin P.m → Kf P)) (fun u a => postprocessEffect (A (lowDegreePointQuestion P u)) lowDegreePointValuesOrZero a)
        (fun u a => postprocessEffect (gm J GB) (evalLowDegreePolynomialTuple u) a) ψ ≤ η + P.k * P.d / P.q ∧
      consistencyDefect (PMF.uniformOfFintype (Fin P.m → Kf P)) (fun u a => postprocessEffect (gm I GA) (evalLowDegreePolynomialTuple u) a)
          (fun u a => postprocessEffect (B (lowDegreePointQuestion P u)) lowDegreePointValuesOrZero a) ψ ≤ η + P.k * P.d / P.q ∧
      consistencyDefect (PMF.uniformOfFintype Unit) (fun _ g => (gm I GA).effect g) (fun _ g => (gm J GB).effect g) ψ ≤ η + P.k * P.d / P.q := by
  have hs {A B : Type} [Fintype A] [Fintype B] (M : ProjMeas A _) (N : ProjMeas B _) : ∑ a, ∑ b, wt (φs (P := P) ψ) M N a b = 1 :=
    (wt_sum ..).trans (ev_one_of_isNormalized _ (qs_norm ((kv_norm _ _ inc_inc inc_inc _).trans hψ)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [pe_pt, pe_gm]
    refine (cdef ψ _ _ (fun u => (mq A fun _ => lowDegreePointQuestion P u).postprocess _) fun u => (GB.postprocess tup).postprocess _).trans_le ?_
    simp only [loss_postL, loss_postR]
    exact (recover_tup (fun x => wt_nonneg _ _ _) (fun x => hs _ _) _).trans (by gcongr; exact h1)
  · simp only [pe_pt, pe_gm]
    refine (cdef ψ _ _ (fun u => (GA.postprocess tup).postprocess _) fun u => (mq B fun _ => lowDegreePointQuestion P u).postprocess _).trans_le ?_
    simp only [loss_postL, loss_postR]
    refine le_trans (le_of_eq ?_) ((recover_tup (w := fun x b h => wt (φs ψ) GA (mq B fun _ => lowDegreePointQuestion P x) h b) (fun x b h => wt_nonneg _ _ _ _ _)
      (fun x => sum_comm.trans (hs _ _)) lowDegreePointValuesOrZero).trans (add_le_add_left (le_trans (le_of_eq ?_) h2) _))
    · exact expect_congr rfl fun x _ => loss_swap _ fun _ _ => eq_comm
    · exact expect_congr rfl fun u _ => (loss_swap _ fun _ _ => eq_comm).symm
  · refine (cdef ψ _ _ (fun _ => GA.postprocess tup) fun _ => GB.postprocess tup).trans_le ?_
    simp only [loss_postL, loss_postR, Fintype.expect_const]
    exact (loss_mono (wt_nonneg _ _ _) fun _ _ h => congrArg tup h).trans (h3.trans (le_add_of_nonneg_right (by positivity)))
end

/-- Auxiliary sampling parameter of the upstream theorem. -/
def kk (P : LowDegreeParams)  := 2560000 * (P.m + P.k) ^ 2 * (P.m * P.d)

theorem ld_error (P ) {ε : ℝ} (hε : 0 < ε) :
    Test.mainFormalError (pr P) (kk P) (15 * P.m * ε) + P.k * P.d / P.q ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k := by
  have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast P.hd
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast P.hk
  have hq : (1 : ℝ) ≤ P.q := by obtain ⟨r, -, h⟩ := P.hq; rw [h]; exact_mod_cast Nat.one_le_two_pow
  simp only [Test.mainFormalError, deltaLd, kk, Real.rpow_eq_pow]
  push_cast
  generalize (P.m : ℝ) = m at *; generalize (P.d : ℝ) = d at *; generalize (P.k : ℝ) = k at *; generalize (P.q : ℝ) = q at *
  have h1 : (15 * m * ε) ^ (1 / 40000 : ℝ) ≤ 15 * m * ε ^ (1 / 40000 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hε.le]; gcongr; grind [Real.rpow_le_self_of_one_le]
  have h2 : (d / q) ^ (1 / 40000 : ℝ) ≤ d * q ^ (-(1 / 40000) : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]; gcongr
    grind [Real.rpow_le_self_of_one_le]
  have h3 : k * d / q ≤ k * d * q ^ (-(1 / 40000) : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]; gcongr; norm_num
  have h4 : Real.exp (-(2560000 * (m + k) ^ 2 * (m * d) / (2560000 * (m + k) ^ 2))) ≤ 2 ^ (-(1 / 40000 * (m * d))) := by
    rw [mul_div_cancel_left₀ _ (by positivity), Real.rpow_def_of_pos two_pos]
    gcongr
    nlinarith [Real.log_two_lt_d9, mul_pos (zero_lt_one.trans_le hm) (zero_lt_one.trans_le hd)]
  have hN : 1 ≤ d * m * k := by bound
  have h5 : (d * m * k) ^ 11 ≤ (d * m * k) ^ (10 ^ 23 : ℝ) := by
    rw [← Real.rpow_natCast]; bound
  have p1 := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hd)
  have p2 := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hk)
  have p3 := mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hk)
  have p4 := mul_nonneg p1 (sub_nonneg.2 hk)
  have h6 : m + k ≤ 2 * (d * m * k) := by linarith
  have h7 : m * d ≤ d * m * k := by linarith
  have h10 : k * d ≤ d * m * k := by linarith
  generalize d * m * k = N at *
  have hx : 0 ≤ ε ^ (1 / 40000 : ℝ) := by positivity
  have hy : 0 ≤ q ^ (-(1 / 40000) : ℝ) := by positivity
  have hz : (0 : ℝ) ≤ 2 ^ (-(1 / 40000 * (m * d))) := by positivity
  generalize ε ^ (1 / 40000 : ℝ) = x at *; generalize q ^ (-(1 / 40000) : ℝ) = y at *; generalize (2 : ℝ) ^ (-(1 / 40000 * (m * d))) = z at *
  calc _ ≤ 100000 * (2560000 * (2 * N) ^ 2 * N) ^ 2 * (2 * N) ^ 4 * (15 * N * x + N * y + N * z) + N * y := by
        gcongr
        · nlinarith
        · nlinarith
        · exact h4.trans (by nlinarith)
        · exact h3.trans (by gcongr)
    _ ≤ 10 ^ 23 * N ^ 11 * (x + y + z) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hN (by norm_num : 11 ≠ 0)) hy, mul_nonneg (pow_nonneg (zero_le_one.trans hN) 11) hx, mul_nonneg (pow_nonneg (zero_le_one.trans hN) 11) hy, mul_nonneg (pow_nonneg (zero_le_one.trans hN) 11) hz]
    _ ≤ _ := by gcongr

/-- The value of a game with uniformly sampled seeds is one minus the average loss. -/
theorem value_loss {X Y A B α : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Fintype α] [Nonempty α] (S : Strategy X Y A B) (G : Game X Y A B) (f : α → X × Y) (hf : G.μ = (PMF.uniformOfFintype α).map f) :
    𝔼 s, loss (S.outcomeWeight (f s).1 (f s).2) (fun a b => G.decide (f s).1 (f s).2 a b) = 1 - S.value G := by
  have h1 x y : ∑ a, ∑ b, S.outcomeWeight x y a b = 1 := by
    simp only [Strategy.outcomeWeight, ← ev_qs]
    refine (ev_sums _ _ _ _ _).symm.trans ?_
    rw [(S.alice x).sum_eq_one, (S.bob y).sum_eq_one, opTensor, kronecker, one_kronecker_one, ev_one_of_isNormalized _ (qs_norm S.ψ_norm)]
  rw [Strategy.value, hf, expect_map f fun xy => ∑ a, ∑ b, if G.decide xy.1 xy.2 a b then S.outcomeWeight xy.1 xy.2 a b else 0,
    ← Fintype.expect_const (ι := α) (1 : ℝ), ← expect_sub_distrib]
  refine expect_congr rfl fun s _ => ?_
  rw [← h1 (f s).1 (f s).2, loss, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by split_ifs <;> simp

section
variable {P : LowDegreeParams}

theorem ld_model [FieldModel.{0} P.q] {ε : ℝ} (hε : 0 < ε) (S : LowDegreeStrategy P (Kf P)) (hS : 1 - ε ≤ S.value (lowDegreeGame P en)) :
    ∃ GA : LowDegreePolynomialPOVM P (Kf P) S.ιA, ∃ GB : LowDegreePolynomialPOVM P (Kf P) S.ιB,
      ldPointPolynomialDefect P S GB ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k ∧
      ldPolynomialPointDefect P S GA ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k ∧
      ldPolynomialPolynomialDefect P S GA GB ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k := by
  have hw x y : ow S.alice S.bob S.ψ x y = S.outcomeWeight x y := funext₂ fun _ _ => ev_qs _ _
  have h1 := value_loss S (lowDegreeGame P en) _ rfl
  have h0 x y : 0 ≤ rw' S.alice S.bob S.ψ x y := loss_nonneg (ow_nonneg _ _ _ _ _)
  have ht t t' : tq (rw' S.alice S.bob S.ψ) t t' ≤ 9 * ε := by
    simp only [← hw] at h1
    rw [expect_prod, Fintype.expect_eq_sum_div_card] at h1
    have h2 := single_le_sum (f := fun s : LowDegreeType × LowDegreeType => tq (rw' S.alice S.bob S.ψ) s.1 s.2) (fun _ _ => expect_nonneg fun _ _ => h0 _ _) (mem_univ (t, t'))
    have h3 := h1.trans_le (by linarith : _ ≤ ε)
    rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h3
    exact (h2.trans h3).trans_eq (by rw [show Fintype.card (LowDegreeType × LowDegreeType) = 9 from rfl]; push_cast; ring)
  have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
  obtain ⟨GA, GB, h1, h2, h3⟩ := Test.mainFormal (pr P) (us S.alice S.bob S.ψ S.ψ_norm) (15 * P.m * ε)
    ((fail_le _ _ _ _ ht).trans (by nlinarith)) (kk P)
    (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) _)) (Nat.le_mul_of_pos_left _ P.hm))
    (by have := P.hm; have := P.hd; unfold kk; positivity)
  have e1 := (cons_loss (φs S.ψ) (fun u => (mq S.alice (pq u)).postprocess (pa u)) fun u => GB.postprocess fun h => h u).symm.trans_le h1.offDiagonalBound
  have e2 := (cons_loss (φs S.ψ) (fun u => GA.postprocess fun h => h u) fun u => (mq S.bob (pq u)).postprocess (pa u)).symm.trans_le h2.offDiagonalBound
  have e3 := (cons_loss (φs S.ψ) (fun _ : Unit => GA) fun _ => GB).symm.trans_le h3.offDiagonalBound
  simp only [loss_postL, loss_postR, Fintype.expect_const] at e1 e2 e3
  obtain ⟨d1, d2, d3⟩ := ld_plain S.alice S.bob S.ψ S.ψ_norm GA GB e1 e2 e3
  exact ⟨_, _, d1.trans (ld_error P hε), d2.trans (ld_error P hε), d3.trans (ld_error P hε)⟩

theorem ld_field (F : FixedFieldModel P.q) {ε : ℝ} (hε : 0 < ε) (S : LowDegreeStrategy P F.K)
    (hS : 1 - ε ≤ S.value (lowDegreeGame P (binaryRepresentation F))) :
    ∃ GA : LowDegreePolynomialPOVM P F.K S.ιA, ∃ GB : LowDegreePolynomialPOVM P F.K S.ιB,
      ldPointPolynomialDefect P S GB ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k ∧
      ldPolynomialPointDefect P S GA ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k ∧
      ldPolynomialPolynomialDefect P S GA GB ≤ deltaLd (10 ^ 23) (1 / 40000) ε P.q P.m P.d P.k :=
  letI := F.toFieldModel
  ld_model hε S hS

/-- Compact form of paper `lem:ld-soundness`. -/
theorem exists_ld_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ (P : LowDegreeParams) (ε : ℝ), 0 < ε →
        ∀ S : LowDegreeStrategy P (MIPStarRE.QPBT.fixedFieldModel P.q
            P.is_admissible_size).K,
          S.IsProjective →
          1 - ε ≤ S.value (lowDegreeGame P
            (MIPStarRE.QPBT.binaryRepresentation
              (MIPStarRE.QPBT.fixedFieldModel P.q
                P.is_admissible_size))) →
          ∃ GA : LowDegreePolynomialPOVM P
              (MIPStarRE.QPBT.fixedFieldModel P.q
                P.is_admissible_size).K S.ιA,
            ∃ GB : LowDegreePolynomialPOVM P
                (MIPStarRE.QPBT.fixedFieldModel P.q
                  P.is_admissible_size).K S.ιB,
              ldPointPolynomialDefect P S GB ≤
                  deltaLd a b ε P.q P.m P.d P.k ∧
                ldPolynomialPointDefect P S GA ≤
                  deltaLd a b ε P.q P.m P.d P.k ∧
                ldPolynomialPolynomialDefect P S GA GB ≤
                  deltaLd a b ε P.q P.m P.d P.k :=
  ⟨10 ^ 23, 1 / 40000, by norm_num, by norm_num, by norm_num, fun _ _ hε S _ => ld_field _ hε S⟩
end

end

end MIPStarRE.QPBT.Palomar
