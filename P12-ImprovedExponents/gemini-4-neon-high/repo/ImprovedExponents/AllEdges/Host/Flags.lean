module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.InstanceFacts
public import ImprovedExponents.AllEdges.Task

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

section Generic

variable (acc hit : ℕ → Bool) (idx : ℕ → ℕ)

def aePair (F : List ℤ) (i : ℕ) : List ℤ :=
  if acc i = true ∧ F.getD (idx i) 0 = 0 then F.set (idx i) (bit (hit i)) else F

def aeStep (F : List ℤ) : ℕ → List ℤ
  | 0 => F
  | i + 1 => aePair acc hit idx (aeStep F i) i

def aeExec (F : List ℤ) (i : ℕ) : Bool :=
  acc i && decide ((aeStep acc hit idx F i).getD (idx i) 0 = 0)

def aeExecs (F : List ℤ) (w : ℕ) : ℕ := ((List.range w).filter (aeExec acc hit idx F)).length

def ones (F : List ℤ) : ℕ := F.countP fun x => decide (x ≠ 0)

variable {acc hit idx}

@[simp] theorem aeStep_zero (F : List ℤ) : aeStep acc hit idx F 0 = F := rfl

@[simp] theorem aeStep_succ (F : List ℤ) (i : ℕ) :
    aeStep acc hit idx F (i + 1) = aePair acc hit idx (aeStep acc hit idx F i) i := rfl

@[simp] theorem length_aeStep (F : List ℤ) (i : ℕ) :
    (aeStep acc hit idx F i).length = F.length := by
  induction i with
  | zero => rfl
  | succ i ih => unfold aeStep aePair; split_ifs <;> simp [ih]

theorem getD_set_ne (F : List ℤ) {j q : ℕ} (hne : j ≠ q) (x : ℤ) :
    (F.set j x).getD q 0 = F.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, hne]

theorem getD_set_self (F : List ℤ) {j : ℕ} (hj : j < F.length) (x : ℤ) :
    (F.set j x).getD j 0 = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, hj]

theorem aeExecs_succ (F : List ℤ) (w : ℕ) :
    aeExecs acc hit idx F (w + 1) =
      aeExecs acc hit idx F w + if aeExec acc hit idx F w then 1 else 0 := by
  simp only [aeExecs, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

theorem aeStep_getD {F : List ℤ} {q : ℕ} (hq : q < F.length) (i : ℕ) :
    (aeStep acc hit idx F i).getD q 0 =
      if F.getD q 0 = 0 then
        bit (decide (∃ j < i, idx j = q ∧ acc j = true ∧ hit j = true))
      else F.getD q 0 := by
  induction i with
  | zero => simp [aeStep, bit]
  | succ i ih =>
    have hex : (∃ j < i + 1, idx j = q ∧ acc j = true ∧ hit j = true) ↔
        (∃ j < i, idx j = q ∧ acc j = true ∧ hit j = true) ∨
          (idx i = q ∧ acc i = true ∧ hit i = true) := by
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    rw [aeStep_succ, aePair]
    by_cases hpq : idx i = q
    · rw [hpq]
      have hlen : q < (aeStep acc hit idx F i).length := by rwa [length_aeStep]
      split_ifs with h0 hF hF
      · rw [getD_set_self _ hlen]; simp only [ih, hF, ↓reduceIte, bit, ite_eq_right_iff,
          one_ne_zero, imp_false, Bool.not_eq_true, decide_eq_false_iff_not] at h0
        congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, hex]; simp [h0.1, h0.2, hpq]
      · rw [ih, ite_eq_right hF] at h0; exact absurd h0.2 hF
      · simp only [ih, hF, ↓reduceIte, bit, ite_eq_right_iff, one_ne_zero, imp_false,
          Bool.not_eq_true, decide_eq_false_iff_not, not_and_or, not_not] at h0
        simp only [ih, hF, ↓reduceIte, hex]; congr 1; rw [decide_eq_decide]
        exact ⟨Or.inl, by rintro (h | ⟨-, ha, -⟩); exacts [h, h0.resolve_left (by simp [ha])]⟩
      · rw [ih, ite_eq_right hF]
    · simp only [hex, hpq, false_and, or_false]
      by_cases h0 : acc i = true ∧ (aeStep acc hit idx F i).getD (idx i) 0 = 0
      · rw [ite_eq_left h0, getD_set_ne _ hpq, ih]
      · rw [ite_eq_right h0, ih]

theorem aeExecs_add_ones_le (F : List ℤ) {w : ℕ} (hidx : ∀ i < w, idx i < F.length) :
    aeExecs acc hit idx F w + ones F ≤
      failsUpto acc hit w + ones (aeStep acc hit idx F w) := by
  induction w with
  | zero => simp [aeExecs, failsUpto]
  | succ w ih =>
    have hidx' : idx w < (aeStep acc hit idx F w).length := by
      rw [length_aeStep]; exact hidx w (Nat.lt_succ_self w)
    have hstep : (if aeExec acc hit idx F w then 1 else 0) + ones (aeStep acc hit idx F w) ≤
        (if acc w && !hit w then 1 else 0) + ones (aeStep acc hit idx F (w + 1)) := by
      rw [aeStep_succ, aePair]; unfold aeExec ones
      by_cases h0 : acc w = true ∧ (aeStep acc hit idx F w).getD (idx w) 0 = 0
      · rw [ite_eq_left h0, List.countP_set hidx', ← List.getD_eq_getElem _ 0 hidx', h0.2]
        cases hit w
        · simp [h0.1, bit]
        · simp [h0.1, bit]; omega
      · rw [ite_eq_right h0]; simp only [Bool.and_eq_true, decide_eq_true_eq, h0, ite_false, zero_add]
        exact Nat.le_add_left _ _
    rw [aeExecs_succ, failsUpto_succ]
    have := ih fun i hi => hidx i (by omega)
    omega

theorem aeStep_congr {acc' hit' : ℕ → Bool} {idx' : ℕ → ℕ} (F : List ℤ) {w : ℕ}
    (h : ∀ i < w, acc i = acc' i ∧ hit i = hit' i ∧ idx i = idx' i) :
    aeStep acc hit idx F w = aeStep acc' hit' idx' F w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    obtain ⟨ha, hh, hi⟩ := h w (Nat.lt_succ_self w)
    rw [aeStep_succ, aeStep_succ, ih fun i hi => h i (by omega), aePair, aePair, ha, hh, hi]

theorem aeExecs_congr {acc' hit' : ℕ → Bool} {idx' : ℕ → ℕ} (F : List ℤ) {w : ℕ}
    (h : ∀ i < w, acc i = acc' i ∧ hit i = hit' i ∧ idx i = idx' i) :
    aeExecs acc hit idx F w = aeExecs acc' hit' idx' F w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    obtain ⟨ha, hh, hi⟩ := h w (Nat.lt_succ_self w)
    rw [aeExecs_succ, aeExecs_succ, ih fun i hi => h i (by omega), aeExec, aeExec, ha, hi,
      aeStep_congr F fun i hi => h i (by omega)]

end Generic

namespace HostData

variable (X : HostData)

def pairIdx (t i : ℕ) : ℕ := X.rowOf t i * X.n + X.colOf t i

def flagsStep (t : ℕ) (F : List ℤ) (i : ℕ) : List ℤ := aeStep (X.acc t) (X.hit t) (X.pairIdx t) F i

def execsAEUpto (t : ℕ) (F : List ℤ) (w : ℕ) : ℕ := aeExecs (X.acc t) (X.hit t) (X.pairIdx t) F w

def flagsAt : ℕ → List ℤ
  | 0 => List.replicate (X.n * X.n) 0
  | t + 1 => X.flagsStep t (flagsAt t) (X.w t)

def execsAE (t : ℕ) : ℕ := X.execsAEUpto t (X.flagsAt t) (X.w t)

@[simp] theorem length_flagsAt (t : ℕ) : (X.flagsAt t).length = X.n * X.n := by
  induction t with
  | zero => simp [flagsAt]
  | succ t ih => simp [flagsAt, flagsStep, ih]

theorem pairIdx_eq {t i : ℕ} (hi : i < X.w t) :
    X.pairIdx t i = (X.WI t).getD i 0 * X.n + (X.WJ t).getD i 0 := by
  rw [pairIdx, getD_WI hi, getD_WJ hi]

theorem flagsAt_m (hv : X.Valid) :
    X.flagsAt X.m = ImprovedExponents.AllEdges.aeFlags X.n X.AB X.BC X.AC := by
  have hget : ∀ T {q}, q < X.n * X.n → (X.flagsAt T).getD q 0 =
      bit (decide (∃ t < T, ∃ i < X.w t, X.pairIdx t i = q ∧ X.acc t i = true ∧
        X.hit t i = true)) := by
    intro T q hq
    induction T with
    | zero => simp [flagsAt, List.getD_eq_getElem?_getD, hq, bit]
    | succ T ih =>
      have hex : (∃ t < T + 1, ∃ i < X.w t, X.pairIdx t i = q ∧ X.acc t i = true ∧
          X.hit t i = true) ↔
          (∃ t < T, ∃ i < X.w t, X.pairIdx t i = q ∧ X.acc t i = true ∧ X.hit t i = true) ∨
            (∃ i < X.w T, X.pairIdx T i = q ∧ X.acc T i = true ∧ X.hit T i = true) := by
        simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
      rw [flagsAt, flagsStep, aeStep_getD (by rw [length_flagsAt]; exact hq), ih]
      simp only [bit, hex, decide_eq_true_eq]
      by_cases hprev : ∃ t < T, ∃ i < X.w t, X.pairIdx t i = q ∧ X.acc t i = true ∧
          X.hit t i = true <;> simp [hprev]
  apply List.ext_getElem (by simp)
  intro q hq _
  rw [← List.getD_eq_getElem _ 0 hq, ← List.getD_eq_getElem _ 0 (by simpa using hq)]
  rw [length_flagsAt] at hq
  have ha := Nat.div_lt_of_lt_mul' hq; have hb := Nat.mod_lt_of_lt_mul hq
  have hdm := Nat.div_add_mod' q X.n
  rw [hget X.m hq, ← hdm, ImprovedExponents.AllEdges.aeFlags_getD_eq_bit_scanHit _ _ _ ha hb, hdm]
  congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [scanHit, List.any_eq_true, List.mem_range, decide_eq_true_eq, Nat.add_zero, hdm]
  constructor
  · rintro ⟨t, ht, i, hi, hpq, -, hhit⟩
    obtain ⟨c, hc, hzero⟩ := (hit_iff hi).1 hhit
    have := hv.piece_le ht; have hcol := hv.colOf_lt ht hi
    refine ⟨X.c0 t + c, by omega, ?_⟩
    rw [sumAt, show X.rowOf t i = q / X.n by rw [← hpq, pairIdx, Nat.mul_add_div_of_lt hcol],
      show X.colOf t i = q % X.n by rw [← hpq, pairIdx, Nat.mul_add_mod_of_lt hcol], hdm] at hzero
    exact hzero
  · rintro ⟨c, hc, hzero⟩
    obtain ⟨t, ht, i, hi, hrow, hcol, c', hc', rfl⟩ := hv.exists_query ha hb hc
    refine ⟨t, ht, i, hi, by rw [pairIdx, hrow, hcol, hdm],
      (acc_iff hv ht hi).2 ⟨c', hc', by rw [sumAt, hrow, hcol, hdm, hzero]; exact dvd_zero _⟩,
      (hit_iff hi).2 ⟨c', hc', by rw [sumAt, hrow, hcol, hdm]; exact hzero⟩⟩

theorem sum_execsAE_le (hv : X.Valid) :
    ∑ t ∈ Finset.range X.m, X.execsAE t ≤ ∑ t ∈ Finset.range X.m, X.fails t + X.n * X.n := by
  have key : ∀ T ≤ X.m, ∑ t ∈ Finset.range T, X.execsAE t + ones (X.flagsAt 0) ≤
      ∑ t ∈ Finset.range T, X.fails t + ones (X.flagsAt T) := by
    intro T; induction T with
    | zero => simp
    | succ T ih =>
      intro hT
      have hstep : X.execsAE T + ones (X.flagsAt T) ≤ X.fails T + ones (X.flagsAt (T + 1)) :=
        aeExecs_add_ones_le (X.flagsAt T) fun i hi => by
          rw [length_flagsAt]; exact Nat.mul_add_lt_mul (hv.rowOf_lt (by omega) hi)
            (hv.colOf_lt (by omega) hi)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; have := ih (by omega); omega
  have hle : ones (X.flagsAt X.m) ≤ X.n * X.n := by
    simpa [ones, length_flagsAt] using List.countP_le_length (l := X.flagsAt X.m)
      (p := fun x : ℤ => decide (x ≠ 0))
  have := key X.m le_rfl; omega

end HostData

end Light.Sec3
