module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Tactics
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def emodTable : Stmt :=
  .while (v 5 ≤' v 3) (.store (v 2 +' v 4) (v 5) ;; .set 4 (v 4 +' k 1) ;; .set 5 (v 5 +' v 5))

def emodReduce : Stmt :=
  .while (k 0 <' v 4)
    (.set 4 (v 4 -' k 1) ;; .ite (M (v 2 +' v 4) ≤' v 3) (.set 3 (v 3 -' M (v 2 +' v 4))) .skip)

def emodSign : Stmt :=
  .ite (v 0 <' k 0) (.ite (v 3 =' k 0) (.set 0 (k 0)) (.set 0 (v 1 -' v 3))) (.set 0 (v 3))

def emodBody : Stmt :=
  .ite (v 0 <' k 0) (.set 3 (k 0 -' v 0)) (.set 3 (v 0)) ;;
  .set 4 (k 0) ;; .set 5 (v 1) ;; emodTable ;; emodReduce ;; emodSign

def emodRounds (a M : ℕ) : ℕ := Nat.size (a / M)
@[simp] def emodTime (a M : ℕ) : ℕ := 43 * emodRounds a M + 34

theorem mul_two_pow_le_iff {a M i : ℕ} (hM : 1 ≤ M) : M * 2 ^ i ≤ a ↔ i < emodRounds a M := by
  rw [emodRounds, Nat.lt_size, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]

theorem emodRounds_le {a M V : ℕ} (ha : a ≤ V) : emodRounds a M ≤ Nat.log 2 (V + 1) + 1 := by
  rw [emodRounds, Nat.size_le]
  exact ((Nat.div_le_self _ _).trans_lt (by omega : a < V + 1)).trans (Nat.lt_pow_succ_log_self (by norm_num) _)

namespace Emod

structure Pre (lim : Limits) (Mo V fr : ℕ) : Prop where
  mod_pos : 1 ≤ Mo
  space : (lim.space : ℤ) ≤ lim.word
  word : (4 * V + 4 * Mo + 16 : ℤ) ≤ lim.word
  free : fr + (Nat.log 2 (V + 1) + 2) ≤ lim.space

theorem _root_.Light.emod_meets {p Mo V fr : ℕ} {μ : ℕ → ℤ} {x : ℤ}
    (hp : P[p]? = some emodBody) (F : Pre lim Mo V fr) (hx : |x| ≤ (V : ℤ)) :
    Meets lim P p d [x, Mo, fr] μ (emodTime x.natAbs Mo) fun r μ' =>
      r = x % (Mo : ℤ) ∧ Kept μ μ' fr := by
  light_facts F
  have hax : ((x.natAbs : ℕ) : ℤ) = |x| := Int.natCast_natAbs x
  have haV : x.natAbs ≤ V := by omega
  refine .of_body hp ?_; unfold emodTime
  generalize x.natAbs = a at hax haV ⊢
  have hK : emodRounds a Mo ≤ Nat.log 2 (V + 1) + 1 := emodRounds_le haV
  have hgt : a < Mo * 2 ^ emodRounds a Mo := not_le.1 fun h =>
    absurd ((mul_two_pow_le_iff F.mod_pos).1 h) (lt_irrefl _)
  have tail : Ends lim P d (.set 4 (k 0) ;; .set 5 (v 1) ;; emodTable ;; emodReduce ;; emodSign)
      ⟨frame [x, Mo, fr, a], μ⟩ (43 * emodRounds a Mo + 26) fun σ' =>
      σ'.loc 0 = x % (Mo : ℤ) ∧ Kept μ σ'.mem fr := by
    refine Ends.setToThen (0 : ℕ) (Ends.setToThen (Mo : ℕ) ?_)
    -- table
    have htab : Ends lim P d emodTable ⟨frame [x, Mo, fr, a, 0, Mo], μ⟩ (19 * emodRounds a Mo + 6)
        fun σ' => ∃ μ', σ' = ⟨frame [x, Mo, fr, a, emodRounds a Mo, ((Mo * 2 ^ emodRounds a Mo : ℕ) : ℤ)], μ'⟩ ∧
          (∀ j < emodRounds a Mo, μ' (fr + j) = ((Mo * 2 ^ j : ℕ) : ℤ)) ∧ Kept μ μ' fr := by
      refine Ends.whileConst (fun i σ => ∃ μ',
        σ = ⟨frame [x, Mo, fr, a, i, ((Mo * 2 ^ i : ℕ) : ℤ)], μ'⟩ ∧
        (∀ j < i, μ' (fr + j) = ((Mo * 2 ^ j : ℕ) : ℤ)) ∧ Kept μ μ' fr)
        (emodRounds a Mo) 13 ⟨μ, by simp, fun _ hj => absurd hj (by omega), fun _ _ => rfl⟩ ?_ ?_ (by simp; omega)
      · rintro i _ hi ⟨μ', rfl, tab, below⟩
        have hle : Mo * 2 ^ i ≤ a := (mul_two_pow_le_iff F.mod_pos).2 hi
        rw [show Mo * 2 ^ (i + 1) = Mo * 2 ^ i + Mo * 2 ^ i by ring]
        generalize ht : Mo * 2 ^ i = t at hle
        refine ⟨by light_side, by simp; omega, ?_⟩
        light_store (fr + i) t; light_set (i + 1 : ℕ); light_set (t + t : ℕ)
        refine ⟨_, rfl, fun j hj => ?_, fun b hb => by rw [Function.update_of_ne (by omega)]; exact below b hb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · rw [Function.update_of_ne (by omega)]; exact tab j h
        · rw [Function.update_self, ht]
      · rintro _ ⟨μ', rfl, tab⟩
        generalize Mo * 2 ^ emodRounds a Mo = t at hgt
        exact ⟨by light_side, by simp; omega, μ', rfl, tab⟩
    refine Ends.next _ (htab.mono le_rfl ?_)
    rintro _ ⟨μ', rfl, tab, kept⟩
    -- reduce
    have hred : Ends lim P d emodReduce
        ⟨frame [x, Mo, fr, a, emodRounds a Mo, ((Mo * 2 ^ emodRounds a Mo : ℕ) : ℤ)], μ'⟩
        (24 * emodRounds a Mo + 4) fun σ' =>
        σ' = ⟨frame [x, Mo, fr, (a % Mo : ℕ), 0, ((Mo * 2 ^ emodRounds a Mo : ℕ) : ℤ)], μ'⟩ := by
      refine Ends.whileConst (fun i σ => ∃ r : ℕ,
        σ = ⟨frame [x, Mo, fr, r, (emodRounds a Mo - i : ℕ), ((Mo * 2 ^ emodRounds a Mo : ℕ) : ℤ)], μ'⟩ ∧
        r < Mo * 2 ^ (emodRounds a Mo - i) ∧ r % Mo = a % Mo)
        (emodRounds a Mo) 20 ⟨a, by simp, by simpa using hgt, rfl⟩ ?_ ?_ (by simp; omega)
      · rintro i _ hi ⟨r, rfl, hr, hmod⟩
        obtain ⟨c, hc⟩ : ∃ c, emodRounds a Mo - i = c + 1 := ⟨emodRounds a Mo - i - 1, by omega⟩
        rw [show emodRounds a Mo - (i + 1) = c by omega]; rw [hc] at hr ⊢
        have hcell : μ' (fr + c) = ((Mo * 2 ^ c : ℕ) : ℤ) := tab c (by omega)
        have hle : Mo * 2 ^ c ≤ a := (mul_two_pow_le_iff F.mod_pos).2 (by omega)
        have hsub : ∀ r' : ℕ, Mo * 2 ^ c ≤ r' → (r' - Mo * 2 ^ c) % Mo = r' % Mo := fun _ h => Nat.sub_mul_mod h
        rw [show Mo * 2 ^ (c + 1) = Mo * 2 ^ c + Mo * 2 ^ c by ring] at hr
        generalize Mo * 2 ^ c = m at hr hcell hle hsub ⊢
        refine ⟨by light_side, by light_side, ?_⟩
        light_set (c : ℕ)
        refine Ends.iteLast (fun h => ?_) (fun h => ?_)
        · have hmr : m ≤ r := by simp [hcell] at h; omega
          exact Ends.setTo (r - m : ℕ) ⟨r - m, rfl, by omega, by rw [hsub r hmr, hmod]⟩ (by light_side [hcell])
        · have hrm : r < m := by simp [hcell] at h; omega
          exact Ends.skip ⟨r, rfl, hrm, hmod⟩
      · rintro _ ⟨r, rfl, hr, hmod⟩
        rw [Nat.sub_self] at hr ⊢
        have hra : r = a % Mo := by rw [← hmod, Nat.mod_eq_of_lt (by simpa using hr)]
        exact ⟨by simp; omega, by simp, by rw [hra]; rfl⟩
    refine Ends.next _ (hred.mono le_rfl ?_)
    rintro _ rfl
    -- sign
    have hr : a % Mo < Mo := Nat.mod_lt _ F.mod_pos
    generalize hrem : a % Mo = r at hr
    refine (Ends.iteLast (T := 12) (Q := fun σ' => σ'.loc 0 = x % Mo ∧ σ'.mem = μ') (fun hneg => ?_) (fun hpos => ?_)).mono (by light_time)
      fun σ' h => ⟨h.1, fun b hb => by rw [h.2]; exact kept b hb⟩
    · have hneg : x < 0 := by simpa using hneg
      have hdiv : (a : ℤ) = (Mo : ℤ) * ((a / Mo : ℕ) : ℤ) + (r : ℤ) := by
        rw [← hrem]; exact_mod_cast (Nat.div_add_mod a Mo).symm
      have hx' : x = -(a : ℤ) := by rw [hax, abs_of_neg hneg]; ring
      refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
      · have hz : r = 0 := by simpa using hz
        exact Ends.setTo 0 ⟨by rw [hx', hdiv, hz, Nat.cast_zero, add_zero, ← mul_neg]; exact (Int.mul_emod_right _ _).symm, rfl⟩
      · have hz : r ≠ 0 := by simpa using hz
        have he : x = ((Mo : ℤ) - r) + (Mo : ℤ) * (-((a / Mo : ℕ) : ℤ) - 1) := by rw [hx', hdiv]; push_cast; ring
        exact Ends.setTo ((Mo : ℤ) - r) ⟨by simp; rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)], rfl⟩
    · have hpos : 0 ≤ x := by simpa using hpos
      exact Ends.setTo (r : ℤ) ⟨by rw [← abs_of_nonneg hpos, ← hax, ← hrem]; exact Int.natCast_mod a Mo, rfl⟩
  refine Ends.iteThen (fun hneg => ?_) (fun hpos => ?_)
  · rw [abs_of_neg (by simpa using hneg)] at hax; exact Ends.setToThen (a : ℕ) (tail.mono (by light_time) fun _ h => h)
  · rw [abs_of_nonneg (by simpa using hpos)] at hax; exact Ends.setToThen (a : ℕ) (tail.mono (by light_time) fun _ h => h)

end Emod

end Light
