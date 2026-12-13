module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! # The root of the growth denominator -/
namespace TriangleGrowth
open Finset Filter Topology Function CoxeterSystem Equiv PowerSeries

inductive T : ℕ → ℕ → Type
  | nil : T p q
  | cons : Fin (p+1) → T q p → T p q

@[local grind] def T.len : T p q → ℕ
  | .nil => 0
  | .cons i t => 1 + i.val + t.len

local notation:max "level" f:max n:max => {x // f x = n}

abbrev F (p q) := Bool × Fin (p+2) × T q p

variable {α β} (f : α → ℕ) (g : β → ℕ) [Fintype α]
abbrev addLen x := f (Prod.fst x) + g x.2

/-! Counting by the first block -/


local notation "tailPoly" m:max z:max => ∑ i ∈ Ico 1 m, z^i


def splitT (p q n) :=
  let e : _ ≃ T p q :=
    ⟨Sum.elim (const _ .nil) (uncurry T.cons),
     fun | .nil => .inl () | .cons i t => .inr (i,t),
     by grind, by grind⟩
  show level (@T.len p q) n ≃ _ ⊕ level (addLen (1 + Fin.val ·) T.len) n from
    e.subtypeEquivOfSubtype.symm.trans subtypeSum

local notation "Growth" f:max => @PowerSeries.mk ℤ fun n => Nat.card level f n


lemma count {n} (h : ∀ i m, f i + m = n → Finite level g m) :
    Finite level (addLen f g) n ∧
    coeff n (Growth (addLen f g)) = coeff n ((∑ i, X ^ f i) * Growth g) := by
  have t i :
      let Y := level (f i + g ·) n
      Finite Y ∧ @coeff ℤ _ n (X ^ f i * Growth g) = Nat.card Y := by
    rw [coeff_X_pow_mul']
    split
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ‹_›
      simp [h i]
    · simp (disch := omega) [ne_of_gt]
      infer_instance
  obtain ⟨k,h⟩ := forall_and.mp t
  let e := subtypeProdEquivSigmaSubtype fun i y => f i + g y = n
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  simp [sum_mul,Nat.card_sigma,Nat.card_congr e, h]

instance finiteT (n) : Finite level (@T.len p q) n :=
  @Finite.of_equiv _ _ (@Finite.instSum _ _ _
    (count _ _ fun _ m _ => finiteT m).1) (splitT p q n).symm


variable [∀ m, Finite level g m]

instance finitePlus (n) : Finite level (addLen f g) n :=
  (count f g inferInstance).1

lemma seriesAdd : Growth (addLen f g) = (∑ i, X ^ f i) * Growth g :=
  PowerSeries.ext fun _ => (count f g inferInstance).2

lemma seriesT (p q) : Growth (@T.len p q) = 1 + tailPoly (p+2) X * Growth (@T.len q p) := by
  rw [sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← seriesAdd]
  ext n
  cases n <;> simp [Nat.card_congr (splitT p q _),T.len]



local notation "D" p:max q:max x:max => tailPoly p ((x:ℝ)⁻¹) * tailPoly q (x⁻¹)

variable {W W'} [Group W] [Group W'] {M M' : CoxeterMatrix (Fin 3)}
  (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')

  {p q p' q'} (i j) (w : F p q)
-- Change coordinates to a b-head. The c-bit does not change.
abbrev S : F q p := (w.1, match h : w.2.1.val, w.2.2 with
  | 0, .nil => (0, .nil)
  | 0, .cons i t => (i.succ, t)
  | j+1, t => (0, .cons ⟨j, by omega⟩ t))

lemma SS : S (S w) = w := by
  grind

abbrev C :=  (!w.1, w.2)

abbrev A : F p q :=
  let j := w.2.1.val
  ((if w.1 then p else 2) ≤ j,
    ⟨if w.1 then if p ≤ j then 2*p+1-j else j+2
      else j-2+(1-j), by grind⟩, w.2.2)

-- Around the 2(p+2)-gon `AC` advances two places.
abbrev pos := if w.1 then 2*p+3-w.2.1.val else w.2.1.val

lemma rot : (A ∘ C)^[p+2] w = w := by
  have go n : n ≤ p+2 →
      let y := (A ∘ C)^[n] w
      y.2.2 = w.2.2 ∧ (pos y = pos w + 2*n ∨ pos y + 2*p+4 = pos w + 2*n) := by
    induction n <;> grind [iterate_zero_apply,iterate_succ_apply']
  grind

/-! Length and descent -/

abbrev len : F p q → ℕ := addLen Bool.toNat (addLen Fin.val T.len)

def T.val (i j : Fin 3) : T m n → W
  | .nil => 1
  | .cons k t => (cs.wordProd (alternatingWord 2 i k.succ))⁻¹ * T.val j i t

/-! Evaluation. The long dihedral step is precisely Mathlib's relation for
complementary lengths of alternating words. -/

attribute [local simp] alternatingWord wordProd_append wordProd_cons T.val SS Fin.forall_fin_succ Fin.exists_fin_succ



def val := (if w.1 then cs.simple 2 else 1) *
  ((cs.wordProd (alternatingWord 2 i w.2.1))⁻¹ * w.2.2.val cs j i)



lemma valS : val cs i j (S w) = val cs j i w := by
  unfold S
  split <;> simp_all [val]

lemma valA : M 2 i = p+2 →
    val cs i j (A w) = cs.simple i * val cs i j w := by
  intro
  rcases w with ⟨_|_, ⟨k,hk⟩, t⟩
  · rcases k with _|_|k <;> simp [val, mul_assoc]
  · by_cases p ≤ k <;> simp_all [val, ← mul_assoc]
    rw [cs.prod_alternatingWord_eq_prod_alternatingWord_sub,
        show _ * 2 - _ = k+3 by omega]
    · simp [mul_assoc]
    omega


local notation "V" => val cs 0 1

variable (hp : 2 ≤ p) (hq : 2 ≤ q) (hpp : p ≤ p') (hqq : q ≤ q')
  (ne : (p,q) ≠ (2,2)) (ne' : (p,q) ≠ (p',q'))
  (h : M 0 1 = 0) (u : M 0 2 = p) (v : M 1 2 = q) (h' : M' 0 1 = 0)
  (x y) (hx : 1 < x) (hy : 1 < y) (ex : D p q x = 1) (ey : D p' q' y = 1)
  (u₂ : M 0 2 = 2) (v₃ : M 1 2 = 3) (ρ : ℝ) (hρ : 1 < ρ) (e : ρ^3 = ρ+1) (n)
local notation "P₂" => 1+X
local notation "P₃" => P₂+X^2

local notation "a" n:max => Nat.card level cs.length n
local notation "Roots" => fun n => (a n:ℝ) ^ (n : ℝ)⁻¹

section
include hp hq

variable (p q) in
/-- The type `(p,q,∞)` is realized. -/
theorem triangle_matrix_exists :
    ∃ M : CoxeterMatrix (Fin 3), M 0 1 = 0 ∧ M 0 2 = p ∧ M 1 2 = q := by
  refine ⟨⟨!![1,0,p;0,1,q;p,q,1], Matrix.IsSymm.ext ?_, ?_, ?_⟩, ?_⟩ <;> simp
  omega


section
include h u v
local notation "hereW" e:max => e cs hp hq h u v

lemma forms : a n = Nat.card level (@len (p-2) (q-2)) n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
  let σ : Fin 3 → Function.End (F p q) := ![A,S ∘ A ∘ S,C]
  let z : F p q := (false,0,.nil)
  have act v : (v = z ∨ ∃ i, len (σ i v) < len v) ∧
      ∀ i, σ i (σ i v) = v ∧ len (σ i v) ≤ len v + 1 ∧ V (σ i v) = cs.simple i * V v := by
    simp_all [σ, valS, valA cs, M.symmetric 2]
    and_intros <;> grind [Bool.toNat,val,simple_mul_simple_cancel_left]

  have rel : M.IsLiftable σ := by
    have sq i : σ i * σ i = 1 := funext fun v => ((act v).2 i).1
    have edge i : (σ i * σ 2) ^ M i 2 = 1 := by
      fin_cases i <;> simp [*]
      · exact funext rot
      have e : Semiconj S (σ 1 * σ 2) (A ∘ C) := fun _ => SS _
      funext v
      simpa [rot] using! congrArg S (e.iterate_right (q+2) v)
    simp [CoxeterMatrix.IsLiftable]
    grind [M.symmetric,pow_zero,!mul_pow_mul]

  let f w := cs.lift ⟨_, rel⟩ w z
  have : f 1 = z ∧ V z = 1 ∧ ∀ i w, f (cs.simple i * w) = σ i (f w) := by
    simp [f,val,z]
    tauto
  have left w : V (f w) = w ∧ len (f w) ≤ cs.length w := by
    obtain ⟨l,hl,rfl⟩ := cs.exists_isReduced w
    rw [hl.eq]
    clear hl
    induction l <;> grind [wordProd_cons,wordProd_nil]
  have right v : f (V v) = v ∧ cs.length (V v) ≤ len v := by
    induction e : len v using Nat.strongRecOn generalizing v
    grind -zetaDelta [act v,length_simple_mul,length_one]
  refine Nat.card_congr (Equiv.subtypeEquiv ⟨f,V,?_,?_⟩ ?_) <;> grind




/-- The growth series of any triangle system. -/
theorem growth_series :
    Growth cs.length * (1 - tailPoly p X * tailPoly q X) = P₂ * (∑ i ∈ range p, X^i) * ∑ i ∈ range q, X^i := by
  simp [hereW forms,seriesAdd,Fin.sum_univ_eq_sum_range,sum_range_eq_add_Ico _ (zero_lt_two.trans_le hq)]

  nth_rw 1 [mul_sub, seriesT, seriesT]
  grind


/-- Coefficient comparison valid even for the initial terms. -/
lemma counts : a n =
    (∑ z ∈ range p ×ˢ range q, (ite (n=z.1+z.2) 1 0 + if n=z.1+z.2+1 then 1 else 0)) +
    ∑ z ∈ Ico 1 p ×ˢ Ico 1 q, if z.1+z.2 ≤ n then a (n-(z.1+z.2)) else 0 := by
  have e := congrArg (coeff n) (hereW growth_series)
  simp [↓mul_assoc,mul_sub,mul_sum,↓sum_mul_sum,← pow_add,add_mul,← pow_succ',
    coeff_mul_X_pow',← sum_product',sub_eq_iff_eq_add] at e
  exact_mod_cast e

/-! # The general root limit
After normalization by xⁿ the recursion becomes a convex combination, so
all normalized sizes lie between the smallest and largest initial values. -/

include hx ex in
theorem sphere_root_tendsto_rate : Tendsto Roots atTop (𝓝 x) := by
  let f n := x⁻¹^n * a n
  have ne := nonempty_range_iff.mpr (show p+q ≠ 0 by omega)
  obtain ⟨i,lo⟩ := exists_min_image _ f ne
  obtain ⟨j,hi⟩ := exists_max_image _ f ne
  have r := hereW counts
  have B n : f n ∈ Set.Icc (f i) (f j) := Nat.strong_induction_on n fun n ih => by
      by_cases n < p+q
      · grind
      specialize r n
      rw [sum_eq_zero (by grind)] at r
      rw [sum_mul_sum, ← sum_product'] at ex
      convert! (convex_Icc _ _).sum_mem (by
        intros
        positivity) ex
        (fun z hz => ih (n-(z.1+z.2)) (by grind))
      simp [f,r,mul_sum,← mul_assoc,← pow_add,-inv_pow]
      apply sum_congr rfl
      grind
  have pi : 0 < f i := by
    suffices 0 < a i by positivity
    simp [r i,sum_pos_iff]
    left
    use min i (p-1), i-p
    grind
  have t k := (tendsto_const_nhds.rpow tendsto_inv_atTop_nhds_zero_nat
    (.inl (pi.trans_le (B k).1).ne')).const_mul x
  simp at t
  apply (t i).squeeze' (t j)
  all_goals
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [← Real.pow_rpow_inv_natCast (zero_le_one.trans hx.le) hn,← Real.mul_rpow] <;> try positivity
    gcongr
    grind [B n,inv_pow,le_inv_mul_iff₀,inv_mul_le_iff₀,pow_pos]


include h'
include hpp hqq in
theorem sphere_mono : M' 0 2 = p' → M' 1 2 = q' → ∀ n, a n ≤ Nat.card level cs'.length n :=
  fun u' v' => Nat.strongRec fun n ih => by
    rw [hereW counts, counts cs' (hp.trans hpp) (hq.trans hqq) h' u' v']
    gcongr
    apply sum_le_sum_of_injOn id <;> simp
    · gcongr
    intros
    split
    · apply ih
      omega
    rfl

theorem sphere_symm : M' 0 2 = q → M' 1 2 = p → ∀ n, a n = Nat.card level cs'.length n := by
  intro u' v' n
  rw [hereW forms, forms cs' hq hp h' u' v']
  exact Nat.card_congr (Equiv.subtypeEquiv ⟨S,S,SS,SS⟩ (by
    simp
    grind))
end

lemma decreasing : StrictAntiOn (fun x => D p q x) (Set.Ioi 1) := by
  simp [StrictAntiOn]
  intros
  gcongr <;> grind [nonempty_Ico]

lemma atTwo : D p q 2 < 1 := by
  rw [← one_mul (1:ℝ)]
  gcongr <;> grind [geom_sum_Ico',pow_pos,one_ne_zero]

include ne in
theorem rate_exists_unique : ∃! x, 1 < x ∧ D p q x = 1 := by
  obtain ⟨x,hx⟩ := intermediate_value_Ioo' one_le_two
    (f := fun y => D p q y) (by fun_prop (disch := grind)) ⟨atTwo hp hq, by
      simp
      norm_cast
      rw [Nat.one_lt_mul_iff]
      grind⟩
  have := (decreasing hp hq).injOn hx.1.1
  use x
  grind

include hx ex
include hpp hqq ne' hy ey in
theorem rate_lt_rate : x < y := by
  rw [← (decreasing hp hq).lt_iff_gt hy hx, ex, ← ey]
  simp [sum_mul_sum, ← sum_product']
  apply sum_lt_sum_of_subset (i := (p'-1,q'-1))
  all_goals
    intros
    first | positivity | grind

theorem rate_lt_two : x < 2 := by
  grind [(decreasing hp hq).lt_iff_gt one_lt_two hx, atTwo hp hq]

end

theorem rate_tendsto_two (σ) : σ < 2 →
    ∃ N, ∀ p q, N ≤ p → N ≤ q → ∀ x, 1 < x → D p q x = 1 → σ < x := by
  intro
  by_cases h : 1 < σ
  case neg =>
    use 0
    grind
  have hi := inv_lt_one_of_one_lt₀ h
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hi).eventually_lt_const
      (show 0 < (2-σ)/σ by positivity))
  use n+2
  intro p q hp hq x hx e
  rw [← (decreasing (Nat.le_of_add_left_le hp) (Nat.le_of_add_left_le hq)).lt_iff_gt hx h, e, ← one_mul 1]
  gcongr <;> grind [geom_sum_Ico', lt_mul_inv_iff₀]






attribute [local simp] sum_Ico_eq_sum_range sum_range_succ

lemma cubic : D 2 3 x = 1 ↔ x^3 = x+1 := by
  simp
  grind

theorem plastic_exists_unique : ∃! x : ℝ, 1 < x ∧ x^3 = x+1 := by
  grind [rate_exists_unique le_rfl Nat.le.refl.step (by decide), cubic]

include hp hq hx ex hρ e in
theorem plastic_le_rate :
    ρ ≤ x ∧ (x = ρ ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
  rw [← cubic] at e
  have : D 2 2 x ≠ 1 := by
    simp
    field_simp
    nlinarith
  grind [lt_trichotomy ρ x, ⇐ rate_lt_rate, (mul_comm ..).trans e, (decreasing hp hq).injOn hx hρ]

include h

/-! # Low-label systems -/

local macro "specialize_series" : tactic =>
  `(tactic| (intros
             convert! growth_series cs _ _ h rfl rfl using 1 <;> simp_all <;> ring))

theorem growth_series_33 : M 0 2 = 3 → M 1 2 = 3 →
    Growth cs.length * (1-X^2-2*X^3-X^4) = P₂ * P₃^2 := by specialize_series

local notation "n₂" => n+2

section
include u₂

theorem growth_series_24 : M 1 2 = 4 →
    Growth cs.length * (1-X^2-X^3-X^4)  = P₂^2 * (P₃+X^3) := by
  specialize_series

include v₃

theorem growth_series_23 : Growth cs.length * (1-X^2-X^3)  = P₂^2 * P₃ := by specialize_series

theorem sphere23_values : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧ a 4 = 9 ∧
    ∀ n, a (n+5) = a (n+3) + a (n+2) := by
  have e := counts cs le_rfl Nat.le.refl.step h u₂ v₃
  norm_num [sum_product] at e
  simp [fun n => e (n+5)]
  norm_num [e]

local notation "init" => sphere23_values cs h u₂ v₃

theorem sphere23_rec_fails_at_4 : a 4 ≠ a 2 + a 1 := by
  simp [init]

theorem sphere23_padovan (f : ℕ → ℕ) : f 0 = 1 → f 1 = 1 → f 2 = 1 →
    (∀ n, f (n+3) = f (n+1) + f n) → ∀ n, 2 ≤ n → a n = f (n+5) := by
  intros
  rename_i n hn
  induction n using Nat.stepInduction 5
  case' base n _ => interval_cases n
  all_goals simp_all [init]

include hρ e

theorem sphere23_root_tendsto : Tendsto Roots atTop (𝓝 ρ) :=
  sphere_root_tendsto_rate cs le_rfl Nat.le.refl.step h u₂ v₃ ρ hρ ((cubic ρ).mpr e)

theorem sphere23_growth_bounds :
    2 * ρ^n₂ ≤ a n₂ ∧ a n₂ ≤ 4 * ρ^n₂ := by
  have : ρ^2 < 2 := by nlinarith
  induction n using Nat.stepInduction 3 with
  | base n => interval_cases n <;> norm_num [init] <;> constructor <;> nlinarith
  | step =>
    simp_all only [init,Nat.cast_add,pow_add,Nat.forall_lt_succ_right]
    grind
end

include hp hq ne u v hρ e
theorem sphere_ge_plastic : 2 * ρ^n₂ ≤ a n₂ := by
  obtain ⟨N,i,j,k⟩ := triangle_matrix_exists 2 3 le_rfl Nat.le.refl.step
  apply le_trans (sphere23_growth_bounds N.toCoxeterSystem i j k ρ hρ e n).1
  norm_cast
  by_cases 3 ≤ q
  case' neg =>
    obtain ⟨N',i',j',k'⟩ := triangle_matrix_exists q p hq hp
    rw [sphere_symm cs N'.toCoxeterSystem hp hq h u v i' j' k']
  all_goals apply sphere_mono <;> try exact rfl
  all_goals grind
end TriangleGrowth
