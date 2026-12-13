module
public import ADR11.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
A state caches the roots of a forest. We need less than laminarity: the roots
partition the lineages, and every cluster belongs to one of those parts.
We index jumps by two-element sets of roots, so each has rate one.
-/
@[expose] public section
namespace ADR11
open Finset Matrix Real Filter Topology

section
abbrev Law (L : Type*) := Family L → ℝ
abbrev State (L : Type*) := Family L × Family L

variable {L : Type*} [DecidableEq L]

structure OK (s : State L) : Prop where
  sub : s.1 ⊆ s.2
  ne : ∀ A ∈ s.2, A.Nonempty
  cover : ∀ A ∈ s.2, ∃ B ∈ s.1, A ⊆ B
  sep : ∀ A ∈ s.1, ∀ B ∈ s.1, A = B ∨ Disjoint A B

abbrev ready [Fintype L] (F : Family L) : State L := (roots F,F)

variable {s : State L} {p : Family L} (h : OK s)
include h
namespace OK
attribute [local grind] OK Finset.Nonempty
attribute [local grind =] disjoint_left

theorem roots_eq [Fintype L] : roots s.2 = s.1 := by
  ext; grind [roots]

def pairs (s : State L) := s.1.powersetCard 2

def step (s : State L) (p : Family L) : State L :=
  (insert (p.sup id) (s.1 \ p), insert (p.sup id) s.2)

omit h in
theorem unpack {R : Family L} (hp : p ∈ powersetCard 2 R) :
    ∃ A ∈ R, ∃ B ∈ R, A ≠ B ∧ p = {A,B} := by grind [card_eq_two]

theorem fresh (hp : p ∈ pairs s) : p.sup id ∉ s.2 := by
  grind [pairs,→ unpack,Finset.sup_singleton]

theorem next (hp : p ∈ pairs s) : OK (step s p) := by
  obtain ⟨A,a,B,b,n,rfl⟩ := unpack hp
  constructor <;> simp [step] <;> grind

theorem size (hp : p ∈ pairs s) : #(step s p).1 + 1 = #s.1 := by
  grind [step,h.fresh,pairs,card_insert_of_notMem,→ card_sdiff_add_card_eq_card]

theorem gen [Fintype L] (v : Law L) : (kingmanGenerator *ᵥ v) s.2 =
    ∑ p ∈ pairs s, (v (step s p).2 - v s.2) := by
  let m := fun p => (step s p).2
  have inj : Set.InjOn m (pairs s) := by
    intro p hp q hq e
    have k (r) (u : r ∈ pairs s) : s.1.filter (· ⊆ r.sup id) = r := by
      ext; simp; grind [pairs,Finset.mem_sup]
    rw [← k p hp,(insert_inj (h.fresh hp)).mp e,k q hq]
  have e (G : Family L) : kingmanGenerator s.2 G * v G =
      (if G ∈ (pairs s).image m then v G else 0) -
      (if G = s.2 then (#(pairs s) : ℝ) * v G else 0) := by
    unfold kingmanGenerator
    rw [h.roots_eq]
    by_cases d : G = s.2
    · simp [d,pairs,m,step]; grind [pairs,h.fresh]
    · simp [d,m,pairs,step,card_eq_two]; congr 1; ext; grind
  simp [mulVec,dotProduct,e,sum_sub_distrib,sum_ite_mem,sum_image inj,-mem_image,m]

end OK

/-!
A spectral recursion for Kingman's coalescent. Each row of exp(tQ) is a
polynomial in exp(-t). We keep its terms as a multiset (degree, rational
coefficient, destination). From a state with exit rate k, a jump followed
by a term c X^j contributes c (X^j - X^k)/(k-j). The strict decrease of
rates makes this valid for arbitrarily many lineages. The same expansion
computes the kernel at infinity by setting X = 0.
-/
open OK

abbrev Modes (L : Type*) := Multiset (ℕ × ℚ × State L)
def rate (s : State L) := #(pairs s)

def modes : ℕ → State L → Modes L
  | 0,s => {(0,1,s)}
  | n+1,s => (rate s,1,s) ::ₘ (pairs s).val.bind fun p =>
      (modes n (step s p)).bind fun a =>
        let c := a.2.1 / ((rate s - a.1 : ℕ) : ℚ)
        {(a.1,c,a.2.2), (rate s,-c,a.2.2)}

variable {n : ℕ}

theorem OK.rate_lt (hp : p ∈ pairs s) : rate (step s p) < rate s := by
  simp only [rate,pairs,card_powersetCard]
  rw [← h.size hp, Nat.choose_succ_succ, Nat.choose_one_right]
  simp [step]

def Bounded (U : Finset L) (F : Family L) := ∀ A ∈ F, A ⊆ U

theorem OK.support {a} (ha : a ∈ modes n s) :
    a.1 ≤ rate s ∧ OK a.2.2 ∧ s.2 ⊆ a.2.2.2 ∧ ∀ U, Bounded U s.2 → Bounded U a.2.2.2 := by
  induction n generalizing s a <;> simp [modes,-Prod.exists] at ha <;>
    grind -ext (gen := 12) [h.sub,→ h.next,→ h.rate_lt,step,pairs,Bounded,Finset.mem_sup]

noncomputable def evaluate (M : Modes L) (v : Law L) (x : ℕ → ℝ) :=
  (M.map fun a => x a.1 * (a.2.1 * v a.2.2.2)).sum

variable [Fintype L] (v : Law L)

theorem OK.moment (hn : #s.1 ≤ n) (m : ℕ) :
    ((kingmanGenerator ^ m) *ᵥ v) s.2 =
      evaluate (modes n s) v (fun j => (-(j : ℝ)) ^ m) := by
  induction n generalizing s m with
  | zero =>
    cases m <;> simp [pow_succ',← mulVec_mulVec,h.gen,pairs,
      powersetCard_eq_empty.mpr (show #s.1 < 2 by omega),modes,evaluate]
  | succ n ih =>
    induction m with
    | zero =>
      simp [evaluate,modes,Multiset.map_bind,Multiset.sum_bind]
    | succ m hm =>
      rw [pow_succ',← mulVec_mulVec,h.gen,sum_sub_distrib,sum_const,nsmul_eq_mul,hm,
        sub_eq_iff_eq_add,← rate]
      simp only [evaluate,← Multiset.sum_map_mul_left,← Multiset.sum_map_add,← mul_assoc,← add_mul]
      simp [modes,pow_succ,neg_add_eq_zero.mpr (mul_comm _ _),Multiset.map_bind,
        Multiset.sum_bind]
      refine sum_congr rfl fun p hp => ?_
      have := h.size hp
      rw [ih (h.next hp) (by omega),evaluate]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      have lt := lt_of_le_of_lt ((h.next hp).support ha).1 (h.rate_lt hp)
      simp [Nat.cast_sub lt.le]
      field_simp [sub_ne_zero.mpr (show (a.1:ℝ) < rate s by exact_mod_cast lt).ne']
      ring

open scoped Matrix.Norms.Operator
variable {t : ℝ}

omit h in
private theorem entry (A : Kernel L) (i j : Family L) :
    HasSum (fun n => ((n.factorial : ℝ))⁻¹ * (A ^ n) i j) (NormedSpace.exp A i j) := by
  simpa using! Pi.hasSum.mp (Pi.hasSum.mp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A) i) j

omit h in
theorem series (F : Family L) (t : ℝ) :
    HasSum (fun n => t ^ n / (n.factorial : ℝ) * (kingmanGenerator ^ n *ᵥ v) F)
      ((kingmanTransition t *ᵥ v) F) := by
  simp only [kingmanTransition,mulVec,dotProduct,mul_sum]
  refine hasSum_sum fun G _ => ?_
  convert (entry (t • kingmanGenerator) F G).mul_right (v G) using 2
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul]
  ring

theorem OK.trans (t : ℝ) :
    (kingmanTransition t *ᵥ v) s.2 = evaluate (modes #s.1 s) v (exp (-t) ^ ·) := by
  apply (series v _ t).unique
  simp only [h.moment v le_rfl,evaluate,← Multiset.sum_map_mul_left,HasSum,← Multiset.sum_map_sum]
  refine tendsto_multiset_sum _ fun a _ => ?_
  rw [← exp_nat_mul,mul_neg,← neg_mul,exp_eq_exp_ℝ]
  simpa only [HasSum,mul_pow,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    (NormedSpace.expSeries_div_hasSum_exp (-(a.1 : ℝ) * t)).mul_right (a.2.1 * v a.2.2.2)

theorem OK.lim :
    Tendsto (fun t => (kingmanTransition t *ᵥ v) s.2) atTop
      (𝓝 (evaluate (modes #s.1 s) v ((0:ℝ) ^ ·))) := by
  simp_rw [h.trans,evaluate]
  exact tendsto_multiset_sum _ fun a _ =>
    ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).pow _).mul_const _

theorem OK.limit (G : Family L) :
    Tendsto (fun t => kingmanTransition t s.2 G) atTop (𝓝 (kingmanAbsorption s.2 G)) := by
  have e := h.lim (Pi.single G 1)
  simp [mulVec] at e
  rwa [kingmanAbsorption,e.limUnder_eq]

theorem OK.absorb :
    (kingmanAbsorption *ᵥ v) s.2 = evaluate (modes #s.1 s) v ((0:ℝ) ^ ·) :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun G _ => (h.limit G).mul_const (v G)) (h.lim v)

omit h
theorem trans_add (r t : ℝ) : kingmanTransition (L := L) (r+t) =
    kingmanTransition r * kingmanTransition t := by
  unfold kingmanTransition
  rw [add_smul]
  exact exp_add_of_commute _ _ (((Commute.refl _).smul_left r).smul_right t)

/-- Uniformization, shifting the generator to a nonnegative matrix. -/
theorem trans_nonneg (ht : 0 ≤ t) (F G : Family L) : 0 ≤ kingmanTransition t F G := by
  let c := t * (Fintype.card (Finset L)).choose 2
  have pos (i j) : 0 ≤ (t • kingmanGenerator + Matrix.diagonal (fun _ => c) : Kernel L) i j := by
    have b : t * (#(roots i)).choose 2 ≤ c := by unfold c; gcongr; apply card_le_univ
    simp [kingmanGenerator,diagonal_apply]
    split_ifs <;> grind
  have b := (entry _ F G).nonneg fun n => mul_nonneg (by positivity) (pow_apply_nonneg pos n F G)
  erw [Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right c _),
    Matrix.exp_diagonal,Matrix.mul_diagonal,Pi.coe_exp,← exp_eq_exp_ℝ] at b
  exact nonneg_of_mul_nonneg_left b (exp_pos _)

end

/-!
Restricting gene lineages. Project roots and clusters by nonempty inverse
image. The pairs which survive contribute exactly the smaller generator;
every other jump leaves the projection unchanged.
-/
open OK

variable {L : Type*} [Fintype L]
  {X : Type*} [DecidableEq X] {s : State X}

def tr (e : L → X) (A : Finset X) := univ.filter fun i => e i ∈ A

variable (e : L → X)

@[simp, grind =] theorem mem_tr {i : L} {A : Finset X} : i ∈ tr e A ↔ e i ∈ A := by simp [tr]

@[simp] theorem tr_all [Fintype X] : tr e univ = univ := by ext; simp

theorem tr_union [DecidableEq L] (A B : Finset X) : tr e (A ∪ B) = tr e A ∪ tr e B := by ext; simp

section
variable {s : L → X}

theorem image_tr {A : Finset X} (h : ∀ x ∈ A, ∃ y, s y = x) : (tr s A).image s = A := by ext; simp; grind

theorem tr_inj (h : Function.Surjective s) : Function.Injective (tr s) :=
  Function.LeftInverse.injective (g := image s) fun _ => image_tr fun x _ => h x

theorem card_tr (e : L ≃ X) (A : Finset X) : #(tr e A) = #A := by
  rw [← card_image_of_injective _ e.injective, image_tr (fun x _ => e.surjective x)]

end

variable [DecidableEq L]

@[simp] theorem tr_comp {M : Type*} [Fintype M] (s : L → X) (e : M → L) (A : Finset X) :
    tr (s ∘ e) A = tr e (tr s A) := by ext; simp

def active (R : Family X) := R.filter fun a => (tr e a).Nonempty
def crop (F : Family X) := (active e F).image (tr e)

@[simp] theorem mem_crop {F : Family X} {B : Finset L} :
    B ∈ crop e F ↔ ∃ A ∈ F, (tr e A).Nonempty ∧ tr e A = B := by
  simp [crop,active,and_assoc]

variable (h : OK s)
include h

theorem OK.crop_ok : OK (crop e s.1,crop e s.2) := by
  constructor <;> intro A a <;> simp only [mem_crop] at * <;> grind [OK,disjoint_left,Finset.Nonempty]

variable [Fintype X]

private theorem OK.gen_crop (v : Law L) :
    (kingmanGenerator *ᵥ (v ∘ crop e)) s.2 = (kingmanGenerator *ᵥ v) (crop e s.2) := by
  have inj : Set.InjOn (tr e) (active e s.1) := by
    grind [Set.InjOn,OK,active,disjoint_left,Finset.Nonempty]
  have im : powersetCard 2 (crop e s.1) =
      (powersetCard 2 (active e s.1)).image (image (tr e)) := by
    have a (p) (d : p ⊆ active e s.1) := card_image_of_injOn (inj.mono d)
    ext; simp [crop,subset_image_iff]; grind
  rw [h.gen,(h.crop_ok e).gen]
  simp only [pairs,step,Function.comp_apply,im]
  rw [sum_image]
  · symm
    refine sum_subset_zero_on_sdiff (powersetCard_mono (filter_subset _ _)) ?_ ?_
    · intro p hp
      obtain ⟨A,b,B,c,d,rfl⟩ := unpack (mem_sdiff.mp hp).1
      simp [sub_eq_zero]
      congr 1
      ext
      grind [h.sub,mem_crop,tr_union,active,Finset.Nonempty]
    · intro p hp
      obtain ⟨A,b,B,c,_,rfl⟩ := unpack hp
      simp [crop,active,filter_insert,tr_union,(mem_filter.mp b).2]
  · exact (image_injOn_powerset_of_injOn inj).mono (by grind)

variable {Y : Type*} [Fintype Y] [DecidableEq Y] (w : Finset Y → ℝ) (A : Finset Y)

theorem OK.lump (v : Law L) :
    (populationKernel w A *ᵥ (v ∘ crop e)) s.2 = (populationKernel w A *ᵥ v) (crop e s.2) := by
  have f (t : ℝ) : (kingmanTransition t *ᵥ (v ∘ crop e)) s.2 =
      (kingmanTransition t *ᵥ v) (crop e s.2) := by
    refine (series _ _ t).unique ?_
    convert series v (crop e s.2) t using 3
    induction ‹ℕ› generalizing s with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ',← mulVec_mulVec,← h.gen_crop,h.gen]
      exact sum_congr rfl fun p hp => by simp [ih (h.next hp),ih h]
  unfold populationKernel
  split
  · rw [h.absorb,(h.crop_ok e).absorb]
    exact tendsto_nhds_unique (h.lim _) (by simp_rw [f]; exact (h.crop_ok e).lim v)
  · exact f _

theorem OK.pop (v : Law X) :
    (populationKernel w A *ᵥ v) s.2 = evaluate (modes #s.1 s) v
      ((if A = univ then 0 else Real.exp (-w A)) ^ ·) := by
  unfold populationKernel; split <;> simp [h.absorb,h.trans]

theorem OK.mass : ∑ G, populationKernel w A s.2 G = 1 := by
  let i : Fin 0 → X := Fin.elim0
  have m := h.lump i w A (fun _ => 1)
  rw [(h.crop_ok i).pop] at m
  simpa [crop,active,Finset.Nonempty,modes,evaluate,mulVec,dotProduct] using m

theorem OK.pos (t : A ≠ univ → 0 ≤ w A) (G : Family X) :
    0 ≤ populationKernel w A s.2 G := by
  unfold populationKernel; split
  · exact ge_of_tendsto (h.limit G) <| (eventually_ge_atTop 0).mono fun _ b => trans_nonneg b _ _
  · exact trans_nonneg (t ‹_›) _ _

theorem OK.post {G U} (b : Bounded U s.2)
    (hg : populationKernel w A s.2 G ≠ 0) : OK (ready G) ∧ Bounded U G ∧ s.2 ⊆ G := by
  by_contra hn
  apply hg
  have d := h.pop w A (Pi.single G 1)
  simp [mulVec] at d
  rw [d]
  apply Multiset.sum_eq_zero
  simp [-Prod.exists]
  grind [→ h.support,→ OK.roots_eq]

end ADR11
