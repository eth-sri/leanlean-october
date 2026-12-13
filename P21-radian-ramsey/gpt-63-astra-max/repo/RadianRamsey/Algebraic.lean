/-
From openai/math (https://github.com/openai/math), commit
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb, lean/OAI/Combinatorics/EuclideanRamsey/CornerGroup.lean;
licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt and NOTICE).
Modified: minimize principal ideals directly, specialize to ultrafilter strings.
-/
module

public import OAI.Combinatorics.EuclideanRamsey.Model

@[expose] public noncomputable section

/-!
# Duality and finite differences

If every pair of multisets matching at the points pᵢ has equal energy,
extend energy additively from evaluation counts. This would give a
representation ∑ Fᵢ(x pᵢ + y) = ‖x‖². We show that one can take the Fᵢ to
be quadratic (over ℚ), then rule this out using the separability tensor.
-/

namespace OAI.EuclideanRamsey.Rows
open scoped ComplexConjugate IntermediateField
open Finset TensorProduct Algebra.TensorProduct

abbrev Pt := Fin 9
abbrev Row := ℂ × ℂ
abbrev eval (p : ℂ) (u : Row) := u.1 * p + u.2
abbrev Bag := Multiset Row
abbrev E (P : Bag) := (P.map fun a => ‖a.1‖^2).sum

attribute [local simp] fwdDiff E eval List.map_const'

variable (p : Pt → ℂ)

def Match (P Q : Bag) := ∀ i, P.map (eval (p i)) = Q.map (eval (p i))

/-- An energy imbalance invisible at the points of p. -/
def Trade := ∃ P Q, Match p P Q ∧ E Q < E P

/-- Vanishing of the n-fold mixed differences. -/
def Deg : ℕ → (ℂ → ℝ) → Prop
  | 0,f => ∀ x, f x = 0
  | n+1,f => ∀ a, Deg n (fwdDiff a f)

def Witness n :=
  ∃ g : Pt → ℂ → ℝ, (∀ i, Deg n (g i)) ∧
    ∀ x y, ∑ i, g i (x*p i+y) = ‖x‖^2

variable {p} (hp : Function.Injective p)
include hp in

/-- Each difference kills one summand: displace (x,y) along a line
where the j-th argument stays constant. -/
lemma ridge {i} (S : Finset Pt) (hi : i ∉ S)
    (F : Pt → ℂ → ℝ) (h : ∀ x y, ∑ j ∈ insert i S, F j (x*p j+y) = 0) : Deg S.card (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa [Deg] using h 0
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,Deg]
    intro a
    simp at hi
    obtain ⟨b,rfl⟩ := mul_right_surjective₀ (sub_ne_zero.mpr (hp.ne hi.1)) a
    refine ih hi.2 (fun k => fwdDiff (b*(p k-p j)) (F k)) fun x y => ?_
    have := h (x+b) (y-b*p j)
    specialize h x y
    simp [hj,hi,sum_sub_distrib] at *
    ring_nf at *; grind

/-- We include an accumulator `g` of lower degree, so the two differences
arising from a double step can be treated by two applications of induction. -/
lemma Deg.lower {n f g} (h : Deg (n+1) f) (k : Deg n g) b c :
    Deg n (fun x => (f (x+x+b) - 2^n*f x) * c + g x) := by
  induction n generalizing f g b with
  | zero => simp [Deg] at *; grind
  | succ n ih =>
    intro a
    convert ih (h a) (ih (h a) (k a) b) (b+a) using 1
    ext; simp; ring_nf

/-- On degree n, doubling acts by 2^n up to lower degrees. Subtract this
multiple for n > 2 to retain a nonzero quadratic witness. -/
lemma Witness.lower {n} (hn : 4 ≠ (2:ℝ)^n) : Witness p (n+1) → Witness p n := by
  rintro ⟨g,hd,e⟩
  refine ⟨_,fun i => (hd i).lower (hd i 0) 0 (4-2^n)⁻¹,fun x y => ?_⟩
  simp [←sum_mul,sum_sub_distrib,← mul_sum,← two_mul,mul_add,← mul_assoc,e]
  field_simp; ring

include hp

lemma quad (h : ¬ Trade p) : Witness p 3 := by
  simp [Trade] at h
  -- Take the graph of the putative energy functional on differences of counts.
  let Z := Pt → ℂ → ℤ
  let f (P : Bag) : Z × ℝ := (fun i x => (P.map (eval (p i))).count x,E P)
  let D := AddSubgroup.ofSub
    {z | ∃ P Q, z = f P - f Q} ⟨_,0,0,rfl⟩ (by
      rintro _ ⟨P,Q,rfl⟩ _ ⟨R,S,rfl⟩
      exact ⟨P+S,Q+R,by ext <;> simp [Z,f] <;> grind⟩)
  let A := (AddMonoidHom.fst Z ℝ).comp D.subtype
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨_,P,Q,rfl⟩ e
    have hm : Match p P Q := by simpa [Z,A,f,Match,Multiset.ext,funext_iff,sub_eq_zero] using e
    exact Subtype.ext (Prod.ext e (sub_eq_zero.mpr
      ((h P Q hm).antisymm (h Q P fun i => (hm i).symm))))
  -- Extend the functional to all counts using divisibility of ℝ.
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom A inj
    ((AddMonoidHom.snd Z ℝ).comp D.subtype)
  let F i z := L (Pi.single i fun x => if x = z then 1 else 0)
  have e x y : ∑ i, F i (x*p i+y) = ‖x‖^2 := by
    let P : Bag := {(x,y)}
    have e : L (f P).1 = E P := congr($hL (⟨f P,P,0,by ext <;> simp [f,Z]⟩ : D))
    rw [← univ_sum_single (f _).1,map_sum] at e
    simpa [P,F,f,Multiset.count_singleton] using e
  iterate 6 refine Witness.lower (by norm_num) ?_
  refine ⟨F,fun i a => ?_,e⟩
  simpa [Pt] using ridge hp (univ.erase i) (by simp) (fun j => fwdDiff a (F j))
    (by simp [sum_sub_distrib,add_assoc,e])

/-- The separability tensor commutes across the two slots. This contradicts the
quadratic identity: the mixed difference at `x, y` recovers the real part of `xy`. -/
lemma unequal {z : ℂ} (hz : IsAlgebraic ℚ z) (hn : ‖z‖ = 1)
    (ep : p = fun i => z ^ i.val) : Trade p := by
  by_contra h
  obtain ⟨g,hd,e⟩ := quad hp h
  let K := ℚ⟮z⟯
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  obtain ⟨t,ht,h⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (Algebra.FormallyUnramified.of_isSeparable ℚ K)
  let r (i : Pt) := IntermediateField.AdjoinSimple.gen ℚ z ^ i.val
  -- Polarize and extend to the tensor product. Third differences vanish,
  -- so the mixed second difference is additive in each argument.
  let q i (x : K) := p i * conj (x:ℂ)
  let B i x y := fwdDiff x (fwdDiff y (g i)) 0
  let L i : K ⊗[ℚ] K →ₗ[ℚ] ℝ := by
    refine TensorProduct.lift (AddMonoidHom.mk' (fun x : K =>
      (AddMonoidHom.mk' (fun y : K => B i x (q i y)) ?_).toRatLinearMap) ?_).toRatLinearMap
    · intro y z
      have := hd i (q i z) (q i y) x 0
      simp [B,q,mul_add,add_assoc] at this ⊢; grind
    · intro x y; ext z
      have := hd i (q i z) y x 0
      simp [B] at this ⊢; grind
  have H (u : K ⊗[ℚ] K) : ∑ i, L i ((1 ⊗ₜ r i - r i ⊗ₜ 1)*u) = -2* ((lmul' ℚ u : K) : ℂ).re := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp [mul_add,sum_add_distrib,ha,hb]
    | tmul x y =>
      have hr i : p i * conj (p i) = 1 := by simp [↓Complex.mul_conj',ep,hn]
      have h0 a : ∑ i, g i a = 0 := by simpa using e 0 a
      have h1 a : ∑ i, g i (a*p i) = Complex.normSq a := by simpa [Complex.sq_norm] using e a 0
      simp [sub_mul,tmul_mul_tmul,L,r,q,← congrFun ep _,←mul_assoc,hr]
      simp [B,mul_comm (p _),sum_sub_distrib,h0,← add_mul,h1,Complex.normSq_add,Complex.mul_re]
      ring
  simpa [ht,h] using H t

omit hp

/-!
## Amplification without smoothing

Rows are complex similarities. Duality gives two multisets
of rows with equal images at each point and unequal energies. The quotient of
the energies cannot be bounded: an upper bound must survive cancellation of
rows with equal slopes, since we can telescope over translations. And slopes
*commute*, so composing the two matches multiplies the quotients.
-/

@[local simp] abbrev shift (c : ℂ) (P : Bag) := P.map fun a => (a.1,a.2+c)

/-- A translation-invariant energy bound survives cancellation of rows
which agree up to translations. -/
lemma remove {K : ℝ} (r : Bag → Bag → Prop)
    (h : ∀ P Q, r P Q → E P ≤ K * E Q)
    (glue : ∀ z {a b c d x y}, r a b → r c d →
      a+shift z c+y = b+shift z d+x → r x y)
    (A B : Bag) (he : A.map Prod.fst = B.map Prod.fst) {P Q}
    (hr : r (A+P) (B+Q)) : E P ≤ K * E Q := by
  rw [← Multiset.rel_eq,Multiset.rel_map] at he
  induction he generalizing r with
  | zero => exact h _ _ (by simpa using hr)
  | @cons a b A B hab _ ih =>
    -- Allow cancellation of *any* bag translated by c and iterate.
    let c := b.2 - a.2
    refine ih (fun P Q => ∃ X, r (X+P) (shift c X+Q)) ?_ ?_ ⟨{a},?_⟩
    · rintro P Q ⟨X,hX⟩
      have all (n : ℕ) {U V d} (H : r (X+U) (shift d X+V)) :
          n*(E P-K*E Q)+E X+E U ≤ K*(E X+E V) := by
        induction n generalizing U V d with
        | zero => simpa using h _ _ H
        | succ n ih =>
          have := ih (U:=U+shift d P) (V:=V+shift d Q) (d:=c+d)
            (glue d H hX (by simp [add_assoc]; grind))
          simp at this ⊢; grind
      by_contra! hn
      obtain ⟨n,l⟩ := exists_lt_nsmul (sub_pos.mpr hn) ((K-1)*E X)
      have := all n hX; grind
    · rintro z a b c d x y ⟨T,hT⟩ ⟨W,hW⟩ e
      exact ⟨T+shift z W,glue z hT hW (by simp [add_assoc,add_comm] at *; grind)⟩
    · simpa [c,hab] using hr

abbrev times (P Q : Bag) := P.bind fun a => Q.map fun b => (a.1 * b.1,a.1 * b.2)

lemma times_energy P Q : E (times P Q) = E P * E Q := by
  simp [times,Multiset.map_bind,Multiset.sum_bind,mul_pow,
    Multiset.sum_map_mul_left,Multiset.sum_map_mul_right]

lemma Trade.amplify (ht : Trade p) {K} (hk : 0 < K) :
    ∃ P Q, Match p P Q ∧ K * E Q < E P := by
  obtain ⟨P,Q,hm,h⟩ := ht
  have hp := lt_of_le_of_lt (Multiset.sum_nonneg (by simp; grind [sq_nonneg])) h
  by_contra! hbad
  have all (n : ℕ) : ∀ X Y, Match p X Y → E X ≤ K*(E Q/E P)^n*E Y := by
    induction n with
    | zero => simpa using hbad
    | succ n ih =>
      intro X Y H
      rw [pow_succ,←mul_assoc K,mul_right_comm,
        ←mul_div_assoc,le_div_iff₀' hp,mul_assoc,←times_energy,←times_energy]
      refine remove _ ih ?_ (times Y P) (times P Y) ?_ ?_
      · intro z a b c d x y h1 h2 e i
        have t := congr(Multiset.map (·+z) $(h2 i))
        specialize h1 i
        simp [add_assoc] at t h1
        simpa [h1,t,add_assoc,eq_comm] using congr(Multiset.map (eval (p i)) $e)
      · simp [times,Multiset.map_bind,Multiset.bind_map_comm Y P,mul_comm]
      · intro i
        let f (P : Bag) (Z : Multiset ℂ) := P.bind fun a => Z.map (a.1 * ·)
        simpa [times,f,Multiset.map_bind,mul_add,mul_assoc,add_comm] using
          congr(f Y $(hm i) + f P $(H i))

  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hk) ((div_lt_one hp).mpr h)
  rw [lt_div_iff₀' hk] at hn
  exact (mul_lt_of_lt_one_left hp hn).not_ge (all n P P (fun _ => rfl))

/-!
# Words of similarities

A path reads one word for each point, with a common squared scale. We
also allow arbitrary constant words, which will have a common realization
in an ultrafilter group. This makes it possible to correct a mismatch on
just one coordinate after averaging over sufficiently many permutations.

This uses the word and synchronization ideas of openai/math (fd4aeeb2,
Apache-2.0). Here we use the free group of normalized letters, repair swaps
directly by cheap paths, and average by concatenating permutations.
-/

/-- We normalize the letter at 0 to be the identity. -/
abbrev Letter := {z : ℂ // z ≠ 0}
abbrev G := FreeGroup Letter
abbrev Tuple := Pt → G

def letter (z : ℂ) : G := if h : z = 0 then 1 else FreeGroup.of ⟨z,h⟩

variable (p)

inductive Path : Tuple → ℝ → Prop
  | diag (x : G) : Path (fun _ => x) 0
  | row (a : Row) : Path (fun i => letter (eval (p i) a)) (‖a.1‖^2)
  | mul {u v s t} : Path u s → Path v t → Path (u*v) (s+t)

/-- Two paths subject to a joint constraint on their outputs and costs. -/
inductive Joint (R : Tuple → Tuple → ℝ → ℝ → Prop) : Prop
  | mk {u v s t} : Path p u s → Path p v t → R u v s t → Joint R

variable (i : Pt) (S : Finset Pt) (x y : G)

/-- Realizations of `x`, `y` at i that agree on `S` at arbitrarily small cost. -/
def Cheap := ∀ ε > 0, Joint p fun u v s t =>
  u i = x ∧ v i = y ∧ (∀ j ∈ S, u j = v j) ∧ s+t < ε

variable {p i S x y} {j : Pt}

lemma Path.nonneg {u s} (h : Path p u s) : 0 ≤ s := by
  induction h <;> positivity

lemma prodPath {H : Type} (l : List H) {u : H → Tuple} {c : H → ℝ}
    (h : ∀ g ∈ l, Path p (u g) (c g)) :
    Path p (fun i => (l.map (fun g => u g i)).prod) (l.map c).sum := by
  induction l with
  | nil => exact .diag _
  | cons g l ih => simp at h; exact h.1.mul (ih h.2)

lemma Cheap.refl x : Cheap p i S x x := fun _ h => ⟨.diag x,.diag x,by simpa⟩

lemma Cheap.mul {z w} (h : Cheap p i S x y) (k : Cheap p i S z w) : Cheap p i S (x*z) (y*w) := by
  intro ε hε
  obtain ⟨l,r,rfl,rfl,h,g⟩ := h _ (half_pos hε)
  obtain ⟨m,n,rfl,rfl,k,t⟩ := k _ (half_pos hε)
  refine ⟨l.mul m,r.mul n,?_⟩
  simp; grind

/-!
## Turning matched multisets into matched words

Shuffle a word by concatenating all its permutations. Each round
lets us repair the difference between orderings with agreement
on one more point, still at arbitrarily small cost. The scales
of both paths grow by the same factorial at each round.
-/

def shuffle : ℕ → List G → G
  | 0,l => l.prod
  | n+1,l => (l.permutations.map (shuffle n)).prod

abbrev read z := List.map (letter ∘ eval z)


lemma ordered n l :
    Path p (fun i => shuffle n (read (p i) l)) ((l.length.factorial:ℝ)^n * E l) := by
  induction n generalizing l with
  | zero => simpa [read,shuffle] using! prodPath l fun a _ => Path.row a
  | succ n ih =>
    have H := prodPath l.permutations fun k hk => by
      have e := List.perm_of_mem_permutations hk
      simpa [e.length_eq,Multiset.coe_eq_coe.mpr e] using ih k
    simpa [shuffle,read,← List.map_permutations,List.length_permutations,pow_succ',mul_assoc] using! H

include hp

/-- Subdivide a displacement into n steps. The total squared scale
is O(1/n), so two coordinates can be interpolated at arbitrarily
small cost. -/
lemma pair x : ∀ {i j}, i ≠ j → ∀ ε > 0,
    ∃ u s, Path p u s ∧ u i = x ∧ u j = 1 ∧ s < ε := by
  induction x using FreeGroup.induction_on <;> intro i j hij ε hε
  case one => exact ⟨_,_,.diag 1,by simpa⟩
  case of z =>
    let a := z.val / (p i - p j)
    obtain ⟨n,hn⟩ := exists_nat_gt (‖a‖^2 / ε)
    have hn' : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
    let b := a/n
    let v (m : ℕ) := (m:ℂ)/n*z.val
    have h m : b*p i + (v m-b*p j) = v (m+1) := by
      simp [b,a,v]; field_simp [sub_ne_zero.mpr (hp.ne hij)]; ring
    refine ⟨_,_,prodPath (List.range n) (fun m _ =>
      (Path.diag (letter (v m))⁻¹).mul (.row (b,v m-b*p j))),?_,?_,?_⟩
    · simp [h]
      simpa [v,Nat.cast_ne_zero.mpr hn'.ne',letter,z.prop] using
        List.prod_range_div' n (fun m => (letter (v m))⁻¹)
    · simp
    · simp [b]; field_simp at hn ⊢; grind
  case inv_of z ih =>
    obtain ⟨_,_,hv,k,m,l⟩ := ih hij.symm ε hε
    exact ⟨_,_,hv.mul (.diag (FreeGroup.of z)⁻¹),by simp [m,k,l]⟩
  case mul x y l r =>
    obtain ⟨_,_,hu,hx,hi,c⟩ := l hij _ (half_pos hε)
    obtain ⟨_,_,hv,hy,hj,d⟩ := r hij _ (half_pos hε)
    exact ⟨_,_,hu.mul hv,by simp; grind⟩

/-- Interchange two paths around a middle word that cancels one of them
at j, so swapping the letters gives one more equality for free. -/
lemma Cheap.swap (e : i ≠ j) (h : Cheap p i S x y) :
    Cheap p i (insert j S) (x*y) (y*x) := by
  intro ε hε
  have he := half_pos (half_pos hε)
  obtain @⟨_,v,_,_,U,V,rfl,rfl,h,m⟩ := h _ he
  obtain ⟨_,_,W,d,c,n⟩ := pair hp (v j)⁻¹ e.symm _ he
  refine ⟨(U.mul W).mul V,(V.mul W).mul U,?_⟩
  simp [c,d]; grind

lemma average (hi : i ∉ S) {l k} (h : List.Perm l k) :
    Cheap p i S (shuffle S.card l) (shuffle S.card k) := by
  induction S using Finset.induction_on generalizing l k with
  | empty => exact fun _ h => ⟨.diag _,.diag _,rfl,rfl,by simp,by simpa⟩
  | @insert j S hj ih =>
    simp at hi
    rw [card_insert_of_notMem hj,shuffle,shuffle]
    have a : ∀ b ∈ l.permutations, b.Perm l := fun _ => List.perm_of_mem_permutations
    have e := h.permutations
    generalize l.permutations = L, k.permutations = M at *
    induction e using List.Perm.recOnSwap' with
    | nil => exact .refl _
    | cons x _ ih => exact (Cheap.refl _).mul (ih (by grind))
    | @trans _ N _ e _ l r =>
      -- Glue at N by inserting its inverse diagonally.
      simpa [mul_assoc] using ((l a).mul (.refl (N.map (shuffle S.card)).prod⁻¹)).mul
        (r (by grind [List.Perm.mem_iff]))
    | swap' x y _ ih' =>
      simp at a
      have b := ih hi.2 (a.1.trans a.2.1.symm)
      simpa [mul_assoc] using (b.swap hp hi.1).mul (ih' a.2.2)

lemma Trade.words (t : Trade p) {K} (hK : 0 < K) :
    Joint p fun u v s t => K*t < s ∧ u = v := by
  /- Resolve the discrepancies in S one at a time. Choose the cost of each repair
  small enough to keep the strict inequality between the two energies. -/
  suffices ∃ S : Finset Pt, Joint p fun u v s t => K*t < s ∧
      (∀ i ∈ S, Cheap p i (univ.erase i) (u i) (v i)) ∧ ∀ i ∉ S, u i = v i by
    obtain ⟨S,hS⟩ := this
    induction S using Finset.induction_on <;> obtain @⟨u,v,s,t,A,B,hlt,h,e⟩ := hS
    · exact ⟨A,B,hlt,by ext; simp [e]⟩
    · rename_i i S hi ih
      obtain @⟨x,y,r,l,X,Y,x1,y1,f,g⟩ := h i (by simp) _ (sub_pos.mpr ((lt_div_iff₀' hK).mpr hlt))
      let z := Path.diag (p := p) (u i)⁻¹
      refine ih ⟨(A.mul z).mul Y,(B.mul z).mul X,?_,fun j hj => ?_,fun j hj => ?_⟩
      · nlinarith [Y.nonneg,div_mul_cancel₀ s hK.ne']
      · simpa [f j (by grind)] using ((h j (by simp [hj])).mul (.refl (u i)⁻¹)).mul (.refl (x j))
      by_cases a : j = i <;> simp_all
  obtain ⟨P,Q,h,he⟩ := t.amplify hK
  induction P,Q using Quotient.inductionOn₂ with | _ P Q =>
  have H i := (Multiset.coe_eq_coe.mp (h i)).map letter
  refine ⟨univ,ordered 8 P,ordered 8 Q,?_,?_,by simp⟩
  · have e : P.length = Q.length := by simpa using (H 0).length_eq
    rwa [mul_left_comm,e,mul_lt_mul_iff_right₀ (by positivity)]
  · intro i _
    simpa [Pt,read] using average hp (S:=univ.erase i) (by simp) (H i)

omit hp

/-! ## Realizing words in Euclidean spaces

In a group corner of the ultrafilters on strings, a letter can be realized
as an actual entry between common factors. Multiplication lets us realize
paths by tuples of strings of equal length. This is a specialization of the
ultrafilter-string argument of openai/math (fd4aeeb2, Apache-2.0).
-/

open Filter
attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

abbrev Str := FreeMonoid ℂ
abbrev U := Ultrafilter Str
abbrev V n := EuclideanSpace ℂ (Fin (n+1))
abbrev vec n (x : Str) : V n := WithLp.toLp 2 (fun j => x.toList[j.val]?.getD 0)

/-! ## The group at an idempotent of a minimal left ideal -/

open Subsemigroup

open Set in
theorem exists_group_corner :
    ∃ p : U, ∃ e : corner p, ∀ y : corner p, e*y=y ∧ ∃ v, v*y=e := by
  let L (a : U) := range (·*a)
  have C (a : U) := isCompact_range (Ultrafilter.continuous_mul_left a)
  have hL {a b} : a ∈ L b → L a ⊆ L b := by
    rintro ⟨c,rfl⟩ _ ⟨d,rfl⟩
    exact ⟨d*c,mul_assoc ..⟩
  let : Preorder U := Preorder.lift L
  obtain ⟨z,hz⟩ := zorn_ge_nonempty (α:=U) <| by
    intro c h hne
    have := hne.coe_sort
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun i : c => L i) h.directedOn.directed_val (fun _ => range_nonempty _)
      (fun i => C i) (fun i => (C i).isClosed)
    exact ⟨x,fun y hy => hL (mem_iInter.mp hx ⟨y,hy⟩)⟩
  obtain ⟨p,hpN,hp⟩ := exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left (L z)
    (range_nonempty _) (C z) (fun x _ y hy => hL hy (mem_range_self x))
  refine ⟨p,⟨p,p,by simp [hp]⟩,fun y => ?_⟩
  obtain ⟨hpy,hyp⟩ := (mem_corner_iff hp).mp y.prop
  obtain ⟨v,hv⟩ : p ∈ L y.val := hz (hL (hyp ▸ hL hpN (mem_range_self y.val))) hpN
  exact ⟨Subtype.ext hpy,⟨_,v,rfl⟩,Subtype.ext (by simp [mul_assoc,hpy,hv,hp])⟩

/-! ## Interpreting free words -/


@[local simp] abbrev col (l : List Row) z := FreeMonoid.ofList (l.map (eval z))

lemma geo (l : List Row) x y :
    dist (vec l.length (col l x)) (vec l.length (col l y))^2 = E l * dist x y ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [EuclideanSpace.dist_sq_eq] at ih ⊢
    simpa [Fin.sum_univ_succ,dist_eq_norm,← mul_sub,mul_pow,add_mul] using ih

include hp in
lemma Trade.ramsey (t : Trade p) {a : Pt → Space 2}
    (g : _root_.Congruent a p) : Ramsey a := by
  intro r _
  by_contra! h
  choose χ hχ using fun n => h (Module.finrank ℝ (V n)) Module.finrank_pos
  let ι n := (stdOrthonormalBasis ℝ (V n)).repr
  obtain ⟨β,hβ,hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension Pt (Fin r)
  -- Synchronization. If Hales–Jewett gives N coordinates, we can prepare
  -- a single word realizing each of the squared scales A/k for 1 ≤ k ≤ N.
  -- Take N! identical blocks. In a line with k variable letters,
  -- read N!/k - 1 of each variable letter's blocks at high scale.
  let m := (Fintype.card β).factorial
  obtain @⟨w,_,s,t,hs,ht,hst,rfl⟩ := t.words hp (show 0 < (m:ℝ)+1 by positivity)
  let A := m*(s-t)
  have hA : 0 < A := mul_pos (by positivity) (by nlinarith [ht.nonneg])
  let point n x := (√A)⁻¹ • ι n (vec n x)
  let c (x : Str) := χ x.toList.length (point _ x)
  obtain ⟨W,hW⟩ : ∃ u, ∀ k : ℕ, 0 < k → k ≤ Fintype.card β → Path p u (A/k) := by
    refine ⟨?_,fun k l r => ?_⟩; swap
    obtain ⟨_|n,e⟩ : k ∣ m := Nat.dvd_factorial l r
    · simp [m,Nat.factorial_ne_zero] at e
    have he : n ≤ m := by nlinarith
    have := prodPath (List.replicate n s ++ List.replicate (m-n) t) fun x e =>
      show Path p w x by simp at e; grind
    simp [Nat.add_sub_of_le he] at this
    convert this.mul (.row (√(s-(m+1)*t),0)) using 1
    simp [Nat.cast_sub he,Real.sq_sqrt (sub_nonneg.mpr hst.le),A]
    field_simp; rw [e]; push_cast; ring
  -- Interpret the words in a group and read off the ultrafilter colors.
  obtain ⟨b,o,h⟩ := exists_group_corner
  choose inv hinv using fun x => (h x).2
  let : Group (corner b) := @Group.ofLeftAxioms _ _ ⟨inv⟩ ⟨o⟩ mul_assoc (fun x => (h x).1) hinv
  let f z : corner b := ⟨_,pure (FreeMonoid.of z),rfl⟩
  let F x := (FreeGroup.lift (fun z : Letter => f z.val * (f 0)⁻¹) x).val
  choose C hC using fun x => (Ultrafilter.map c (F x)).eq_pure_of_finite
  obtain ⟨l,k,hk⟩ := hHJ fun x => C (univ.toList.map fun j => W (x j)).prod
  let S := univ.filter fun j => l.idxFun j = none
  have hS : 0 < S.card := by simpa [S,card_pos,Finset.Nonempty] using l.proper
  let v j : ℝ := if l.idxFun j = none then A/S.card else 0
  have a j : Path p (fun i => W (l i j)) (v j) := by
    cases e : l.idxFun j <;> simp [v,Combinatorics.Line.coe_apply,e]
    · exact hW _ hS (card_le_univ _)
    · exact .diag _
  -- The line has squared scale A. Realize it by ordinary strings with the
  -- specified color, then use our coloring's normalization by 1/√A.
  have hits {w s} (hw : Path p w s) (q : Pt → Str → Prop)
      (h : ∀ i, ∀ᶠ x in F (w i), q i x) :
      ∃ l : List Row, E l = s ∧ ∀ i, q i (col l (p i)) := by
    let rows (x : Str) := x.toList.map ((0:ℂ),·)
    induction hw generalizing q with
    | diag =>
      obtain ⟨x,hx⟩ := (eventually_all.mpr h).exists
      exact ⟨rows x,by simpa [rows,Function.comp_def] using hx⟩
    | row a =>
      let d := b * ((f 0)⁻¹).val
      have e z : F (letter z) = b * pure (FreeMonoid.of z) * d := by
        unfold d; rw [← mul_assoc]
        change _ = (f z * (f 0)⁻¹).val
        by_cases h : z = 0 <;> simp [letter,F,h]
      simp [e,Ultrafilter.eventually_mul] at h
      obtain ⟨x,hx⟩ := (eventually_all.mpr h).exists
      obtain ⟨y,hy⟩ := (eventually_all.mpr hx).exists
      exact ⟨rows x ++ a :: rows y,by simpa [rows,Function.comp_def,mul_assoc] using hy⟩
    | mul _ _ l r =>
      simp [F,Ultrafilter.eventually_mul] at h
      obtain ⟨x,rfl,ex⟩ := l _ h
      obtain ⟨y,rfl,ey⟩ := r _ ex
      exact ⟨x++y,by simpa using ey⟩
  obtain ⟨l,hl,hcol⟩ := hits (prodPath _ fun j _ => a j) (fun _ y => c y = k) fun i => by
    change {k} ∈ Ultrafilter.map c (F _); rw [hC]; exact hk i
  replace hl : E l = A := hl.trans (by unfold S at hS; simp [v,S,←sum_filter]; field_simp)
  obtain ⟨i,hi⟩ := hχ l.length (fun i => point l.length (col l (p i))) (by
    intro i j
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [point,dist_smul₀,mul_pow,geo,-E,hl,Real.sq_sqrt hA.le,hA.ne',g.dist_eq]) k
  apply hi; specialize hcol i; unfold c col at hcol
  rwa [FreeMonoid.toList_ofList,List.length_map] at hcol
