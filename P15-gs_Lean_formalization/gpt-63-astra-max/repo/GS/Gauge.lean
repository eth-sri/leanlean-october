module
public import GS.Blocks
public import GS.Spin

@[expose] public section

/-! # Normal form for the three layers

Use the phases on one row and column to normalize each middle factor.
The remaining common change of basis is the axis of the middle layer.
Allowing zeros makes the normalized parameter space compact. -/
noncomputable section
open Matrix Set RCLike
open scoped ComplexOrder
namespace GS
variable {K : Type} [RCLike K] {q : ℕ} {o : Fin q}

def Clean (o : Fin q) (Q A : M K q) := IsU A ∧
  ∀ i j, i = o ∨ j = o → 0 ≤ A i j / Q i j

lemma dephase (o : Fin q) (Q : M K q) {A : M K q} (a : IsU A) :
    ∃ B, ∃ x y : Fin q → K, Clean o Q B ∧ (∀ i, x i ∈ unitary K) ∧ (∀ j, y j ∈ unitary K) ∧
    ∀ i j, A i j = x i * B i j * y j := by
  choose z u v using fun i j => phase (A i j / Q i j)
  let x := fun i => z i o
  let y := fun j => star (z o o) * z o j
  have l (i) : x i ∈ unitary K := u i o
  have r (j) : y j ∈ unitary K := (unitary K).mul_mem (Unitary.star_mem (u o o)) (u o j)
  have h := (diagonal_u _).mpr l
  have g := (diagonal_u _).mpr r
  let B := (diagonal x)ᴴ * A * (diagonal y)ᴴ
  have e (i j) : A i j = x i * B i j * y j := by
    have d : diagonal x * B * diagonal y = A := by simp only [B,Matrix.mul_assoc,g.1,Matrix.mul_one,h.cancel']
    simpa using congr($d i j).symm
  refine ⟨B,x,y,⟨(h.adj.mul a).mul g.adj,?_⟩,l,r,e⟩
  intro i j m
  have b : B i j / Q i j = ↑‖A i j / Q i j‖ := by
    have := (u o o).1; have := (u i j).1; unfold x y at e
    grind only [div_eq_mul_inv]
  rw [b]; positivity

abbrev Rest (o : Fin q) := {i // i ≠ o}
abbrev Shell (K : Type) (o : Fin q) := (Rest o → M K 2) × (Fin q → M K 2)
abbrev Setup (K : Type) [RCLike K] (o : Fin q) := Axis K × M K q × M K q × Shell K o

def left (L : Rest o → M K 2) (r : Fin q) := if h : r = o then 1 else L ⟨r,h⟩

lemma shell_u (w : Shell K o) : w ∈ unitary (Shell K o) ↔
    (∀ i, IsU (w.1 i)) ∧ (∀ i, IsU (w.2 i)) := by
  simp [Unitary.mem_iff,Prod.ext_iff,funext_iff,IsU,star_eq_conjTranspose,forall_and]; tauto

lemma left_u {w : Shell K o} (hw : w ∈ unitary _) (i) : IsU (left w.1 i) := by
  unfold left; split; exact .one; exact ((shell_u w).mp hw).1 _

def domain (o : Fin q) (Q : M K q) : Set (Setup K o) :=
  univ ×ˢ {A | Clean o Q A} ×ˢ {B | Clean o Q B} ×ˢ unitary _

def join (p : Setup K o) : M K (q*2) := blocks.symm (Matrix.of fun i j =>
  left p.2.2.2.1 i * mid p.1 (p.2.1 i j) (p.2.2.1 i j) * p.2.2.2.2 j)

lemma normalized (o : Fin q) (Q : M K q) : {T | Shuffle T} = join '' domain o Q := by
  have flip (Y : Fin 2 → M K q) (i j) : flipGrid (diagonal Y) i j = pair (Y 0 i j) (Y 1 i j) := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two,pair]
  ext T; rw [mem_ofPred_eq,shuffle_iff]
  constructor
  · rintro ⟨R,M,L,r,m,l,t⟩
    obtain ⟨C,x,y,c,u,v,e⟩ := dephase o Q (m 0)
    obtain ⟨D,z,w,d,s,p,f⟩ := dephase o Q (m 1)
    let X i := L i * pair (x i) (z i)
    let Y j := pair (y j) (w j) * R j
    have m (i) : IsU (X i) := (l i).mul ((diagonal_u _).mpr (Fin.forall_fin_two.mpr ⟨u i,s i⟩))
    have n (i) : IsU (Y i) := IsU.mul ((diagonal_u _).mpr (Fin.forall_fin_two.mpr ⟨v i,p i⟩)) (r i)
    obtain ⟨h,g⟩ := toAxis (m o)
    let F (i : Rest o) := X i.val * (X o)ᴴ
    refine ⟨(h,C,D,F,fun j => X o * Y j),⟨trivial,c,d,(shell_u _).mpr
      ⟨fun i => (m i.val).mul (m o).adj,fun j => (m o).mul (n j)⟩⟩,blocks.injective ?_⟩
    rw [join,RingEquiv.apply_symm_apply]
    apply Matrix.ext; intro i j
    have l' : left F i = X i * (X o)ᴴ := by unfold left; split; subst i; exact (m o).2.symm; rfl
    rw [t,mul_diagonal,diagonal_mul,flip,Matrix.of_apply,e,f,l',← g]
    have k (a b c d : K) : pair (a*c) (b*d) = pair a b * pair c d := by
      simp [pair,diagonal_mul_diagonal,Fin.forall_fin_two]
    simp only [k,Matrix.mul_assoc,(m o).cancel]; simp only [X,Y,Matrix.mul_assoc]
  · rintro ⟨⟨h,A,B,F⟩,⟨_,a,b,u⟩,rfl⟩
    obtain ⟨g,hg,s⟩ := fromAxis h
    refine ⟨fun j => gᴴ * F.2 j,![A,B],fun i => left F.1 i * g,
      fun j => hg.adj.mul (((shell_u _).mp u).2 j),Fin.forall_fin_two.mpr ⟨a.1,b.1⟩,
      fun i => (left_u u i).mul hg,?_⟩
    apply Matrix.ext; intro i j; simp [join,flip,← s,Matrix.mul_assoc]

/-- Uniqueness of the polar part at an anchor. We only need one of
 the two positive diagonal matrices to be nonsingular. -/
lemma polar {X Y Z W : M K 2} (x : IsU X) (y : IsU Y) (z : IsU Z) (w : IsU W)
    (a b : Fin 2 → K) (t : K) (h : ∀ i, 0 ≤ a i / t)
    (g : ∀ i, 0 ≤ b i / t) (n : ∀ i, a i / t ≠ 0)
    (e : X * diagonal a * Y = Z * diagonal b * W) : X * Y = Z * W := by
  have r := congr(Zᴴ * $e * Yᴴ)
  have s := congr(W * ($e)ᴴ * X)
  simp only [conjTranspose_mul,diagonal_conjTranspose,Matrix.mul_assoc,
    y.2,x.1,z.cancel,w.cancel',Matrix.mul_one] at r s
  rw [← Matrix.mul_assoc] at r s
  have k : Zᴴ * X = W * Yᴴ := by
    ext i j
    have m := add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h j) (n j).symm) (g i)
    have f := congr($r i j / t)
    have l := congr($s i j / star t)
    simp only [mul_diagonal,diagonal_mul,Pi.star_apply,mul_comm (b i),mul_comm (star (b i)),
      mul_div_assoc,← star_div₀] at f l
    rw [(IsSelfAdjoint.of_nonneg (h j)).star_eq,(IsSelfAdjoint.of_nonneg (g i)).star_eq] at l
    apply mul_left_cancel₀ m.ne'
    linear_combination f - l
  simpa only [Matrix.mul_assoc,z.cancel',y.1,Matrix.mul_one] using congr(Z * $k * Y)

def Full (A : M K q) := ∀ i j, A i j ≠ 0

lemma join_fibres {Q A B C D : M K q} {X Y : Shell K o} (hQ : Full Q)
    (i j : Axis K) (a : Clean o Q A) (b : Clean o Q B) (c : Clean o Q C) (d : Clean o Q D)
    (ha : Full A) (hb : Full B) (x : X ∈ unitary _) (y : Y ∈ unitary _) :
    join (i,A,B,X) = join (j,C,D,Y) ↔ X = Y ∧
      ((A = C ∧ B = D ∧ (i = j ∨ A = B)) ∨ (A = D ∧ B = C ∧ i = -j)) := by
  rw [← mid_fibres]
  have xr := ((shell_u _).mp x).2
  have yr := ((shell_u _).mp y).2
  simp only [join,blocks.symm.injective.eq_iff]
  constructor
  · intro h
    obtain ⟨g,u,e⟩ := fromAxis i
    obtain ⟨k,v,f⟩ := fromAxis j
    have t (r s) (m : r = o ∨ s = o) : left X.1 r * X.2 s = left Y.1 r * Y.2 s := by
      have w := polar ((left_u x r).mul u) (u.adj.mul (xr s)) ((left_u y r).mul v) (v.adj.mul (yr s))
        ![A r s,B r s] ![C r s,D r s] (Q r s)
        (Fin.forall_fin_two.mpr ⟨a.2 _ _ m,b.2 _ _ m⟩)
        (Fin.forall_fin_two.mpr ⟨c.2 _ _ m,d.2 _ _ m⟩)
        (Fin.forall_fin_two.mpr ⟨div_ne_zero (ha _ _) (hQ _ _),div_ne_zero (hb _ _) (hQ _ _)⟩)
        (by simpa only [Matrix.of_apply,← e,← f,pair,Matrix.mul_assoc] using congr($h r s))
      simpa only [Matrix.mul_assoc,u.cancel',v.cancel'] using w
    have l : X.2 = Y.2 := funext fun s => by simpa [left] using t o s (.inl rfl)
    have g : X = Y := Prod.ext (funext fun r => (yr o).unit.mul_right_cancel (by
      simpa [left,r.property,l] using t r.val o (.inr rfl))) l
    subst Y
    exact ⟨rfl,fun r s => (left_u x r).unit.mul_left_cancel ((xr s).unit.mul_right_cancel congr($h r s))⟩
  · rintro ⟨rfl,e⟩; simp only [e]
end GS
