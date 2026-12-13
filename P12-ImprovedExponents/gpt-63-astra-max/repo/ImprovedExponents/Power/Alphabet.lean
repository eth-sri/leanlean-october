module
public import ImprovedExponents.Power.Product

/-! The finite alphabet of a block. Assign square pairs of row labels to distinct
inner sets, discard the leaves that cannot contribute, and retain the two linear
forms at each remaining leaf. Only these finite tables go in the program. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Power
open ThreeSumApsp Finset

variable {L m : ℕ}

theorem layout (hm : m ≤ L) : Nonempty (Layout L m) := by
  let S := powersetCard m (univ : Finset (Fin L))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (K0 L m) × Fin (K0 L m)) (β := ↥S)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]; simp only [S,card_powersetCard,card_univ,Fintype.card_fin];exact Nat.sqrt_le _)
  have e : Fin (N0 L m) ≃ OuterStr L m := Fintype.equivOfCardEq (by rw [Fintype.card_fin];simp [OuterStr,N0])
  exact ⟨hm,e,e,Fintype.equivOfCardEq (by rw [Fintype.card_fin];simp [InnerStr,D]),fun p => (f p).1,
    fun p => (mem_powersetCard.mp (f p).2).2, fun _ _ h => f.injective (Subtype.ext h)⟩

def Lin (a d : ℕ) (f : Data → ℤ) :=
  ∃ c : Data, ∀ X, (∑ i ∈ range a, ∑ j ∈ range d, c i j * X i j) = f X

namespace Lin
variable {a d : ℕ}

private theorem coord (i : Fin a) (j : Fin d) : Lin a d (fun X => X i j) :=
  ⟨fun u v => if (i:ℕ) = u ∧ (j:ℕ) = v then 1 else 0, by simp [ite_and,ite_mul]⟩
private theorem zero : Lin a d (fun _ => 0) := ⟨fun _ _ => 0,by simp⟩
private theorem mul {f} (k : ℤ) (h : Lin a d f) : Lin a d (fun X => f X * k) := by
  obtain ⟨c,h⟩ := h
  exact ⟨fun i j => c i j * k,fun X => by simp [← h,sum_mul,mul_right_comm _ k]⟩
private theorem sum {ι} [Fintype ι] (f : ι → Data → ℤ) (h : ∀ i, Lin a d (f i)) :
    Lin a d (fun X => ∑ i, f i X) := by
  unfold Lin at h
  choose c hc using h
  refine ⟨fun i j => ∑ r, c r i j, fun X => ?_⟩
  simp only [← hc,sum_mul]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun _ _ => sum_comm
end Lin

def left (b : Layout L m) (l : Leaf L) (X : Data) :=
  Phi l (bandArrayL (N := bandSize L m) b (Matrix.of fun i j => X i j) 0)
def right (b : Layout L m) (l : Leaf L) (Y : Data) :=
  Psi l (bandArrayR (N := bandSize L m) b (Matrix.of fun j i => Y i j) 0)

theorem both (b : Layout L m) (l : Leaf L) :
    Lin (bandSize L m) (D m) (left b l) ∧ Lin (bandSize L m) (D m) (right b l) := by
  constructor <;> (first | unfold left Phi bandArrayL arrayL | unfold right Psi bandArrayR arrayR)
  all_goals
    apply Lin.sum; intro u
    apply Lin.mul
    split
    · simp only [bandFamilyL,bandFamilyR,Matrix.sum_apply]
      apply Lin.sum;intro j
      first | by_cases hh : b.table j = innerSetL u | by_cases hh : b.table j = innerSetR u
      · simp only [if_pos hh,rowBlock,colBlock,Matrix.of_apply,padRows,padCols]
        split
        · exact Lin.coord ⟨_,by assumption⟩ _
        · exact Lin.zero
      · simp only [hh,if_false]; exact Lin.zero
    · exact Lin.zero

def alphabet L m := univ.filter fun l : Leaf L => (P0Levels l).card ≤ m

def letter (L m i : ℕ) : Leaf L :=
  if h : i < (alphabet L m).card then ((alphabet L m).equivFin.symm ⟨i,h⟩).val else fun _ => .P0

theorem sum_letters {A : Type} [AddCommMonoid A] (L m : ℕ) (f : Leaf L → A) :
    ∑ i ∈ range (alphabet L m).card, f (letter L m i) = ∑ l ∈ alphabet L m, f l := by
  rw [← Fin.sum_univ_eq_sum_range,← sum_coe_sort (alphabet L m) f]
  refine Fintype.sum_equiv (alphabet L m).equivFin.symm _ _ ?_; intro i; simp [letter]

theorem sum_active {A : Type} [AddCommMonoid A] (b : Layout L m) (i j : ℕ) (f : Leaf L → A) :
    ∑ l ∈ range (alphabet L m).card with decide (Leaf.Contributes (letter L m l)
        (outStrOfPos b i j)), f (letter L m l) =
      ∑ l : Leaf L with Leaf.Contributes l (outStrOfPos b i j), f l := by
  simp only [sum_filter,decide_eq_true_eq]
  rw [sum_letters L m (fun l => if Leaf.Contributes l (outStrOfPos b i j) then f l else 0)]
  apply sum_subset (subset_univ _)
  intro l _ h
  refine if_neg fun hl => h (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [← card_innerSetO_outStrOfPos b i j]
  refine card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,?_⟩
  have hh := hl w
  rw [(mem_filter.mp hw).2] at hh
  exact (show ∀ x : OutVar, Term.P0.Contributes x → x.IsInner by decide) _ hh

def fromLayout (b : Layout L m) (t : ℕ) : Code :=
  ⟨bandSize L m,D m,m,t,(alphabet L m).card,
   fun s l => if s then (both b (letter L m l)).2.choose else (both b (letter L m l)).1.choose,
   fun i j l => decide (Leaf.Contributes (letter L m l) (outStrOfPos b i j)),
   fun l => m - (P0Levels (letter L m l)).card⟩

theorem sound (b : Layout L m) (t : ℕ) : (fromLayout b t).Sound := by
  refine ⟨bandSize_pos b.hmL,Nat.pow_pos (by decide),fun _ _ => Nat.sub_le ..,?_⟩
  intro X Y i hi j hj
  change i < bandSize L m at hi
  change j < bandSize L m at hj
  have h := Mult_bandArray_eq_mul b (Matrix.of fun x y => X x y) (Matrix.of fun y x => Y x y)
    ⟨i,hi⟩ ⟨j,hj⟩
  simp only [bandOf,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Mult,Matrix.mul_apply,Matrix.of_apply] at h
  change dot (D m) X Y i j = _
  rw [dot,← Fin.sum_univ_eq_sum_range,← h,← sum_active]
  exact sum_congr rfl fun l _ => congrArg₂ (· * ·)
    ((both b (letter L m l)).1.choose_spec X).symm ((both b (letter L m l)).2.choose_spec Y).symm
end ImprovedExponents.Power
