module

public import QPBT.Pauli.Basis

/-! # Perfect play by compatible readouts on two copies of the register -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum
open DistanceCalculus

noncomputable section

variable {I J α β γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype α] [Fintype β] [Fintype γ]

variable {P : PauliParams}

namespace RealPVM

abbrev Bit (I : Type) [Fintype I] [DecidableEq I] := RealPVM (ZMod 2) I

variable (M : RealPVM α I)

def left (J : Type) [Fintype J] [DecidableEq J] : RealPVM α (I × J) :=
  ⟨M.toPVM.left _, fun a => by
    change heteroKron (M.M.effect a)ᵀ (1 : Op J)ᵀ = _
    rw [M.tr, Matrix.transpose_one]; rfl⟩

def right (J : Type) [Fintype J] [DecidableEq J] : RealPVM α (J × I) :=
  ⟨M.toPVM.right _, fun a => by
    change heteroKron (1 : Op J)ᵀ (M.M.effect a)ᵀ = _
    rw [M.tr, Matrix.transpose_one]; rfl⟩

theorem signed_map [DecidableEq α] [DecidableEq β] (f : α → β) (c : β → ℂ) :
    (M.map f).signed c = M.signed fun i => c (f i) := signed_post _ _ _

variable (A B : Bit I)

def val := A.signed pauliPhaseSign

private theorem sum_two {V : Type} [AddCommMonoid V] (f : ZMod 2 → V) :
    ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two _

private theorem spectral (i) : A.E i = (2:ℂ)⁻¹ • (1 + pauliPhaseSign i • A.val) := by
  rw [← A.sum_E, val, PVM.signed, sum_two, sum_two]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) i with rfl|rfl <;>
    norm_num [pauliPhaseSign] <;> module

theorem ext_val {A B : Bit I} (h : A.val = B.val) : A = B := by
  ext1 i; rw [spectral, h, ← spectral]

variable (h : Commute A.val B.val)
include h in
theorem compat (i j) : Commute (A.E i) (B.E j) := by
  rw [spectral, spectral]
  exact ((Commute.one_left _).add_left (((Commute.one_right _).add_right
    (h.smul_right _)).smul_left _)).smul_left _ |>.smul_right _

def joint (h : Commute A.val B.val) : RealPVM (ZMod 2 × ZMod 2) I :=
  .of (fun ij => A.E ij.1 * B.E ij.2)
    (fun ij => (A.proj _).mul (B.proj _) (compat A B h _ _))
    (by intro ij; rw [Matrix.transpose_mul, PVM.E, PVM.E, A.tr, B.tr, (compat A B h _ _).eq])
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum])

@[simp] theorem joint_E (ij) : (A.joint B h).E ij = A.E ij.1 * B.E ij.2 := rfl

@[simp] theorem fst : (A.joint B h).map Prod.fst = A := by
  ext1 i; simp [map_E, Fintype.sum_prod_type, ← Finset.mul_sum]

@[simp] theorem snd : (A.joint B h).map Prod.snd = B := by
  ext1 i; simp [map_E, Fintype.sum_prod_type, ← Finset.sum_mul]

@[simp] theorem val_parity (b : ZMod 2) :
    ((A.joint B h).map (fun p => b + (p.1 + p.2))).val = pauliPhaseSign b • (A.val * B.val) := by
  rw [val, signed_map, val, val]
  simp only [PVM.signed, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.smul_sum,
    phaseSign_add, smul_mul_smul, smul_smul, joint_E]

end RealPVM

namespace RealPVM

variable (A B : Bit I)

@[simp] theorem val_left (J : Type) [Fintype J] [DecidableEq J] :
    (A.left J).val = heteroKron A.val 1 := (heteroKron_left_sum_smul pauliPhaseSign A.E (1 : Op J)).symm

@[simp] theorem val_right (J : Type) [Fintype J] [DecidableEq J] :
    (A.right J).val = heteroKron 1 A.val := (heteroKron_right_sum_smul pauliPhaseSign A.E (1 : Op J)).symm

def product (h : Commute A.val B.val) : Bit I := (A.joint B h).map fun p => 0 + (p.1 + p.2)

@[simp] theorem val_product (h) : (A.product B h).val = A.val * B.val := by
  rw [product, val_parity]; simp [pauliPhaseSign]

def tensor : Bit (I × I) := (A.left I).product (B.right I) (by
  rw [val_left, val_right]; exact left_right_commute _ _)

@[simp] theorem val_tensor : (A.tensor B).val = heteroKron A.val B.val := by
  simp [tensor, heteroKron_mul]

variable (h : B.val * A.val = -(A.val * B.val))

include h in
theorem mixed : Commute (A.tensor B).val (B.tensor A).val := by
  simp only [Commute, SemiconjBy, val_tensor, heteroKron_mul, h]
  ext; simp [heteroKron, Matrix.kronecker]

/-- Two copies of the same pair of anticommuting observables, so no
choice of a qubit factor or change of basis is necessary. -/
def board (h : B.val * A.val = -(A.val * B.val)) : Fin 9 → Bit (I × I) :=
  ![A.left I, A.right I, A.tensor A,
    B.right I, B.left I, B.tensor B,
    A.tensor B, B.tensor A, (A.tensor B).product (B.tensor A) (mixed A B h)]

theorem board_law (i : Fin 6) :
    let v := fun k => (A.board B h (magicVariable i k)).val
    Commute (v 0) (v 1) ∧ v 2 = pauliPhaseSign (magicParity i) • (v 0 * v 1) := by
  fin_cases i <;> norm_num [board, magicVariable, magicParity, pauliPhaseSign,
    Commute, SemiconjBy, heteroKron_mul, h, Fin.mk.injEq] <;>
    try constructor
  all_goals ext <;> simp [heteroKron, Matrix.kronecker]

end RealPVM

section
open _root_.Polynomial
variable (x v : P.Point) (e : P.Register)

def line (d : ℕ) (i : Fin (d+1)) : P.K :=
  (pauliEncoded (fun y => C (e y)) fun j => C (x j) + X * C (v j)).coeff i

theorem eval_line {d : ℕ} (hv : ∑ i, (if v i = 0 then 0 else 1) ≤ d) (t : P.K) :
    lowDegreeEval (line x v e d) t = pauliEncoded e (x + t • v) := by
  let p := pauliEncoded (fun y => C (e y)) fun j => C (x j) + X * C (v j)
  have hp : p.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro y _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun i _ => ?_).trans hv))
    by_cases h : v i = 0 <;> cases y i <;> simp [h]
    all_goals compute_degree!
  unfold lowDegreeEval line
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t ^ i),
    ← eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [p, pauliEncoded, dotProduct, pauliIndicator, eval_finsetSum, eval_prod, apply_ite, mul_comm t]
end

namespace RealPVM
variable [DecidableEq α] [DecidableEq β] (M : RealPVM α I)

theorem left_map (f : α → β) (J : Type) [Fintype J] [DecidableEq J] :
    (M.map f).left J = (M.left J).map f := by
  ext1 b
  rw [map_E]
  change heteroKron ((M.map f).E b) 1 = _
  rw [map_E, heteroKron_finset_sum_left]
  exact Finset.sum_congr rfl fun i _ => by split <;> [rfl; simp [heteroKron]]

theorem map_const [DecidableEq γ] (N : RealPVM γ I) (b : β) :
    M.map (fun _ => b) = N.map (fun _ => b) := by
  ext1 c; by_cases h : b = c <;> simp [map_E, h]

private theorem mul_map (f g : α → β) (i j) :
    (M.map f).E i * (M.map g).E j = ∑ k, if f k = i ∧ g k = j then M.E k else 0 := by
  rw [map_E, map_E, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · by_cases h : f k = i <;> simp [h, mul_ite]
  · intro l _ hl
    simp [ite_mul, mul_ite, PVM.E, projective_effect_mul_effect_eq_zero _ M.proj hl.symm]
  · simp

end RealPVM

/-- A common projective measurement whose two readouts always win. -/
inductive Together [DecidableEq α] (R : α → α → Prop) : RealPVM α I → RealPVM α I → Prop where
  | map {β : Type} [Fintype β] [DecidableEq β] (M : RealPVM β I) (f g : β → α)
    (h : ∀ k, R (f k) (g k)) : Together R (M.map f) (M.map g)

theorem Together.effects [DecidableEq α] {R : α → α → Prop} {A B : RealPVM α I}
    (h : Together R A B) (a b) :
    Commute (A.E a) (B.E b) ∧ (¬R a b → A.E a * B.E b = 0) := by
  cases h with
  | map M f g h =>
    constructor
    · simp only [Commute, SemiconjBy, RealPVM.mul_map, and_comm]
    intro h'
    rw [RealPVM.mul_map]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun ⟨e,d⟩ => h' (e ▸ d ▸ h i)

open RealPVM

namespace Honest

variable (z : P.Seed)

def read (W) := (basis P W).map (readBit z W)

@[simp] theorem val_read (W) : (read z W).val = τ W (label z W) := by
  simp only [read, val, signed_map, read_eq]; rfl

theorem twist : (read z .Z).val * (read z .X).val =
    pauliPhaseSign (pauliGamma P.trace z) • ((read z .X).val * (read z .Z).val) := by
  rw [val_read, val_read, τ_twist]; rfl

variable (h : pauliGamma P.trace z ≠ 0)
include h in
theorem anti : (read z .Z).val * (read z .X).val = -((read z .X).val * (read z .Z).val) := by
  rw [twist]; simp [pauliPhaseSign,h]

def square (h : pauliGamma P.trace z ≠ 0) := (read z .X).board (read z .Z) (anti z h)

def single (W) := (read z W).left P.Register

theorem comm (he : pauliGamma P.trace z = 0) : Commute (single z .X).val (single z .Z).val := by
  have ht := twist z
  simp [pauliPhaseSign, he] at ht
  simp [Commute, SemiconjBy, single, heteroKron_mul, ht]

def pair : RealPVM P.Answer (P.Register × P.Register) :=
  if h : pauliGamma P.trace z = 0 then
    ((single z .X).joint (single z .Z) (comm z h)).map .pairBits
  else (single z .X).map fun _ => .pairBits 0

def cell (j : Fin 9) :=
  if h : pauliGamma P.trace z = 0 then single z (if j = 0 then .X else .Z)
  else square z h j

def triple (i : Fin 6) (a : ZMod 2 × ZMod 2) := ![a.1, a.2, magicParity i + (a.1 + a.2)]

def table (h : pauliGamma P.trace z ≠ 0) (i) :=
  (square z h (magicVariable i 0)).joint (square z h (magicVariable i 1))
    (board_law _ _ (anti z h) i).1

def constraint (i : Fin 6) : RealPVM P.Answer (P.Register × P.Register) :=
  if h : pauliGamma P.trace z = 0 then (single z .X).map fun _ => .msTriple 0
  else (table z h i).map fun p => .msTriple (triple i p)

theorem marginal (i k) : (table z h i).map (fun p => triple i p k) = square z h (magicVariable i k) := by
  fin_cases k
  · exact fst _ _ _
  · exact snd _ _ _
  · apply ext_val
    exact (val_parity _ _ _ _).trans (board_law _ _ (anti z h) i).2.symm

end Honest

theorem Together.flip [DecidableEq α] {A B : RealPVM α I} {R S : α → α → Prop}
    (h : Together (fun a b => R a b ∧ S b a) A B) : Together (fun a b => S a b ∧ R b a) B A := by
  cases h with | map M f g h => exact .map M g f fun i => (h i).symm

namespace Honest

def main (P : PauliParams) (W) := (basis P W).left P.Register

def answer : P.Question → RealPVM P.Answer (P.Register × P.Register)
  | (.point W,z) => (main P W).map fun e => .value (pauliEncoded e (pauliPointBlock W z))
  | (.aline W,z) => (main P W).map fun e => .alinePoly
      (line (pauliPointBlock W z) (Pi.single (pauliChiIndex P P.enc z.2.2.1) 1) e P.d)
  | (.dline W,z) => (main P W).map fun e => .dlinePoly
      (line (pauliPointBlock W z) z.2.2.2.1 e (P.m * P.d))
  | (.pauli W,_) => (main P W).map .pauliOutcome
  | (.pairW W,z) => (single z W).map .bit
  | (.variable j,z) => (cell z j).map .bit
  | (.constraint i,z) => constraint z i
  | (.pair,z) => pair z

variable (z : P.Seed)

def good (t u) := Together (fun a b => wins z t u a b ∧ wins z u t b a)
  (answer (ask z t)) (answer (ask z u))

theorem swap (t u) : good z t u = good z u t := by
  exact propext ⟨Together.flip, Together.flip⟩

theorem loop (t) : good z t t := by
  have aux {β} [Fintype β] [DecidableEq β] (M : RealPVM β (P.Register × P.Register))
      (f : β → P.Answer) (hv : ∀ i, validPauliAnswer t (f i)) :
      Together (fun a b => wins z t t a b ∧ wins z t t b a) (M.map f) (M.map f) :=
    .map _ _ _ fun i => by simp [wins, ask, pauliWin, hv]
  unfold good ask
  cases t <;> rw [answer] <;> first | apply aux; intro; rfl | simp only [pair, constraint]; split <;> apply aux <;> intro <;> rfl

theorem axis (W) : good z (.point W) (.aline W) := by
  unfold good ask
  rw [answer, answer]
  apply Together.map
  intro i
  simp [wins, ask, pauliWin, validPauliAnswer]
  apply decide_eq_true
  intro t h
  rw [h]
  apply eval_line
  simpa [Pi.single_apply, ite_eq_right_iff] using P.hd

theorem diagonal (W) : good z (.point W) (.dline W) := by
  unfold good ask
  rw [answer, answer]
  apply Together.map
  intro i
  simp [wins, ask, pauliWin, validPauliAnswer]
  apply decide_eq_true
  intro t h
  rw [h]
  apply eval_line
  calc
    _ ≤ ∑ _ : Fin P.m, P.d := Finset.sum_le_sum fun _ _ => by split <;> [simp; exact P.hd]
    _ = _ := by simp

theorem pauli (W) : good z (.point W) (.pauli W) := by
  unfold good ask
  rw [answer, answer]
  apply Together.map; intro; simp [wins, ask, pauliWin, validPauliAnswer]

theorem pointPair (W) : good z (.point W) (.pairW W) := by
  unfold good ask
  rw [answer, answer, single, read, left_map, map_map, main]
  apply Together.map
  intro
  cases W <;> simp [wins, ask, pauliWin, validPauliAnswer, readBit] <;> exact .inr rfl

theorem pointX : good z (.point .X) (.variable 0) := by
  have h (w : P.Seed) : cell w 0 = single w .X := by unfold cell; split <;> rfl
  unfold good ask
  rw [answer, answer, h, single, read, left_map, map_map, main]
  apply Together.map
  intro
  simp [wins, ask, pauliWin, validPauliAnswer, readBit]
  exact .inr rfl

theorem pointZ : good z (.point .Z) (.variable 4) := by
  have h (w : P.Seed) : cell w 4 = single w .Z := by unfold cell; split <;> rfl
  unfold good ask
  rw [answer, answer, h, single, read, left_map, map_map, main]
  apply Together.map
  intro
  simp [wins, ask, pauliWin, validPauliAnswer, readBit]
  exact .inr rfl

theorem pairEdge (W) : good z (.pairW W) .pair := by
  unfold good ask
  rw [answer, answer]
  let w := pauliMap P P.enc .pair z
  change Together _ ((single w W).map .bit) (pair w)
  unfold pair
  split
  · rename_i h
    cases W
    · conv => arg 2; rw [← fst (single w .X) (single w .Z) (comm w h), map_map]
      apply Together.map; intro; simp [wins, ask, pauliWin, validPauliAnswer]
    · conv => arg 2; rw [← snd (single w .X) (single w .Z) (comm w h), map_map]
      apply Together.map; intro; simp [wins, ask, pauliWin, validPauliAnswer]
  · rename_i h
    rw [map_const _ (single w W)]
    apply Together.map; intro; simp [wins, ask, pauliWin, validPauliAnswer]
    classical exact decide_eq_true (.inl h)

theorem magicEdge (i k) : good z (.constraint i) (.variable (magicVariable i k)) := by
  unfold good ask
  rw [answer, answer]
  let w := pauliMap P P.enc .pair z
  change Together _ (constraint w i) ((cell w (magicVariable i k)).map _)
  have hm : ∃ j, magicVariable i j = magicVariable i k := ⟨_,rfl⟩
  unfold constraint
  split
  · rename_i h
    rw [map_const _ (cell w _)]
    apply Together.map
    intro
    simp [wins, ask, pauliWin, validPauliAnswer, hm]
    exact .inl h
  · rename_i h
    rw [cell, dif_neg h, ← marginal, map_map]
    apply Together.map
    intro p
    simp [wins, ask, pauliWin, validPauliAnswer, hm]
    apply decide_eq_true
    exact .inr ⟨by simp [triple, Fin.sum_univ_three, add_left_comm (p.1+p.2) (magicParity i), CharTwo.add_self_eq_zero], k, rfl, rfl⟩

theorem edges (e) (he : e ∈ pauliEdges) : Sym2.lift ⟨good z, swap z⟩ e := by
  simp only [pauliEdges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with (((⟨t,rfl⟩ | ((⟨W,rfl⟩ | ⟨W,rfl⟩) | ⟨W,rfl⟩)) |
    (⟨W,rfl⟩ | rfl | rfl)) | ⟨W,rfl⟩) | ⟨⟨i,k⟩,rfl⟩
  exacts [loop z t, axis z W, diagonal z W, pauli z W, pointPair z W, pointX z, pointZ z,
    pairEdge z W, magicEdge z i k]

end Honest

theorem mirror [Nonempty I] (M : RealPVM α I) (a) :
    (heteroKron (M.E a) 1).mulVec (normalizedEPRState I) =
      (heteroKron 1 (M.E a)).mulVec (normalizedEPRState I) := by
  ext ⟨i,j⟩
  simpa [heteroKron, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    normalizedEPRState, Matrix.one_apply, PVM.E] using congrFun (congrFun (M.tr a) j) i

theorem vanish [Nonempty I] (M N : RealPVM α I) (a b) (h : M.E a * N.E b = 0) :
    Matrix.toEuclideanLin (heteroKron (M.E a) (N.E b)) (normalizedEPRState I) = 0 := by
  have eq : heteroKron (M.E a) (N.E b) = heteroKron (M.E a) (1 : Op I) *
      heteroKron (1 : Op I) (N.E b) := by rw [heteroKron_mul, mul_one, one_mul]
  apply PiLp.ext
  intro i
  change (_ *ᵥ normalizedEPRState I) i = 0
  rw [eq, ← Matrix.mulVec_mulVec, ← mirror, Matrix.mulVec_mulVec, heteroKron_mul, h]
  simp [heteroKron]

open Honest

/-- On the EPR state, support-wise common readouts give a perfect SPCC strategy. -/
theorem exists_spcc_value_one (P : PauliParams) :
    ∃ S : SymmetricPauliStrategy P
        (fixedFieldModel P.q P.is_admissible_size).K,
      S.IsPauliSPCC P
          (binaryRepresentation
            (fixedFieldModel P.q P.is_admissible_size)) ∧
      S.toStrategy.value
          (pauliGame P
            (binaryRepresentation
              (fixedFieldModel P.q P.is_admissible_size))
            (fixedBinTrace
              (fixedFieldModel P.q P.is_admissible_size))) = 1 := by
  let S : SymmetricPauliStrategy P P.K := {
    ι := P.Register × P.Register
    ψ := normalizedEPRState _
    ψ_norm := epr_norm _
    ψ_swap := by ext ⟨i,j⟩; simp [reindexState, normalizedEPRState, eq_comm]
    meas := fun x => (answer x).povm }
  have h (x y : P.Question) (hxy : P.test.μ (x,y) ≠ 0) :
      Together (fun a b => P.test.decide x y a b ∧ P.test.decide y x b a) (answer x) (answer y) := by
    have hs : (x,y) ∈ (pauliQuestionPMF P P.enc).support := (PMF.mem_support_iff _ _).2 hxy
    obtain ⟨⟨e,z⟩, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact edges z _ e.property
  refine ⟨S, ⟨fun x => (answer x).proj, fun x => mirror (answer x),
    fun x y hxy a b => ((h x y hxy.ne').effects a b).1⟩, ?_⟩
  have mass : ∑ p, (P.test.μ p).toReal = 1 := by
    have eq := (ENNReal.tsum_toReal_eq P.test.μ.apply_ne_top).symm
    rwa [PMF.tsum_coe, tsum_fintype, ENNReal.toReal_one] at eq
  unfold Strategy.value
  refine Eq.trans ?_ mass
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases hp : P.test.μ (x,y) = 0
  · simp [hp]
  conv_rhs => rw [← mul_one (P.test.μ (x,y)).toReal, ← S.toStrategy.mass x y]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · rfl
  · rename_i hn
    have hz := vanish _ _ a b (((h x y hp).effects a b).2 fun e => hn e.1)
    change 0 = (inner ℂ (normalizedEPRState _) (Matrix.toEuclideanLin (heteroKron ((answer x).E a) ((answer y).E b)) (normalizedEPRState _))).re
    rw [hz]; simp

end

end MIPStarRE.QPBT.Palomar
