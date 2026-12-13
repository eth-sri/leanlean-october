module

public import QPBT.Pauli.Amplify

/-! # Testing relations pointwise in the seed on a common Naimark dilation -/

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

local infixr:73 " ▶ " => Matrix.toEuclideanLin

section
variable [DecidableEq α] [Nonempty α]

abbrev anc (α I : Type) := I × Option α

def D (I α : Type) [DecidableEq I] [DecidableEq α] : Matrix (anc α I) I ℂ :=
  fun p i => if p = (i,none) then 1 else 0

@[simp] theorem D_iso : (D I α)ᴴ * D I α = 1 := by
  ext; simp [D, Matrix.mul_apply, Matrix.one_apply,eq_comm]

namespace POVM
variable (M : POVM α I)

def meas : Measurement α I := Measurement.ofSumEqOne M.effect
  (fun i => Matrix.nonneg_iff_posSemidef.mpr (M.pos i)) M.sum_eq_one

def lift : PVM α (anc α I) :=
  ⟨_, dilatedMeasurement_isProjective (Classical.arbitrary α) M.meas⟩

@[simp] theorem compression (a) : (D I α)ᴴ * M.lift.E a * D I α = M.effect a := by
  ext i j
  simpa [D, Matrix.mul_apply, lift, PVM.E] using!
    dilatedMeasurement_compression (Classical.arbitrary α) a M.meas i j

theorem gram_lift (a) : (M.lift.E a * D I α)ᴴ * (M.lift.E a * D I α) = M.effect a := by
  rw [Matrix.conjTranspose_mul, PVM.adj, Matrix.mul_assoc, ← Matrix.mul_assoc (M.lift.E a),
    PVM.idem, ← Matrix.mul_assoc, compression]

end POVM

namespace Strategy
variable (S : Strategy β β α α)

abbrev AB := anc α S.ιA × anc α S.ιB

def pad : EuclideanSpace ℂ S.AB := (D S.ιA α ⊗ₖ D S.ιB α) ▶ S.ψ

@[simp] theorem pad_norm : ‖S.pad‖ = 1 := (iso_norm (kron_iso D_iso D_iso) _).trans S.ψ_norm

def left (x : β) := (S.alice x).lift.left (anc α S.ιB)
def right (y : β) := (S.bob y).lift.right (anc α S.ιA)

theorem weight (x y : β) (a b : α) :
    ‖(S.right y).E b ▶ (S.left x).E a ▶ S.pad‖ ^ 2 = S.outcomeWeight x y a b := by
  let A := (S.alice x).lift
  let B := (S.bob y).lift
  have eq : (S.right y).E b * (S.left x).E a = heteroKron (A.E a) (B.E b) := by
    change heteroKron (1 : Op (anc α S.ιA)) (B.E b) * heteroKron (A.E a) (1 : Op (anc α S.ιB)) = _
    rw [heteroKron_mul, one_mul, mul_one]
  rw [← act_mul, eq, pad, ← act_mul, gram]
  simp only [heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, A, B, POVM.gram_lift]
  rfl

theorem nonneg (x y : β) (a b : α) : 0 ≤ S.outcomeWeight x y a b := by
  rw [← S.weight]; positivity

end Strategy
end

section
variable [DecidableEq β] [DecidableEq α] [Nonempty α]

theorem uniform_map [Nonempty γ] (f : γ → β) (g : β → ℝ) :
    ∑ b, (((PMF.uniformOfFintype γ).map f) b).toReal * g b = 𝔼 a, g (f a) := by
  simp (disch := intro; intro; split <;> simp [PMF.apply_ne_top]) only
    [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [PMF.uniformOfFintype_apply, apply_ite, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

namespace Strategy
variable (S : Strategy β β α α) (G : Game β β α α)

def loss (x y : β) := ∑ a, ∑ b,
  if G.decide x y a b then 0 else S.outcomeWeight x y a b

theorem loss_nonneg (x y) : 0 ≤ S.loss G x y :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split <;> [exact le_rfl; exact S.nonneg ..]

theorem value_nonneg : 0 ≤ S.value G := by
  unfold value
  exact Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split <;> [exact S.nonneg ..; exact le_rfl])

theorem mean_loss [Nonempty γ] (f : γ → β × β) (h : G.μ = (PMF.uniformOfFintype γ).map f) :
    (𝔼 a, S.loss G (f a).1 (f a).2) = 1 - S.value G := by
  rw [value, h, uniform_map, ← Fintype.expect_const (ι := γ) (1:ℝ), ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro i _
  rw [← S.mass (f i).1 (f i).2, loss, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by split <;> simp

/-- Sign readouts agreeing on winning pairs cost at most four times the rejection probability. -/
theorem compare (x y) (f g : α → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (ok : ∀ a b, G.decide x y a b → f a = g b) :
    ‖(S.left x).signed f ▶ S.pad - (S.right y).signed g ▶ S.pad‖ ^ 2 ≤ 4 * S.loss G x y := by
  rw [joint (S.left x) (S.right y) ((S.alice x).lift.comm (S.bob y).lift), loss]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i h; simp [ok i j h]
  rw [← sub_smul, norm_smul, mul_pow, S.weight]
  apply mul_le_mul_of_nonneg_right _ (S.nonneg ..)
  nlinarith [norm_sub_le (f i) (g j), hf i, hg j, norm_nonneg (f i - g j)]

end Strategy
end

instance {K} : Nonempty (PauliAnswer P K) := ⟨.bit 0⟩

abbrev PauliParams.Player (P : PauliParams) := PauliStrategy P P.K

def register : P.Answer → P.Register
  | .pauliOutcome x => x
  | _ => 0

/-- The dilated full-register measurement family for one of the players. -/
def source (M : P.Question → POVM P.Answer I) : Frame P (anc P.Answer I) := fun W =>
  let A := (M (pauliMeasurementQuestion P W)).lift
  ⟨A.M.postprocess register, SandwichProduct.postprocess_isProjective _ A.proj _⟩

theorem read_source (M : P.Question → POVM P.Answer I) (W) (a) :
    (source M W).obs a = (M (pauliMeasurementQuestion P W)).lift.signed (fun i => χ a (register i)) :=
  signed_post _ register (χ a)

namespace Direct
variable (S : P.Player) (z : P.Seed)

abbrev alice : Frame P S.AB := onL (source S.alice) _
abbrev bob : Frame P S.AB := onR _ (source S.bob)

theorem apart : Apart (alice S) (bob S) := fun W V => (source S.alice W).comm (source S.bob V)

private def loss (e : PauliEdge) := S.loss P.test (ask z e.1.1) (ask z e.1.2)

/-- The same error budget covers every edge at this fixed ambient seed. -/
private def budget := Real.sqrt (4 * ∑ e, loss S z e)

variable {ε : ℝ} (hε : 0 ≤ ε) (hw : 1 - ε ≤ S.value P.test)
include hε hw in
private theorem budget_sq : (𝔼 z, budget S z ^ 2) ≤ 3000 * ε := by
  have h := S.mean_loss P.test (fun p : PauliEdge × P.Seed =>
    (ask p.2 p.1.1.1, ask p.2 p.1.1.2)) rfl
  rw [expect_pair, Fintype.expect_eq_sum_div_card] at h
  have hp z : 0 ≤ 4 * ∑ e, loss S z e :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => S.loss_nonneg ..)
  simp_rw [budget, Real.sq_sqrt (hp _), ← Finset.mul_expect, Finset.expect_sum_comm, loss]
  have hc : (Fintype.card PauliEdge : ℝ) ≤ 676 := by
    rw [← Nat.cast_ofNat, Nat.cast_le]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod]; decide)
  have h' := (div_le_iff₀ (by positivity)).mp (h.trans_le (by linarith : 1 - S.value P.test ≤ ε))
  dsimp only at h'
  linarith only [h', hε, mul_le_mul_of_nonneg_left hc hε]

private abbrev lq (t : PauliType) := S.left (ask z t)
private abbrev rq (t : PauliType) := S.right (ask z t)
local notation "ψ" => S.pad

private theorem test (t u) (e : Sym2.mk t u ∈ pauliEdges)
    (f g : P.Answer → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (ok : ∀ a b, wins z t u a b → f a = g b) :
    ‖(lq S z t).signed f ▶ ψ - (rq S z u).signed g ▶ ψ‖ ≤ budget S z := by
  have d := Finset.single_le_sum (f := loss S z) (fun e _ => S.loss_nonneg ..)
    (Finset.mem_univ (⟨(t,u),e⟩ : PauliEdge))
  exact Real.le_sqrt_of_sq_le ((S.compare P.test (ask z t) (ask z u) f g hf hg ok).trans
    (mul_le_mul_of_nonneg_left d (by norm_num)))

end Direct
section
variable {α : Type} [Fintype α] (M : PVM α I) (f g : α → ZMod 2)

def PVM.sign := M.signed (fun a => pauliPhaseSign (f a))

theorem PVM.sign_mul : M.sign f * M.sign g = M.sign (f + g) := by
  unfold sign
  rw [signed, Finset.sum_mul]
  simp_rw [smul_mul_assoc, M.mul_signed, smul_smul, signed, Pi.add_apply, phaseSign_add]

@[simp] theorem PVM.sign_dist (u v : EuclideanSpace ℂ I) :
    ‖M.sign f ▶ u - M.sign f ▶ v‖ = ‖u - v‖ := by
  rw [← map_sub]
  apply iso_norm
  rw [show (M.sign f)ᴴ = M.sign f by simp [sign, signed, Matrix.conjTranspose_sum, starRingEnd_apply, star_phaseSign], sign_mul]
  simp [sign, signed, phaseSign_add, phaseSign_mul_self]

end

theorem detour {E : Type} [SeminormedAddCommGroup E] (x y z w : E) :
    ‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ :=
  le_trans (norm_sub_le_norm_sub_add_norm_sub _ z _) (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ y _) _)

private def permutation (x y z : Fin 3) : Prop :=
  ∀ f : Fin 3 → ZMod 2, f x + f y + f z = f 0 + f 1 + f 2

private def triple : P.Answer → Fin 3 → ZMod 2
  | .msTriple β => β
  | _ => 0

/-- Repair parity on failing answers so all product constraints are exact. -/
private def cell (i : Fin 6) (k : Fin 3) (a : P.Answer) : ZMod 2 :=
  if ∑ j, triple a j = magicParity i then triple a k else if k = 0 then magicParity i else 0

private theorem parity (M : PVM (P.Answer) I) (i : Fin 6) (x y z : Fin 3)
    (p : permutation x y z) : M.sign (cell i x) * M.sign (cell i y) =
      pauliPhaseSign (magicParity i) • M.sign (cell i z) := by
  rw [PVM.sign_mul, PVM.sign, PVM.sign, PVM.signed, PVM.signed, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : ∑ j, cell i j a = magicParity i := by unfold cell; split <;> simp_all
  rw [Fin.sum_univ_three, ← p (fun j => cell i j a)] at hp
  rw [Pi.add_apply, smul_smul, ← phaseSign_add, ← hp, add_assoc,
    show cell i z a + cell i z a = 0 from (by decide : ∀ b : ZMod 2, b + b = 0) _, add_zero]

/-- The three steps zig-zag through the square, each using one row and
one column. Their shared variable can be read on either line. -/
private theorem grid (v : EuclideanSpace ℂ I) (δ : ℝ)
    (C : Fin 6 → Fin 3 → Op I) (V : Fin 9 → Op I)
    (c : ∀ i k u w, ‖C i k ▶ u - C i k ▶ w‖ = ‖u-w‖)
    (h : ∀ j u w, ‖V j ▶ u - V j ▶ w‖ = ‖u-w‖)
    (comm : ∀ i k j u, V j ▶ C i k ▶ u = C i k ▶ V j ▶ u)
    (prod : ∀ i x y z, permutation x y z →
      C i x * C i y = pauliPhaseSign (magicParity i) • C i z)
    (near : ∀ i k, ‖V (magicVariable i k) ▶ v - C i k ▶ v‖ ≤ δ) :
    ‖V 0 ▶ V 4 ▶ v - (-1:ℂ) • (V 4 ▶ V 0 ▶ v)‖ ≤ 18 * δ := by
  let q := magicVariable
  have step (i j x y z x' y' z') (p : permutation x y z) (p' : permutation y' z' x')
      (eq : q i y = q j y') (pos : pauliPhaseSign (magicParity j) = 1) :
      ‖V (q j x') ▶ V (q i x) ▶ v - pauliPhaseSign (magicParity i) • (V (q j z') ▶ V (q i z) ▶ v)‖
        ≤ 6 * δ := by
    have mid : ‖V (q j x') ▶ v - C j y' ▶ V (q j z') ▶ v‖ ≤ 2 * δ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (C j y' ▶ C j z' ▶ v) _).trans ?_
      rw [c, ← act_mul, prod _ _ _ _ p', pos, one_smul, norm_sub_rev (C _ _ ▶ _)]
      exact (add_le_add (near _ _) (near _ _)).trans_eq (two_mul _).symm
    have bridge : ‖C j y' ▶ v - C i y ▶ v‖ ≤ 2 * δ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (V (q i y) ▶ v) _).trans ?_
      rw [norm_sub_rev, eq, two_mul]
      exact add_le_add (near j y') (eq ▸ near i y)
    refine (detour _ (V (q j x') ▶ C i x ▶ v) (V (q j z') ▶ C i x ▶ C j y' ▶ v) _).trans ?_
    rw [h, comm i x, comm i x _ (C j y' ▶ _), c, comm j y']
    have rest : ‖V (q j z') ▶ C i x ▶ C j y' ▶ v -
        pauliPhaseSign (magicParity i) • (V (q j z') ▶ V (q i z) ▶ v)‖ ≤ 3 * δ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (V (q j z') ▶ C i x ▶ C i y ▶ v) _).trans ?_
      rw [h, c, ← act_mul (C i x), prod _ _ _ _ p,
        map_smul, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, norm_phaseSign, one_mul, h,
        norm_sub_rev (C i z ▶ _)]
      linarith only [bridge, near i z]
    rw [comm i x, comm j y'] at rest
    linarith only [near i x, mid, rest]
  have a := step 0 4 0 1 2 1 0 2 (by intro; ac_rfl) (by intro; ac_rfl) rfl (by norm_num [pauliPhaseSign, magicParity])
  have b := step 5 2 0 2 1 1 2 0 (by intro; ac_rfl) (by intro; ac_rfl) rfl (by norm_num [pauliPhaseSign, magicParity])
  have d := step 1 3 2 0 1 2 1 0 (by intro; ac_rfl) (by intro; ac_rfl) rfl (by norm_num [pauliPhaseSign, magicParity])
  norm_num [pauliPhaseSign, magicParity] at a b d ⊢
  change ‖V 4 ▶ V 0 ▶ v - V 7 ▶ V 2 ▶ v‖ ≤ _ at a
  change ‖V 7 ▶ V 2 ▶ v + V 6 ▶ V 5 ▶ v‖ ≤ _ at b
  change ‖V 6 ▶ V 5 ▶ v - V 0 ▶ V 4 ▶ v‖ ≤ _ at d
  have e := detour (V 4 ▶ V 0 ▶ v) (V 7 ▶ V 2 ▶ v) (-(V 6 ▶ V 5 ▶ v)) (-(V 0 ▶ V 4 ▶ v))
  rw [sub_neg_eq_add, sub_neg_eq_add, neg_sub_neg, norm_sub_rev (V 0 ▶ _), add_comm (V 4 ▶ V 0 ▶ _)] at e
  linarith only [a,b,d,e]

namespace Direct
variable (S : P.Player) (z : P.Seed) {ε : ℝ} (hε : 0 ≤ ε) (hw : 1 - ε ≤ S.value P.test)
local notation "ψ" => S.pad

private theorem exchange (t u f g v) :
    (lq S z t).signed f ▶ (rq S z u).signed g ▶ v =
      (rq S z u).signed g ▶ (lq S z t).signed f ▶ v := by
  rw [← act_mul, ← act_mul]
  exact congrArg (fun M : Op S.AB => M ▶ v)
    (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      (((S.alice (ask z t)).lift.comm (S.bob (ask z u)).lift i j).smul_left (f i)).smul_right (g j)).eq

private theorem edge (t u : PauliType) (e : Sym2.mk t u ∈ pauliEdges)
    (f g : P.Answer → ZMod 2)
    (ok : ∀ a b, wins z t u a b → f a = g b) :
    ‖(lq S z t).sign f ▶ ψ - (rq S z u).sign g ▶ ψ‖ ≤ budget S z :=
  test S z t u e _ _ (fun _ => (norm_phaseSign _).le) (fun _ => (norm_phaseSign _).le)
    (fun a b h => congrArg pauliPhaseSign (ok a b h))

include hε hw in
theorem loop_compare (W : PauliKind)
    (f g : P.Answer → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (he : ∀ i, f (.pauliOutcome i) = g (.pauliOutcome i)) :
    ‖heteroKron (∑ i, f i • (S.alice (pauliMeasurementQuestion P W)).lift.E i) 1 ▶ ψ -
      heteroKron 1 (∑ j, g j • (S.bob (pauliMeasurementQuestion P W)).lift.E j) ▶ ψ‖ ^ 2
      ≤ 3000 * ε := by
  refine le_trans (Finset.le_expect Finset.univ_nonempty fun z _ => ?_) (budget_sq S hε hw)
  rw [heteroKron_left_sum_smul, heteroKron_right_sum_smul]
  refine pow_le_pow_left₀ (norm_nonneg _) (test S z (.pauli W) (.pauli W)
    (by simp [pauliEdges]) f g hf hg ?_) 2
  intro a b hw
  simp [wins, ask, pauliWin] at hw
  obtain ⟨⟨ha, _⟩, rfl⟩ := hw
  cases a <;> simp [validPauliAnswer] at ha
  apply he

private def full (a : P.Register) (i : P.Answer) := binTrace P.K (dotProduct a (register i))
private def atPoint (z : P.Seed) (W : PauliKind) : P.Answer → ZMod 2
  | .value x => P.trace (x * if W = .X then z.2.2.2.2.1 else z.2.2.2.2.2)
  | _ => 0
private def bit : P.Answer → ZMod 2
  | .bit b => b
  | _ => 0
private def component (W : PauliKind) : P.Answer → ZMod 2
  | .pairBits (x,y) => match W with | .X => x | .Z => y
  | _ => 0

private theorem read_L (W) (a : P.Register) :
    (alice S W).obs a = (lq S z (.pauli W)).sign (full a) := by
  unfold alice onL
  rw [PVM.obs_left, read_source, PVM.signed, heteroKron_left_sum_smul]; rfl
private theorem read_R (W) (a : P.Register) :
    (bob S W).obs a = (rq S z (.pauli W)).sign (full a) := by
  unfold bob onR
  rw [PVM.obs_right, read_source, PVM.signed, heteroKron_right_sum_smul]; rfl

private theorem loop (W) (a : P.Register) :
    ‖(alice S W).obs a ▶ ψ - (bob S W).obs a ▶ ψ‖ ≤ budget S z := by
  rw [read_L S z, read_R S z]
  apply edge _ _ _ _ (by simp [pauliEdges])
  intro a b hw
  simp [wins, ask, pauliWin] at hw
  rw [hw.2]

private theorem at_label (W) (x : P.K) (h : P.Register)
    (e : pauliEncoded h (pauliPointBlock W (pauliMap P P.enc (.point W) z)) = x) :
    atPoint z W (.value x) = full (label z W) (.pauliOutcome h) := by
  subst x
  rw [atPoint, full, register, label, dotProduct_comm, probe, dotProduct_smul,
    pauliEncoded, smul_eq_mul, mul_comm]
  cases W <;> rfl

private theorem read_point (W) :
    ‖(lq S z (.point W)).sign (atPoint z W) ▶ ψ - (bob S W).obs (label z W) ▶ ψ‖ ≤ budget S z ∧
    ‖(alice S W).obs (label z W) ▶ ψ - (rq S z (.point W)).sign (atPoint z W) ▶ ψ‖ ≤ budget S z := by
  classical
  rw [read_L S z, read_R S z]
  constructor
  · apply edge _ _ _ _ (by simp [pauliEdges])
    intro a b hw
    cases a <;> cases b <;> simp [wins, ask, pauliWin, validPauliAnswer] at hw
    exact at_label z W _ _ (of_decide_eq_true hw)
  · apply edge _ _ _ _ (by rw [Sym2.eq_swap]; simp [pauliEdges])
    intro a b hw
    cases a <;> cases b <;> simp [wins, ask, pauliWin, validPauliAnswer] at hw
    exact (at_label z W _ _ (of_decide_eq_true hw)).symm

private theorem target (t : PauliKind → PauliType) (f : PauliKind → P.Answer → ZMod 2)
    (agree : ∀ W, ‖(lq S z (t W)).sign (f W) ▶ ψ - (bob S W).obs (label z W) ▶ ψ‖ ≤ 3 * budget S z)
    (twist : let U := fun W => (lq S z (t W)).sign (f W)
      ‖U .X ▶ U .Z ▶ ψ - χ (label z .X) (label z .Z) • (U .Z ▶ U .X ▶ ψ)‖ ≤ 18 * budget S z) :
    cost (alice S) (bob S) ψ (label z .X) (label z .Z) ≤ (32 * budget S z) ^ 2 := by
  let U := fun W => (lq S z (t W)).sign (f W)
  have product (W V) :
      ‖(alice S W).obs (label z W) ▶ (bob S V).obs (label z V) ▶ ψ - U W ▶ U V ▶ ψ‖ ≤
        7 * budget S z := by
    have c : U W ▶ (bob S V).obs (label z V) ▶ ψ = (bob S V).obs (label z V) ▶ U W ▶ ψ := by
      rw [read_R S z]; exact exchange S z _ _ _ _ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U W ▶ (bob S V).obs (label z V) ▶ ψ) _).trans ?_
    rw [show ‖U W ▶ _ - U W ▶ U V ▶ ψ‖ = _ from PVM.sign_dist _ _ _ _, c,
      move _ _ _ (apart S), obs_dist, norm_sub_rev _ (U V ▶ ψ)]
    have h := norm_sub_le_norm_sub_add_norm_sub ((alice S W).obs (label z W) ▶ ψ)
      ((bob S W).obs (label z W) ▶ ψ) (U W ▶ ψ)
    rw [norm_sub_rev ((bob S W).obs _ ▶ ψ) (U W ▶ ψ)] at h
    linarith only [loop S z W (label z W), agree W, agree V, h]
  refine pow_le_pow_left₀ (norm_nonneg _) ((detour _ (U .X ▶ U .Z ▶ ψ)
    (χ (label z .X) (label z .Z) • (U .Z ▶ U .X ▶ ψ)) _).trans ?_) 2
  rw [phase_dist, norm_sub_rev (U .Z ▶ _)]
  dsimp only at twist
  linarith only [twist, product .X .Z, product .Z .X]

private theorem pair (W) (hz : pauliGamma P.trace z = 0) :
    ‖(lq S z .pair).sign (component W) ▶ ψ - (bob S W).obs (label z W) ▶ ψ‖ ≤ 3 * budget S z := by
  classical
  have step : ‖(lq S z .pair).sign (component W) ▶ ψ - (rq S z (.pairW W)).sign bit ▶ ψ‖ ≤ budget S z := by
    apply edge _ _ _ _ (by rw [Sym2.eq_swap]; simp [pauliEdges])
    intro a b hw
    cases a <;> cases b <;> simp [wins, ask, pauliWin, validPauliAnswer] at hw
    have h := of_decide_eq_true hw
    cases W <;> exact h.resolve_left (not_not.mpr hz)
  have step' : ‖(lq S z (.point W)).sign (atPoint z W) ▶ ψ - (rq S z (.pairW W)).sign bit ▶ ψ‖
      ≤ budget S z := by
    apply edge _ _ _ _ (by simp [pauliEdges])
    intro a b hw
    cases a <;> cases b <;> simp [wins, ask, pauliWin, validPauliAnswer] at hw
    have e := hw.resolve_left (not_not.mpr hz)
    cases W <;> exact e
  refine (detour _ ((rq S z (.pairW W)).sign bit ▶ ψ)
    ((lq S z (.point W)).sign (atPoint z W) ▶ ψ) _).trans ?_
  rw [norm_sub_rev ((rq _ _ _).sign _ ▶ _)]
  linarith only [step, step', (read_point S z W).1]

private def var (W : PauliKind) : Fin 9 := match W with | .X => 0 | .Z => 4

private theorem variable_read (W) (hz : pauliGamma P.trace z ≠ 0) :
    ‖(lq S z (.variable (var W))).sign bit ▶ ψ - (bob S W).obs (label z W) ▶ ψ‖ ≤ 3 * budget S z := by
  classical
  have step : ‖(lq S z (.variable (var W))).sign bit ▶ ψ -
      (rq S z (.point W)).sign (atPoint z W) ▶ ψ‖ ≤ budget S z := by
    apply edge _ _ _ _ (by rw [Sym2.eq_swap]; cases W <;> simp [var, pauliEdges])
    intro a b hw
    cases a <;> cases b <;> simp [wins, ask, pauliWin, validPauliAnswer] at hw
    have h := (of_decide_eq_true hw).resolve_left hz
    rcases h with ⟨_,rfl,h⟩ | ⟨_,rfl,h⟩ <;> exact h.symm
  refine (detour _ ((rq S z (.point W)).sign (atPoint z W) ▶ ψ)
    ((alice S W).obs (label z W) ▶ ψ) _).trans ?_
  rw [norm_sub_rev ((rq _ _ _).sign _ ▶ _)]
  linarith only [step, (read_point S z W).2, loop S z W (label z W)]

private theorem square (hz : pauliGamma P.trace z ≠ 0) (i : Fin 6) (k : Fin 3) :
    ‖(lq S z (.variable (magicVariable i k))).sign bit ▶ ψ -
      (rq S z (.constraint i)).sign (cell i k) ▶ ψ‖ ≤ budget S z := by
  classical
  apply edge _ _ _ _ (by
    rw [Sym2.eq_swap]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,k), Finset.mem_univ _,rfl⟩))
  intro a b hw
  have e : ∃ l, magicVariable i l = magicVariable i k := ⟨k, rfl⟩
  cases a <;> cases b <;> simp [wins, ask, pauliWin, e, validPauliAnswer] at hw
  have hh := (of_decide_eq_true hw).resolve_left hz
  obtain ⟨hp, l, hl, he⟩ := hh
  have inj : ∀ (i : Fin 6) (l k : Fin 3),
      magicVariable i l = magicVariable i k → l = k := by decide
  subst_vars
  simp [cell, triple, hp, bit, inj i l k hl]

/-- The pair and magic square checks are complementary, with no need to
condition on either half having large probability. -/
private theorem at_seed :
    cost (alice S) (bob S) ψ (label z .X) (label z .Z) ≤ (32 * budget S z) ^ 2 := by
  have phase : χ (label z .X) (label z .Z) = pauliPhaseSign (pauliGamma P.trace z) := rfl
  by_cases h : pauliGamma P.trace z = 0
  · apply target S z (fun _ => .pair) component (fun W => pair S z W h)
    dsimp only
    rw [phase, h, show pauliPhaseSign 0 = 1 by simp [pauliPhaseSign], one_smul,
      ← act_mul, ← act_mul, PVM.sign_mul, PVM.sign_mul, add_comm]
    simp only [sub_self, norm_zero]
    unfold budget; positivity
  · apply target S z (fun W => .variable (var W)) (fun _ => bit) (fun W => variable_read S z W h)
    dsimp only
    rw [phase, show pauliPhaseSign (pauliGamma P.trace z) = -1 by simp [pauliPhaseSign,h]]
    exact grid ψ (budget S z) (fun i k => (rq S z (.constraint i)).sign (cell i k))
      (fun j => (lq S z (.variable j)).sign bit)
      (fun _ _ => PVM.sign_dist _ _) (fun _ => PVM.sign_dist _ _)
      (fun _ _ _ => exchange S z _ _ _ _) (fun _ => parity _ _) (square S z h)

private def splitSeed (P : PauliParams) :
    P.Seed ≃ (Probe P × Probe P) × P.K × P.Point where
  toFun z := (((z.1,z.2.2.2.2.1), (z.2.1,z.2.2.2.2.2)), z.2.2.1,z.2.2.2.1)
  invFun w := (w.1.1.1,w.1.2.1,w.2.1,w.2.2,w.1.1.2,w.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

include hw in
/-- Average once over the seed, then upgrade to arbitrary labels. -/
theorem game_bound (hε : 0 ≤ ε) : Bounded (alice S) (bob S) ψ
    (10^8 * ε + 12 * (P.m / (P.q : ℝ))) := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun z _ => at_seed S z
  simp_rw [mul_pow, ← Finset.mul_expect] at h
  have eq : (𝔼 z, cost (alice S) (bob S) ψ (label z .X) (label z .Z)) =
      𝔼 x, 𝔼 y, cost (alice S) (bob S) ψ (probe x) (probe y) := by
    trans 𝔼 w : (Probe P × Probe P) × P.K × P.Point,
      cost (alice S) (bob S) ψ (probe w.1.1) (probe w.1.2)
    · exact Fintype.expect_equiv (splitSeed P) _ _ (fun _ => rfl)
    rw [expect_pair]
    simp_rw [Fintype.expect_const]
    rw [expect_pair]
  rw [eq] at h
  intro a b
  refine (amplified _ _ _ (apart S) S.pad_norm a b).trans (add_le_add ?_ le_rfl)
  linarith only [h, hε, budget_sq S hε hw]

end Direct

end

end MIPStarRE.QPBT.Palomar
