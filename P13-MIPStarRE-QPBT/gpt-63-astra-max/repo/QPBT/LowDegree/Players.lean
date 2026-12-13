module

public import QPBT.Pauli.Sampling
public import MIPStarRE.LDT.Test.MainTheorem.MainFormal

/-! # Rejection probabilities of the compact simultaneous low-degree test -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries
open DistanceCalculus
noncomputable section

namespace LowDegreeParams
variable (P : LowDegreeParams)

theorem is_admissible_size : IsAdmissibleSize P.q := P.hq

abbrev model := fixedFieldModel P.q P.is_admissible_size
abbrev K := P.model.K
abbrev V := Fin P.m → P.K
abbrev Cfs := Fin P.k → P.K
abbrev Seed := LowDegreeSpace P P.K
abbrev Question := LowDegreeQuestion P P.K
abbrev Answer := LowDegreeAnswer P P.K
abbrev Tuple := LowDegreePolynomialTuple P P.K
abbrev Poly := _root_.Polynomial P.K
abbrev Player := LowDegreeStrategy P P.K
abbrev enc := binaryRepresentation P.model
abbrev game := lowDegreeGame P P.enc
abbrev χ := lowDegreeChiIndex P P.enc
abbrev Q := lowDegreePointQuestion (K := P.K) P
abbrev values := lowDegreePointValuesOrZero (P := P) (K := P.K)

abbrev ldt : Parameters where
  q := P.q
  d := P.d
  m := P.m + P.k
  hm := by have := P.hm; omega
  hq := by obtain ⟨_,_,he⟩ := P.hq; simp [he]
  hqPrimePower := by obtain ⟨n,h,e⟩ := P.hq; exact ⟨2,n,Nat.prime_two,h.pos,e⟩

abbrev E := P.V × P.Cfs
abbrev Pt := Point P.ldt
abbrev Idx := Fin P.ldt.m
abbrev F := Fq P.ldt

end LowDegreeParams

namespace Reduction
variable {P : LowDegreeParams}
variable {I J X Y A B C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]

scoped instance fld (P : LowDegreeParams) : FieldModel P.ldt.q := P.model.toFieldModel
scoped instance q0 (P : LowDegreeParams) : NeZero P.q := ⟨P.ldt.hq.ne'⟩
scoped instance m0 (P : LowDegreeParams) : NeZero P.ldt.m := ⟨P.ldt.hm.ne'⟩

theorem uniform [DecidableEq X] [Nonempty X] (f : X → ℝ) :
    avgOver (uniformDistribution X) f = 𝔼 i, f i := by
  rw [avgOver_uniform_eq_inv_card_mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

section
variable (ρ : QuantumState (I × J)) (M : ProjMeas A I) (N : ProjMeas B J)

def weight (a : A) (b : B) := ev ρ (heteroKron (M.outcome a) (N.outcome b))

theorem positive (a b) : 0 ≤ weight ρ M N a b :=
  ev_nonneg_of_psd _ _ (opTensor_nonneg (M.outcome_pos a) (N.outcome_pos b))

theorem total : ∑ a, ∑ b, weight ρ M N a b = ev ρ 1 := by
  simp only [weight, ← ev_sum, ← heteroKron_finset_sum_right, ← heteroKron_finset_sum_left,
    M.sum_eq_total, M.total_eq_one, N.sum_eq_total, N.total_eq_one, heteroKron_one_one]

def bad (f : A → C) (g : B → C) :=
  qBipartiteConsDefect ρ (postprocess M.toSubMeas f) (postprocess N.toSubMeas g)

theorem bad_sum [DecidableEq C] (f : A → C) (g : B → C) :
    bad ρ M N f g = ∑ a, ∑ b, if f a = g b then 0 else weight ρ M N a b := by
  unfold bad
  rw [← ProjMeas.postprocess_toSubMeas, ← ProjMeas.postprocess_toSubMeas,
    qBipartiteConsDefect_of_measurements, ← total ρ M N, sub_eq_iff_eq_add']
  unfold qBipartiteMatchMass
  simp only [ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_outcome]
  change _ = ∑ c, ev ρ (heteroKron _ _) + _
  simp only [heteroKron_finset_sum_left, ev_finset_sum]
  simp only [heteroKron_finset_sum_right, ev_finset_sum]
  simp only [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : f a = g b <;> simp [h, eq_comm, weight]

end

section
variable [Nonempty Y] (ρ : QuantumState (I × J)) (M : ProjMeas A I) (N : ProjMeas B J)

/-- A random readout can hide disagreement only on a collision. -/
theorem random [DecidableEq C] {R : Type} [Fintype R] (hn : ρ.IsNormalized)
    (f : A → R) (g : B → R) (p : Y → A → C) (q : Y → B → C) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ a b, f a ≠ g b → (𝔼 y, if p y a = q y b then (1:ℝ) else 0) ≤ δ) :
    bad ρ M N f g ≤ (𝔼 y, bad ρ M N (p y) (q y)) + δ := by
  classical
  have h : δ = ∑ a, ∑ b, δ * weight ρ M N a b := by
    simp only [← Finset.mul_sum, total, ev_one_of_isNormalized _ hn, mul_one]
  simp_rw [bad_sum, Finset.expect_sum_comm]
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro b _
  have hw := positive ρ M N a b
  split
  · exact add_nonneg (Finset.expect_nonneg fun i _ => by split <;> [exact le_rfl; exact hw])
      (mul_nonneg hδ hw)
  rename_i hne
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc a b hne) hw))
  rw [Finset.expect_mul, ← Finset.expect_add_distrib]
  exact Finset.le_expect Finset.univ_nonempty fun y _ => by split <;> simp

theorem process (L : ProjMeas A J) (f : A → C) :
    bad ρ M L f f ≤ qBipartiteConsDefect ρ M.toSubMeas L.toSubMeas := by
  classical
  have h := bad_sum ρ M L (fun a => a) (fun a => a)
  unfold bad at h
  simp only [SubMeas.postprocess_id] at h
  rw [h, bad_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    by split <;> split <;> first | exact positive .. | grind
end

/-- Translate only measurements, without changing the questions or answers. -/
def into (M : POVM A I) (h : M.IsProjective) : ProjMeas A I :=
  ⟨⟨⟨M.effect,1,fun a => Matrix.nonneg_iff_posSemidef.mpr (M.pos a), M.sum_eq_one, le_rfl⟩,rfl⟩,
    fun a => (h a).isIdempotentElem.eq⟩

def out (M : ProjMeas A I) : POVM A I := ⟨M.outcome,
  fun a => Matrix.nonneg_iff_posSemidef.mp (M.outcome_pos a), M.sum_eq_total.trans M.total_eq_one⟩

variable (S : P.Player) (hS : S.IsProjective)

scoped instance inhabitedSpace (S : Strategy X X A A) : Nonempty (S.ιA × S.ιB) := by
  by_contra! h
  have := S.ψ_norm
  rw [Subsingleton.elim S.ψ 0, norm_zero] at this
  exact zero_ne_one this

def ket : PureState (S.ιA × S.ιB) := ⟨S.ψ, by
  simp [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, S.ψ_norm]⟩

abbrev density := (ket S).toQuantumState

theorem normalized : (density S).IsNormalized := (ket S).toQuantumState_isNormalized

abbrev left (hS : S.IsProjective) (q) := into (S.alice q) (hS.1 q)
abbrev right (hS : S.IsProjective) (q) := into (S.bob q) (hS.2 q)

theorem consistency [Nonempty X] [DecidableEq A]
    (L : X → ProjMeas A S.ιA) (R : X → ProjMeas A S.ιB) :
    consistencyDefect (PMF.uniformOfFintype X) (fun x => (L x).outcome) (fun x => (R x).outcome) S.ψ =
      𝔼 x, qBipartiteConsDefect (density S) (L x).toSubMeas (R x).toSubMeas := by
  classical
  unfold consistencyDefect
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have e := bad_sum (density S) (L x) (R x) (fun a => a) (fun a => a)
  simp only [bad, SubMeas.postprocess_id, weight, density, ← pureState_stateQForm_eq_ev] at e
  rw [e]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- Winning pairs give the same scalar readout. -/
theorem test [DecidableEq C] (x y) (f g : P.Answer → C)
    (ok : ∀ a b, P.game.decide x y a b → f a = g b) :
    bad (density S) (left S hS x) (right S hS y) f g ≤ S.loss P.game x y := by
  rw [bad_sum, Strategy.loss]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h : P.game.decide x y a b
  · simp [ok a b h, h]
  simp only [ite_eq_right h, weight, density, ← pureState_stateQForm_eq_ev]
  split
  · exact S.nonneg ..
  · exact le_rfl

/-- Read all coordinates at a common choice of residue.  A single sum covers
*every* branch, even when the pivot of a restricted diagonal moves. -/
abbrev Seeds (P : LowDegreeParams) := Fin P.m → P.K

def query (p : P.Seed) (t : LowDegreeType) : P.Question := (t, lowDegreeMap P P.enc t p)

def reject (p : P.Seed) (t : LowDegreeType × LowDegreeType) :=
  S.loss P.game (query p t.1) (query p t.2)

def cost (σ : Seeds P) (u v : P.V) := ∑ i, ∑ t, reject S ((u,σ i),v) t

theorem single (σ : Seeds P) (u v : P.V) (i : Fin P.m) (s t) :
    S.loss P.game (query ((u,σ i),v) s) (query ((u,σ i),v) t) ≤ cost S σ u v := by
  have h (j t) : 0 ≤ reject S ((u,σ j),v) t := S.loss_nonneg ..
  exact (Finset.single_le_sum (fun t _ => h i t) (Finset.mem_univ (s,t))).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun t _ => h j t) (Finset.mem_univ i))

theorem seeds {ε : ℝ} (hw : 1 - ε ≤ S.value P.game) :
    ∃ σ : Seeds P, (∀ i, P.χ (σ i) = i) ∧ (𝔼 u, 𝔼 v, cost S σ u v) ≤ 9 * P.m * ε := by
  let R := Fin (P.q / P.m)
  haveI : Nonempty R := Fin.pos_iff_nonempty.mp (Nat.div_pos (Nat.le_of_dvd P.ldt.hq P.hdvd) P.hm)
  let e : P.K ≃ Fin P.m × R := P.enc.trans
    ((finCongr (Nat.mul_div_cancel' P.hdvd).symm).trans finProdFinEquiv.symm)
  have he (s) : P.χ s = (e s).1 := Fin.ext (Nat.mod_eq_of_lt (e s).1.isLt)
  let σ (r : R) (i : Fin P.m) := e.symm (i,r)
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_min_image (fun r => 𝔼 u, 𝔼 v, cost S (σ r) u v)
    Finset.univ_nonempty
  refine ⟨σ r, fun i => by simp [he,σ], (Finset.le_expect Finset.univ_nonempty hr).trans ?_⟩
  have h : (𝔼 t, 𝔼 p, reject S p t) = 1 - S.value P.game := by
    rw [← expect_pair (fun z : (LowDegreeType × LowDegreeType) × P.Seed => reject S z.2 z.1)]
    exact S.mean_loss P.game (fun z : (LowDegreeType × LowDegreeType) × P.Seed =>
      (query z.2 z.1.1, query z.2 z.1.2)) rfl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, show Fintype.card LowDegreeType = 3 by decide] at h
  have eq (t) : (𝔼 p, reject S p t) = 𝔼 i, 𝔼 r, 𝔼 u, 𝔼 v, reject S ((u,σ r i),v) t := by
    rw [expect_pair, expect_pair, Finset.expect_comm]
    rw [← Fintype.expect_equiv e.symm _ _ (fun _ => rfl), expect_pair]
  simp_rw [cost, Finset.expect_sum_comm]
  rw [Finset.sum_comm]
  simp_rw [eq, Fintype.expect_eq_sum_div_card (ι := Fin P.m), Fintype.card_fin, ← Finset.sum_div] at h
  have h' := (div_le_iff₀ (by positivity)).mp (h.trans_le (by linarith : 1 - S.value P.game ≤ ε))
  have hm : (0:ℝ) < P.m := Nat.cast_pos.mpr P.hm
  have := (div_le_iff₀ hm).mp h'
  push_cast at this
  linarith only [this]

end Reduction

end

end MIPStarRE.QPBT.Palomar
