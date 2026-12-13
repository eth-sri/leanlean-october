module

public import Erdos821.P4Probe.Bridge
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public noncomputable section

namespace Erdos821.P4Probe

section
attribute [local instance] Classical.propDecidable

/-- Independence of two disjoint coordinate restrictions of a finite
product law. Integrate unused coordinates by their normalized mass, then
split the selected union into S and T. No positivity is needed. -/
def DisjointMarginalTask : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → Type) [∀ i, Fintype <| α i]
    (w : ∀ i, α i → ℝ) (S T : Finset ι),
    (∀ i, ∑ x, w i x = 1) → Disjoint S T →
    ∀ H : PartialSample S α → PartialSample T α → ℂ,
      (∑ y : ProductSample α, (productWeight w y : ℂ) *
        H (fun i => y i.val) (fun i => y i.val)) =
          ∑ a : PartialSample S α, ∑ b : PartialSample T α,
            ((partialProductWeight w S a * partialProductWeight w T b : ℝ) : ℂ) * H a b

end

section

lemma weighted_error_sum_bound {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (unit error : ι → ℂ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, ‖unit i‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i, ‖error i‖ ≤ ε * Real.sqrt (a i) * Real.sqrt (b i)) :
    ‖∑ i, (w i : ℂ) * unit i * error i‖ ≤
      ε * Real.sqrt (∑ i, w i * a i) * Real.sqrt (∑ i, w i * b i) := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ε * ∑ i, w i * Real.sqrt (a i) * Real.sqrt (b i) :=
      le_of_le_of_eq (by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| hw i]
      exact le_trans
        (mul_le_mul_of_nonneg_left (he i) <| mul_nonneg (hw i) <| norm_nonneg _)
        <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i) <| hw i) <| by positivity) <| by ring) (Finset.mul_sum ..).symm
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left (weighted_sqrt_cauchy w a b hw ha hb) hε) (mul_assoc ..).symm

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma balanced_blocks :
    ∃ block : α → Bool,
      (Finset.univ.filter (block · = false)).card = Fintype.card α / 2 ∧
      (Finset.univ.filter (block · = true)).card =
        Fintype.card α - Fintype.card α / 2 := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α))
    <| show Fintype.card α / 2 ≤ Finset.univ.card by simp; omega
  let block := fun g => if g ∈ s then false else true
  have hfalse : Finset.univ.filter (block · = false) = s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  have htrue : Finset.univ.filter (block · = true) = Finset.univ \ s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  exact ⟨block, hfalse ▸ hcard, by grind⟩

lemma balanced_block_lower (hn : 3 ≤ Fintype.card α) :
    ∃ block : α → Bool, ∀ side : Bool,
      (Fintype.card α : ℝ) / 3 ≤
        ((Finset.univ.filter (block · = side)).card : ℝ) := by
  obtain ⟨block, hfalse, htrue⟩ := balanced_blocks (α := α)
  refine ⟨block, ?_⟩
  intro side
  cases side
  · rw [hfalse]
    have h : Fintype.card α ≤ 3 * (Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith
  · rw [htrue]
    have h : Fintype.card α ≤ 3 * (Fintype.card α - Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α - Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith

end

section
open Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m)

def sharedPrefixProduct (a : P.BigLabels <| J + ell) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then 1 else a g (ν.slot i) |>.val

variable (block : P.BigGroup → Bool)

section
variable (a : P.BigLabels <| J + ell)

lemma DBig_split (u : P.BigAux J) :
    ν.DBig a u = sharedPrefixProduct ν a *
      selectedProduct ν block false u * selectedProduct ν block true u := by
  unfold Pattern.DBig sharedPrefixProduct selectedProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  grind

lemma prefixProduct_split :
    prefixProduct ((splitBigLabels P J ell a).1) = sharedPrefixProduct ν a *
      selectedEndpoint ν block false a * selectedEndpoint ν block true a := by
  unfold prefixProduct sharedPrefixProduct selectedEndpoint
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hb : block g <;> by_cases hi : i ∈ ν.changed g.val <;>
    simp [hi, splitBigLabels, show ν.slot i = Fin.castAdd ell i by apply Fin.ext; rfl]

end

lemma selectedProduct_pos
    (side : Bool) (u : P.BigAux J) : 0 < selectedProduct ν block side u := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact P.prime g.val _ (u g i).property |>.pos
  · exact Nat.zero_lt_one

end

section
attribute [local instance] Classical.propDecidable

def probeBeta (ell m : ℕ) : ℝ := 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell

lemma exists_small_probe_beta (ell : ℕ) (hell : 1 ≤ ell) (c₀ E : ℝ)
    (hc₀ : 0 < c₀) (hE : 0 < E) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < probeBeta ell m ∧ probeBeta ell m < 1 ∧
      c₀ / 6 * Real.log (probeBeta ell m) ≤ -(E + 2) := by
  let delta := Real.exp <| -6 * (E + 2) / c₀
  have hd : 0 < delta := Real.exp_pos _
  have hd1 : delta < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by nlinarith) hc₀
  obtain ⟨m, hm⟩ := exists_nat_gt <| max 1 <| 2 * (ell : ℝ) ^ ell / delta
  have hm1 := le_max_left .. |>.trans_lt hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmn : 1 ≤ m := by exact_mod_cast hm1.le
  have hp : 0 < probeBeta ell m := by
    unfold probeBeta
    have : 0 < (ell : ℝ) := by exact_mod_cast hell
    positivity
  have hbd : probeBeta ell m < delta := by
    have hnum : 2 * (ell : ℝ) ^ ell < delta * (m : ℝ) :=
      by simpa only [mul_comm] using div_lt_iff₀ hd |>.mp <| le_max_right .. |>.trans_lt hm
    unfold probeBeta
    apply div_lt_iff₀ (pow_pos hmpos ell) |>.mpr
    exact hnum.trans_le <| mul_le_mul_of_nonneg_left (le_self_pow₀ hm1.le <| by omega) hd.le
  refine ⟨m, hmn, hp, hbd.trans hd1, ?_⟩
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
        have := Real.log_le_log hp hbd.le
        simpa only [delta, Real.log_exp] using this) <| by positivity) <| by field_simp

lemma sqrt_beta_power_le (beta c₀ E L : ℝ) (b : ℕ)
    (hb : 0 < beta) (hb1 : beta < 1) (hL : 1 ≤ L)
    (hlog : c₀ / 6 * Real.log beta ≤ -(E + 2))
    (hsize : c₀ * Real.log L / 3 ≤ (b : ℝ)) :
    Real.sqrt (beta ^ b) ≤ L ^ (-(E + 2)) := by
  have hlb := Real.log_neg hb hb1
  have hlL := Real.log_nonneg hL
  have hLpos := lt_of_lt_of_le zero_lt_one hL
  rw [show Real.sqrt (beta ^ b) = Real.exp (Real.log beta * (b : ℝ) / 2) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      Real.rpow_def_of_pos hb]
    congr 1
    ring, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma probe_power_le (a C : ℝ) (m n : ℕ) (L : ℝ)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hn : (n : ℝ) ≤ C * Real.log L) :
    a ^ (m * n) ≤ L ^ ((m : ℝ) * C * Real.log a) := by
  have hapos := lt_of_lt_of_le zero_lt_one ha
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos <| lt_of_lt_of_le zero_lt_one hL]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hn
    <| mul_nonneg (Nat.cast_nonneg m) <| Real.log_nonneg ha
  grind

lemma three_errors_le (L E : ℝ) (hL : 2 ≤ L) :
    3 * L ^ (-(E + 2)) ≤ L ^ (-E) := by
  have hp : 0 < L := by linarith
  have hLp := hp.le
  have hpow : (3 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hpow <| Real.rpow_nonneg hLp _) <| by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      congr 1
      norm_num

end

section
open Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m)

section
variable (a : P.BigLabels <| J + ell)

def sharedLabelMass : ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then P.mu g.val <| a g i else 1

lemma sharedLabelMass_mul_freshMass :
    sharedLabelMass ν a * ν.freshMass a = P.idealMass a := by
  unfold sharedLabelMass Pattern.freshMass PrimeGroups.idealMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

end

lemma sharedLabelMass_pos (hV : ∀ g, 0 < P.V g)
    (a : P.BigLabels <| J + ell) : 0 < sharedLabelMass ν a := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact graph_mu_pos P g.val (hV g.val) <| a g i
  · exact zero_lt_one

variable (hV : ∀ g, 0 < P.V g) {a b : P.BigLabels <| J + ell} (hab : ν.matchesBig a b)
include hab

lemma sharedLabelMass_matches :
    sharedLabelMass ν a = sharedLabelMass ν b := by
  unfold sharedLabelMass
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · rw [ite_eq_left hi, ite_eq_left hi, hab g i hi]
  · simp [hi]

include hV in
lemma freshMass_eq_div_shared :
    ν.freshMass b = P.idealMass b / sharedLabelMass ν a := by
  apply eq_div_iff (sharedLabelMass_pos ν hV a).ne' |>.mpr
  rw [sharedLabelMass_matches ν hab]
  simpa [mul_comm] using sharedLabelMass_mul_freshMass ν b

end

lemma idealRaw_eq_targetMass {F : FixedData} (A : Model F P J m)
    (hV : ∀ g, 0 < P.V g) (θ : ℝ) (a b : P.BigLabels <| J + F.ell) :
    A.idealRaw θ a b = (P.idealMass b : ℂ) *
      ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
        if A.pattern v |>.matchesBig a b then
          ((A.pattern v).bigAuxMass u / sharedLabelMass (A.pattern v) a : ℝ) *
            (A.pattern v).coefficient a b u * imaginaryPower (A.pattern v |>.DBig a u) A.zeta *
            phase (θ * (A.pattern v).DBig a u)
        else 0 := by
  unfold Model.idealRaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hab : (A.pattern v).matchesBig a b
  · rw [ite_eq_left hab, ite_eq_left hab, freshMass_eq_div_shared (A.pattern v) hV hab]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · simp [hab]

end

section
open Blueprint.Graph
attribute [local instance] Classical.propDecidable

lemma kernel_cost_power (L q ξ : ℝ) (hL : 1 ≤ L) (hq : 0 < q) (hξ : 0 < ξ) :
    max 1 ((((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / L ^ (-ξ)) ^ 2) ≤
      L ^ (4 * q + 2 * ξ) := by
  have hp := lt_of_lt_of_le zero_lt_one hL
  have hb : (((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / L ^ (-ξ)) ^ 2 ≤
      ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le <| Real.rpow_nonneg hp.le _) 2)
        <| Real.rpow_nonneg hp.le _) 2
  have he : ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) =
      L ^ (4 * q + 2 * ξ) := by
    rw [← Real.rpow_natCast (L ^ q) 2, ← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
    congr 1
    norm_num
    ring
  apply max_le
  · exact Real.one_le_rpow hL <| by positivity
  · exact hb.trans_eq he

lemma family_cost_power (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (x q h ξ : ℝ)
    (hL : 2 ≤ L x) (hq : 0 < q) (hξ : 0 < ξ)
    (hn : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x) :
    (probeFamily F P J m hj block ⌊L x ^ q⌋₊ (L x ^ (-h))
      (L x ^ (-ξ)) |>.model 1 0).patternMass ≤
        L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1) := by
  have hp : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hC₀ := F.C₀_pos
  have hcost := probeFamily_patternMass_le F P J m hj block ⌊L x ^ q⌋₊
    (L x ^ (-h)) (L x ^ (-ξ)) <| Real.rpow_pos_of_pos hp _
  have hnum := probe_power_le 2 F.C₀ m (Fintype.card P.BigGroup) (L x)
    (by norm_num) hL1 hn
  calc
    _ ≤ (L x ^ ((m : ℝ) * F.C₀ * Real.log 2) + 1) *
        L x ^ (4 * q + 2 * ξ) :=
      le_trans hcost <| mul_le_mul (add_le_add hnum le_rfl) (kernel_cost_power (L x) q ξ hL1 hq hξ)
        (le_trans zero_le_one <| le_max_left ..)
        <| by positivity
    _ ≤ 2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2) *
        L x ^ (4 * q + 2 * ξ) := by
      apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hp.le _
      have hone : 1 ≤ L x ^ ((m : ℝ) * F.C₀ * Real.log 2) :=
        Real.one_le_rpow hL1 <| mul_nonneg (by positivity)
          <| Real.log_nonneg <| by norm_num
      linarith
    _ = 2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) := by
      rw [mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hL <| Real.rpow_nonneg hp.le _) <| by
      rw [Real.rpow_add hp ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) 1,
        Real.rpow_one]
      ring

end

section
open Blueprint.Graph

lemma imaginaryPower_eq_mellin (n : ℕ) (ζ : ℝ) :
    imaginaryPower n ζ = Blueprint.Analytic.mellin n ζ := by
  unfold imaginaryPower Blueprint.Analytic.mellin
  congr 1
  ring

lemma imaginaryPower_mul (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (ζ : ℝ) :
    imaginaryPower (n * k) ζ = imaginaryPower n ζ * imaginaryPower k ζ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold imaginaryPower
  rw [← Complex.exp_add]
  congr 1
  simp only [Nat.cast_mul, Real.log_mul hn' hk', Complex.ofReal_add]
  ring

lemma phase_mul_shift (θ C D : ℝ) :
    phase (θ * (C * D)) = Blueprint.Analytic.e (θ * C * D) := by
  unfold phase Blueprint.Analytic.e
  congr 1
  ring_nf

end

section
open Filter Blueprint.Graph
attribute [local instance] Classical.propDecidable

lemma normBound_mono {α : Type*} (mass : α → ℝ) (K : α → α → ℂ)
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := fun s t f g => hK s t f g |>.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD <| Real.sqrt_nonneg _) <| Real.sqrt_nonneg _

lemma eventual_group_bounds (F : FixedData) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ L x ∧
      ∀ P : PrimeGroups, P.Admissible F x →
        3 ≤ Fintype.card P.BigGroup ∧
        (∀ g, 0 < P.V g) ∧
        (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
  have hL := Real.tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop (3 / F.c₀)] with x hx htx
  refine ⟨hx, ?_⟩
  intro P hP
  have hn : (3 : ℝ) ≤ (Fintype.card P.BigGroup : ℝ) := by
    rw [bigGroup_card]
    exact le_of_eq_of_le (by field_simp [F.c₀_pos.ne']) <| le_trans (mul_le_mul_of_nonneg_left htx F.c₀_pos.le) hP.2.2.1
  exact ⟨by exact_mod_cast hn,
    fun g => F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1,
    by simpa using hP.2.2.2.1⟩

/-- Assembly of the exact construction once the two pure finite tasks are
proved. Parameters and C1 precede J0, as required by thm:ideal. -/
theorem symmetricProbeTask_of_finite (hsym : SymmetricFullComponentTask)
    (hcancel : FiniteProbeCancellationTask) : SymmetricProbeTask := by
  intro hc F E C₄ hE hC₄
  obtain ⟨m, hm, hbpos, hb1, hblog⟩ :=
    exists_small_probe_beta F.ell F.ell_pos F.c₀ E F.c₀_pos hE
  let A := E + 2 + (m : ℝ) * F.C₀ * Real.log 3
  have hC₀ := F.C₀_pos
  have hA : 0 < A := by
    have : 0 ≤ (m : ℝ) * F.C₀ * Real.log 3 :=
      mul_nonneg (by positivity) <| Real.log_nonneg <| by norm_num
    dsimp [A]
    linarith
  obtain ⟨q, h, ξ, hq, hh, hξ, hcomp⟩ :=
    localComparison_of_estimate F m A C₄ hA hC₄ hc
  let J₀ := m + (m + F.ell) * (m + F.ell - 1)
  let C₁ := (m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1
  refine ⟨m, J₀, C₁, q, h, ξ, hq, hh, hξ, ?_⟩
  intro J hJ
  have hmJ : m ≤ J := by dsimp [J₀] at hJ; omega
  have hlarge : (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell := by
    dsimp [J₀] at hJ
    omega
  filter_upwards [hcomp, eventual_group_bounds F] with x hx hbounds
  intro P hP hint
  obtain ⟨hn, hv, hnupper⟩ := hbounds.2 P hP
  obtain ⟨block, hblock⟩ := balanced_block_lower (α := P.BigGroup) hn
  let B := probeFamily F P J m hmJ block ⌊L x ^ q⌋₊ (L x ^ (-h)) <| L x ^ (-ξ)
  refine ⟨B, probeFamily_residual F P J m hmJ block _ _ _, ?_, ?_⟩
  · exact family_cost_power F P J m hmJ block x q h ξ hbounds.1 hq hξ hnupper
  · intro θ ζ hζ
    apply normBound_mono _ _ <| hcancel hsym F P J m hmJ block ⌊L x ^ q⌋₊
      (L x ^ (-h)) (L x ^ (-ξ)) θ ζ (L x ^ (-A)) hv hm hlarge
      (Real.rpow_nonneg (by linarith [hbounds.1]) _) <| hx P hP hint ζ hζ
    have hfull (side : Bool) :
        Real.sqrt (probeBeta F.ell m ^
          (Finset.univ.filter (block · = side)).card) ≤
        L x ^ (-(E + 2)) := by
      apply sqrt_beta_power_le _ F.c₀ E _ _ hbpos hb1
        (by linarith [hbounds.1]) hblog
      exact le_trans (by
          apply div_le_div_of_nonneg_right _ <| by norm_num
          simpa only [bigGroup_card, T] using hP.2.2.1)
        <| hblock side
    have herr : (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * L x ^ (-A) ≤
        L x ^ (-(E + 2)) := by
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (probe_power_le 3 F.C₀ m (Fintype.card P.BigGroup) (L x)
            (by norm_num) (by linarith [hbounds.1]) hnupper) <| Real.rpow_nonneg (by linarith [hbounds.1]) _) <| by
          rw [← Real.rpow_add (by linarith [hbounds.1] : 0 < L x)]
          congr 1
          ring
    exact add_le_add (add_le_add (hfull false) <| hfull true) herr |>.trans <| by
      convert three_errors_le (L x) E hbounds.1 using 1; ring

end

section
open Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J : ℕ}

section
variable (S : P.BigGroup → Finset (Fin J))

abbrev BigRowPartial :=
  ∀ g : P.BigGroup, {i // i ∈ S g} → P.Prime g.val

def selectedCounts (g : P.Group) : ℕ :=
  if hg : P.big g = true then (S ⟨g, hg⟩).card else 0

def rowPartialTuple (x : BigRowPartial S) :
    Blueprint.Analytic.Tuple (analyticGroups P) <| selectedCounts S := fun g i => by
  by_cases hg : P.big g = true
  · exact x ⟨g, hg⟩ <| S ⟨g, hg⟩ |>.equivFin.symm <| Fin.cast (by simp [selectedCounts, hg]) i
  · have hi := i.isLt
    simp [selectedCounts, hg] at hi

def tupleRowPartial
    (x : Blueprint.Analytic.Tuple (analyticGroups P) <| selectedCounts S) : BigRowPartial S :=
  fun g i => x g.val <| Fin.cast (by simp [selectedCounts, g.property]) <| S g |>.equivFin i

def rowPartialTupleEquiv :
    BigRowPartial S ≃ Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S) where
  toFun := rowPartialTuple S
  invFun := tupleRowPartial S
  left_inv x := by
    funext g i
    simp [rowPartialTuple, tupleRowPartial, g.property]
  right_inv x := by
    funext g i
    by_cases hg : P.big g = true
    · simp [rowPartialTuple, tupleRowPartial, hg]
    · have hi := i.isLt
      simp [selectedCounts, hg] at hi

def selectedRowIndex (g : P.BigGroup) :
    Fin (selectedCounts S g.val) ≃ {i // i ∈ S g} :=
  finCongr (by simp [selectedCounts, g.property]) |>.trans (S g).equivFin.symm

end

local instance selectedSiteDecidableEq : DecidableEq <| BigSite P J := Classical.decEq _

section
variable (S : P.BigGroup → Finset (Fin J))

def flatPartialRows :
    PartialSample (bigFlatSet P J S) (BigAlphabet P J) ≃ BigRowPartial S where
  toFun x g i := x ⟨(g, i.val), by simp [bigFlatSet, i.property]⟩
  invFun x z := x z.val.1 ⟨z.val.2, by simpa [bigFlatSet] using z.property⟩
  left_inv x := by funext z; rfl
  right_inv x := by funext g i; rfl

def flatSelectedSiteEquiv :
    {z // z ∈ bigFlatSet P J S} ≃ (Σ g : P.BigGroup, {i // i ∈ S g}) where
  toFun z := ⟨z.val.1, ⟨z.val.2, by simpa [bigFlatSet] using z.property⟩⟩
  invFun z := ⟨(z.1, z.2.val), by simp [bigFlatSet, z.2.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma partialProductWeight_rows
    (x : PartialSample (bigFlatSet P J S) <| BigAlphabet P J) :
    partialProductWeight (bigFlatWeight P J) (bigFlatSet P J S) x =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, P.mu g.val (flatPartialRows S x g i) := by
  unfold partialProductWeight
  calc
    _ = ∏ z : (Σ g : P.BigGroup, {i // i ∈ S g}),
        P.mu z.1.val (flatPartialRows S x z.1 z.2) := by
      apply Fintype.prod_equiv <| flatSelectedSiteEquiv S
      intro z
      rfl
    _ = _ := Fintype.prod_sigma _

lemma rowPartialTuple_product (x : BigRowPartial S) :
    Blueprint.Analytic.product (analyticGroups P) (selectedCounts S) (rowPartialTuple S x) =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (x g i).val := by
  unfold Blueprint.Analytic.product
  change (∏ g : P.Group, ∏ i : Fin (selectedCounts S g), (rowPartialTuple S x g i).val) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (P.big · = true)]
  have hempty : (∏ g : {g : P.Group // ¬P.big g = true},
      ∏ i : Fin (selectedCounts S g.val), (rowPartialTuple S x g.val i).val) = 1 := by
    apply Finset.prod_eq_one
    intro g _
    have hk : selectedCounts S g.val = 0 := by simp [selectedCounts, g.property]
    have : IsEmpty <| Fin <| selectedCounts S g.val := ⟨fun i => by have hi := i.isLt; omega⟩
    exact Fintype.prod_empty _
  rw [hempty, mul_one]
  apply Finset.prod_congr rfl
  intro g _
  apply Fintype.prod_equiv <| selectedRowIndex S g
  intro i
  simp [rowPartialTuple, selectedRowIndex, g.property]

lemma rowPartialTuple_weight (x : BigRowPartial S) :
    Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) (rowPartialTuple S x) =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, P.mu g.val (x g i) := by
  unfold Blueprint.Analytic.tupleWeight
  change (∏ g : P.Group, ∏ i : Fin (selectedCounts S g),
    Blueprint.Analytic.mu (analyticGroups P) g (rowPartialTuple S x g i).val) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (P.big · = true)]
  have hempty : (∏ g : {g : P.Group // ¬P.big g = true},
      ∏ i : Fin (selectedCounts S g.val),
        Blueprint.Analytic.mu (analyticGroups P) g.val (rowPartialTuple S x g.val i).val) = 1 := by
    apply Finset.prod_eq_one
    intro g _
    have hk : selectedCounts S g.val = 0 := by simp [selectedCounts, g.property]
    have : IsEmpty <| Fin <| selectedCounts S g.val := ⟨fun i => by have hi := i.isLt; omega⟩
    exact Fintype.prod_empty _
  rw [hempty, mul_one]
  apply Finset.prod_congr rfl
  intro g _
  apply Fintype.prod_equiv <| selectedRowIndex S g
  intro i
  simp [rowPartialTuple, selectedRowIndex, g.property, Blueprint.Analytic.mu, PrimeGroups.mu, one_div]

end

section
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype <| α i] (w : ∀ i, α i → ℝ)
  (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι)
include hsum

lemma partial_expectation_real (H : PartialSample S α → ℝ) :
    (∑ y : ProductSample α, productWeight w y * H (fun i => y i.val)) =
      ∑ a : PartialSample S α, partialProductWeight w S a * H a := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) α
  let R : PartialSample S α × (∀ i : {i // i ∉ S}, α i.val) → ℝ := fun z =>
    partialProductWeight w S z.1 * H z.1 *
      productWeight (fun i : {i // i ∉ S} => w i.val) z.2
  have he : (∑ y : ProductSample α, productWeight w y * H (fun i => y i.val)) = ∑ z, R z := by
    apply Fintype.sum_equiv e
    intro y
    dsimp [e, R, Equiv.piEquivPiSubtypeProd]
    rw [productWeight_split w S y]
    ring
  have ht : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
      productWeight (fun i : {i // i ∉ S} => w i.val) b) = 1 := by
    convert productWeight_total (fun i : {i // i ∉ S} => w i.val)
      fun i => hsum i.val using 1; congr! 2
  rw [he, Fintype.sum_prod_type R]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [R]
  rw [← Finset.mul_sum, ht, mul_one]

lemma partial_expectation_complex (H : PartialSample S α → ℂ) :
    (∑ y : ProductSample α, (productWeight w y : ℂ) * H (fun i => y i.val)) =
      ∑ a : PartialSample S α, (partialProductWeight w S a : ℂ) * H a := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) α
  let R : PartialSample S α × (∀ i : {i // i ∉ S}, α i.val) → ℂ := fun z =>
    (partialProductWeight w S z.1 : ℂ) * H z.1 *
      (productWeight (fun i : {i // i ∉ S} => w i.val) z.2 : ℂ)
  have he : (∑ y : ProductSample α, (productWeight w y : ℂ) * H (fun i => y i.val)) = ∑ z, R z := by
    apply Fintype.sum_equiv e
    intro y
    dsimp [e, R, Equiv.piEquivPiSubtypeProd]
    rw [productWeight_split w S y, Complex.ofReal_mul]
    ring
  have ht : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
      (productWeight (fun i : {i // i ∉ S} => w i.val) b : ℂ)) = 1 := by
    have ht' : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
        productWeight (fun i : {i // i ∉ S} => w i.val) b) = 1 := by
      convert productWeight_total (fun i : {i // i ∉ S} => w i.val)
        fun i => hsum i.val using 1; congr! 2
    exact_mod_cast ht'
  rw [he, Fintype.sum_prod_type R]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [R]
  rw [← Finset.mul_sum, ht, mul_one]

end

variable {ell m : ℕ} (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (side : Bool)

def patternAuxCoordinates (g : P.BigGroup) : Finset <| Fin J :=
  if block g = side then ν.changed g.val else ∅

lemma selectedProduct_rows (u : P.BigAux J) :
    selectedProduct ν block side u =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ patternAuxCoordinates ν block side g}, (u g i.val).val := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro g _
  rw [Finset.prod_coe_sort (patternAuxCoordinates ν block side g) fun i => u g i |>.val]
  by_cases hg : block g = side
  · simp only [hg, true_and, patternAuxCoordinates, ite_true]
    simp
  · simp [patternAuxCoordinates, hg]

def selectedAuxTuple (u : P.BigAux J) :
    Blueprint.Analytic.Tuple (analyticGroups P)
      <| selectedCounts <| patternAuxCoordinates ν block side :=
  rowPartialTuple (patternAuxCoordinates ν block side) fun g i => u g i.val

def selectedLabelTuple (a : P.BigLabels <| J + ell) :
    Blueprint.Analytic.Tuple (analyticGroups P)
      <| selectedCounts <| patternAuxCoordinates ν block side :=
  rowPartialTuple (patternAuxCoordinates ν block side) fun g i => a g <| ν.slot i.val

lemma selectedAuxTuple_product (u : P.BigAux J) :
    Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts <| patternAuxCoordinates ν block side) (selectedAuxTuple ν block side u) =
        selectedProduct ν block side u := by
  rw [selectedProduct_rows]
  exact rowPartialTuple_product _ _

lemma selectedLabelTuple_product (a : P.BigLabels <| J + ell) :
    Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts <| patternAuxCoordinates ν block side) (selectedLabelTuple ν block side a) =
        selectedEndpoint ν block side a := by
  change Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts <| patternAuxCoordinates ν block side)
      (selectedAuxTuple ν block side fun g i => a g <| ν.slot i) = _
  apply selectedAuxTuple_product

variable (hV : ∀ g, 0 < P.V g)
include hV

lemma selectedCellMass_eq (h : ℝ) (j : ℤ) :
    selectedCellMass ν block side h j =
      Blueprint.Analytic.cellMass (analyticGroups P)
        (selectedCounts <| patternAuxCoordinates ν block side) h j := by
  let S := patternAuxCoordinates ν block side
  let H : PartialSample (bigFlatSet P J S) (BigAlphabet P J) → ℝ := fun x =>
    if Blueprint.Analytic.cell h (∏ g : P.BigGroup,
      ∏ i : {i // i ∈ S g}, (flatPartialRows S x g i).val) = j then 1 else 0
  have hnorm := partial_expectation_real (bigFlatWeight P J)
    (fun z => graph_mu_sum P z.1.val <| hV z.1.val) (bigFlatSet P J S) H
  have hleft : selectedCellMass ν block side h j =
      ∑ y : ProductSample (BigAlphabet P J),
        productWeight (bigFlatWeight P J) y * H (fun i => y i.val) := by
    unfold selectedCellMass
    apply Fintype.sum_equiv <| flattenBig P J
    intro u
    rw [bigFlatWeight_eq, selectedProduct_rows]
    change (if Blueprint.Analytic.cell h
        (∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (u g i.val).val) = j
        then P.idealMass u else 0) =
      P.idealMass u * (if Blueprint.Analytic.cell h
        (∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (u g i.val).val) = j then 1 else 0)
    split_ifs <;> simp
  rw [hleft, hnorm]
  unfold Blueprint.Analytic.cellMass
  let : Fintype <| Blueprint.Analytic.Tuple (analyticGroups P) <| selectedCounts S :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts S g) → P.Prime g))
  apply Fintype.sum_equiv <| flatPartialRows S |>.trans <| rowPartialTupleEquiv S
  intro x
  change partialProductWeight (bigFlatWeight P J) (bigFlatSet P J S) x * H x =
    if Blueprint.Analytic.cell h
      (Blueprint.Analytic.product (analyticGroups P) (selectedCounts S)
        <| rowPartialTuple S <| flatPartialRows S x) = j then
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S)
        <| rowPartialTuple S <| flatPartialRows S x else 0
  rw [partialProductWeight_rows, rowPartialTuple_product, rowPartialTuple_weight]
  dsimp only [H]
  split_ifs <;> simp

lemma selectedKernel_eq (Q : ℕ) (h ξ : ℝ) (D X : ℕ) :
    selectedKernel ν block side Q h ξ D X =
      Blueprint.Analytic.cellKernel (analyticGroups P)
        (selectedCounts <| patternAuxCoordinates ν block side) Q h ξ D X := by
  unfold selectedKernel Blueprint.Analytic.cellKernel
  rw [selectedCellMass_eq ν block side hV]

end
open Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m) (g : P.Group)

lemma shared_slot_iff (i : Fin J) :
    ν.shared g (ν.slot i) ↔ i ∉ ν.changed g := by
  constructor
  · rintro ⟨j, hj, hn⟩
    have hv := congrArg Fin.val hj
    have he : j = i := Fin.ext hv
    simpa [he] using hn
  · intro hn
    exact ⟨i, rfl, hn⟩

lemma shared_castAdd_iff (i : Fin J) :
    ν.shared g (Fin.castAdd ell i) ↔ i ∉ ν.changed g := by
  rw [← show ν.slot i = Fin.castAdd ell i by apply Fin.ext; rfl, shared_slot_iff]

lemma not_shared_natAdd (i : Fin ell) :
    ¬ν.shared g (Fin.natAdd J i) := by
  rintro ⟨j, hj, _⟩
  have he := congrArg Fin.val hj
  change j.val = J + i.val at he
  omega

end Erdos821.P4Probe
