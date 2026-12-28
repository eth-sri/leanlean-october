module

public import Erdos821.P3Edge.Absolute
public import Erdos821.P3Edge.RowSummable
public import Erdos821.P3Edge.RowSupport
public import Erdos821.P3Edge.BigFibres
public import Erdos821.P3Edge.Polylog

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m)

section
variable (v : Fin A.patternCount)

/-- Per-pattern supremum of coefficient norms. -/
def patternSup  :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))

lemma patternSup_nonneg :
    0 ≤ patternSup A v := by
  classical
  unfold patternSup
  rcases Set.eq_empty_or_nonempty (Set.range (fun z : P.BigLabels (J + F.ell) ×
      P.BigLabels (J + F.ell) × P.BigAux J =>
      ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) with h | h
  · rw [h]
    simp
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
    exact le_trans (norm_nonneg _) (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self z))

end

lemma sum_patternSup_eq :
    ∑ v : Fin A.patternCount, patternSup A v = A.patternMass := rfl

lemma patternMass_nonneg : 0 ≤ A.patternMass := by
  rw [← sum_patternSup_eq]
  exact Finset.sum_nonneg (fun v _ => patternSup_nonneg A v)

end

lemma edgeChoiceCoefficient_norm_le_patternSup (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      patternSup A c.2.2.1 * |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1
        (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2| := by
  classical
  unfold edgeChoiceCoefficient
  simp only []
  have hphase : ‖phase (theta * edgeDelta A (A.pattern c.2.2.1) (edgeForward i)
      (permuteActive c.1 s).2.1 c.2.2.2.1)‖ = 1 :=
    by
        unfold phase
        rw [Complex.norm_exp]
        simp
  have hcoeff : ∀ (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J),
      ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower
        ((A.pattern c.2.2.1).D (permuteActive c.1 s).2.1 c.2.2.2.1) A.zeta‖ ≤
        patternSup A c.2.2.1 := by
    intro a b u
    calc _
        = ‖(A.pattern c.2.2.1).coefficient a b u‖ * 1 := by
          rw [norm_mul, norm_imaginaryPower, mul_one]
      _ ≤ patternSup A c.2.2.1 := by
          rw [mul_one]
          classical
          unfold patternSup
          exact le_csSup (Set.finite_range _).bddAbove
            (Set.mem_range_self (⟨a, b, u⟩ : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J))
  by_cases hf : edgeForward i = true
  · simp only [hf, ite_true] at ⊢
    rw [hf] at hphase
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one,
      mul_comm (patternSup A c.2.2.1) _]
    exact mul_le_mul_of_nonneg_left (hcoeff (P.restrictBig (permuteActive c.1 s).2.1)
          (P.restrictBig (permuteActive c.2.1 t).2.1) (fun g => c.2.2.2.1 g.val)) (abs_nonneg _)
  · rw [ite_eq_right hf] at ⊢
    have hz := hcoeff (P.restrictBig (permuteActive c.2.1 t).2.1)
      (P.restrictBig (permuteActive c.1 s).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      hphase, mul_one, mul_comm (patternSup A c.2.2.1) _]
    gcongr

/-- Source dampings ≤ 1 for physical states. -/
lemma source_damp_le_one (F) (r : MemoryParameters F)
    (J) (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (hphys : P.smallPhysical y a) (Zs) :
    smallDamping F J y * r.rho ^ Zs ≤ 1 := by
  have h1 : smallDamping F J y ≤ 1 := by
      classical
      unfold smallDamping
      -- Exponent in definition is ((omega:ℝ) - (↑J+↑ell)*↑card)/2 (with separate casts, as elaborated for ℝ ops)
      -- Prove it nonneg.
      have hexp_nonneg : 0 ≤ (smallOmega y - (J + F.ell) * (Fintype.card P.SmallGroup : ℝ)) / 2 := by
        have hge : (((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) ≤ (smallOmega y : ℝ)) := by
          have hsum : ∑ _g : P.SmallGroup, ((J : ℝ) + (F.ell : ℝ)) ≤ ∑ g : P.SmallGroup,
              ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro g _
            exact (show ∀ g : P.SmallGroup, (J : ℝ) + (F.ell : ℝ) ≤ ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) by
                intro g
                have hle : J + F.ell ≤ (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card :=
                  by
                      classical
                      -- a g.val : Fin M → Prime, injective with y=0
                      obtain ⟨hinj, hzero⟩ := hphys g
                      -- Range of a is subset of zeros, card range = M (since injective, Fintype Fin M)
                      calc J + F.ell = _ := (show (Finset.image (a g.val) Finset.univ).card = J + F.ell by
                          rw [Finset.card_image_of_injective _ hinj]
                          simp).symm
                        _ ≤ _ := Finset.card_le_card (show Finset.image (a g.val) Finset.univ ⊆ Finset.univ.filter (fun p : P.Prime g.val => y g p = 0) by grind)
                have hcast : ((J + F.ell : ℕ) : ℝ) = (J : ℝ) + (F.ell : ℝ) := by
                  push_cast
                  ring_nf
                rw [← hcast]
                exact Nat.cast_le.mpr hle) g
          have lhs_eq : ∑ _g : P.SmallGroup, ((J : ℝ) + (F.ell : ℝ))
              = ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          have rhs_eq : ∑ g : P.SmallGroup,
              ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ)
              = (smallOmega y : ℝ) := by
            unfold smallOmega
            rw [Nat.cast_sum]
          linarith
        linarith
      exact Real.rpow_le_one F.q_pos.le F.q_lt.le hexp_nonneg
  have h2 : r.rho ^ Zs ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le
  have hnn2 : 0 ≤ r.rho ^ Zs := pow_nonneg r.rho_pos.le _
  nlinarith

/-- Sum-product interchange over a finite dependent Pi type. -/
lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ g, Fintype (α g)] [∀ g, DecidableEq (α g)]
    (h : (g : ι) → α g → ℝ) :
    ∑ x : (g : ι) → α g, ∏ g : ι, h g (x g) = ∏ g : ι, ∑ x_g : α g, h g x_g := by
  classical
  have h1 := Finset.prod_univ_sum (fun g => Finset.univ)
    h
  rw [Fintype.piFinset_univ] at h1
  exact h1.symm

/-- Product over all groups splits into big groups and small groups. -/
lemma prod_group_split (H : P.Group → ℝ) :
    ∏ g : P.Group, H g = (∏ g : P.BigGroup, H g.val) * ∏ g : P.SmallGroup, H g.val := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g => P.big g = true)]
  congr 1
  · symm
    apply Finset.prod_bij (fun g _ => g.val)
    · simp
    · grind
    · simp
    simp
  · symm
    apply Finset.prod_bij (fun g _ => g.val)
    · simp
    · grind
    · simp
    simp

/-- Sum over `b : P.Labels (J + F.ell)` of a product over big and small groups factorizes. -/
lemma sum_labels_split
    (F_big : (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ)
    (F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ) :
    ∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup, F_big g (b g.val)) * ∏ g : P.SmallGroup, F_small g (b g.val) =
    (∏ g : P.BigGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_big g b_g) *
    ∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g := by
  classical
  let F_all : (g : P.Group) → (Fin (J + F.ell) → P.Prime g) → ℝ :=
    fun g b_g => if h : P.big g = true then F_big ⟨g, h⟩ b_g
      else F_small ⟨g, Bool.eq_false_iff.mpr h⟩ b_g
  simp_rw [show ∀ b : P.Labels (J + F.ell), (∏ g : P.BigGroup, F_big g (b g.val)) * ∏ g : P.SmallGroup, F_small g (b g.val) = ∏ g : P.Group, F_all g (b g) by grind [prod_group_split]]
  rw [sum_pi_prod F_all, prod_group_split _]
  congr 1
  · apply Finset.prod_congr rfl
    grind
  · apply Finset.prod_congr rfl
    grind

section
variable (r : MemoryParameters F) (n : ℕ) (A : Model F P J m) (ν : Pattern P J F.ell m)

/-- `rawEdgeWeight` is nonnegative when `V > 0` and `tiltedMu ≥ 0`. -/
lemma rawEdgeWeight_nonneg (u)
    (ss tt) (tr)
    (hV : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    0 ≤ rawEdgeWeight A n r.rho ν u ss tt tr := by
  unfold rawEdgeWeight
  have haux : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
  have hfresh : 0 ≤ freshBigFactor F n ν tr.2.1 tt.2.1 := by
    unfold freshBigFactor
    apply Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun idx _ => ?_))
    grind
  have hVbig : 0 ≤ ∏ g : P.BigGroup, P.V g.val ^ (-((tr.2.1 g).card : ℤ)) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hVsmall : 0 ≤ smallTargetFactor (P := P) F :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hd1 : 0 ≤ smallDamping F J ss.1 := Real.rpow_nonneg F.q_pos.le _
  have hd2 : 0 ≤ smallDamping F J tt.1 := Real.rpow_nonneg F.q_pos.le _
  have hrho : 0 ≤ r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card +
      ∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card) :=
    pow_nonneg r.rho_pos.le _
  positivity

/-- Pointwise factorization and upper bound of `|rawEdgeWeight| * memoryWeight` on a valid raw edge. -/
lemma rawEdgeWeight_mul_weight_le (forward) (u)
    (ss tt) (tr)
    (hV : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (hvalid : rawEdgeValid A ν forward u ss tt tr) :
    |rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt ≤
      ν.auxMass u * P.memoryWeight r.v ss *
        ((∏ g : P.BigGroup,
          if bigGroupValid ν (edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
            bigGroupWeight F r n ν (edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
          else 0) *
        ∏ g : P.SmallGroup,
          if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues (edgeDelta A ν forward ss.2.1 u) ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues (edgeDelta A ν forward ss.2.1 u) ss.1 g)
          else 0) := by
  classical
  set delta := edgeDelta A ν forward ss.2.1 u
  have hbg : ∀ g : P.BigGroup,
      bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    obtain ⟨hB, hA, hinj, hprom, hmem⟩ := hg g
    refine ⟨fun idx hidx => (hB idx hidx).1, hA, ?_, ?_⟩
    · intro j hj
      exact (hcomp g.val (ν.slot j) ⟨j, rfl, hj⟩).symm
    · intro idx
      exact ⟨(hprom idx).1, (hprom idx).2.1⟩
  have hsg : ∀ g : P.SmallGroup,
      tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hphys_t g).1, ?_, ?_⟩
    · intro idx
      have h0 := (hphys_t g).2 idx
      rwa [hsmall_eq] at h0
    · intro j
      exact (hcomp g.val _ ⟨j, rfl, show j ∉ ν.changed g.val by
          rw [ν.small g.val g.property]
          exact Finset.notMem_empty j⟩).symm
  set B_prod := ∏ g : P.BigGroup,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
    else 0
  set S_prod := ∏ g : P.SmallGroup,
    if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
    else 0
  have hB_nn : 0 ≤ B_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    rw [ite_eq_left (hbg g)]
    exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
  have hdamp := source_damp_le_one F r J ss.1 ss.2.1 hvalid.1
    (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card)
  rw [show |rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt = ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod) * (smallDamping F J ss.1 * r.rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card) by
      rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt tr hV htilted), show P.memoryWeight r.v tt = P.memoryWeight r.v ss * ∏ g : P.BigGroup, r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card by
          unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro g _
          have hinj : Function.Injective (tr.2.2 g) := (hvalid.2.2.2.2.2 g).2.2.1
          rw [rawEdgeValid_memory_card A ν forward u ss tt tr hvalid g, pow_add]
          have hsub : r.v ^ ((ss.2.2 g).card - (tr.2.1 g).card) =
              r.v ^ (ss.2.2 g).card / r.v ^ (tr.2.1 g).card := by
            rw [eq_div_iff (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one r.v_gt))), ← pow_add, Nat.sub_add_cancel (by
                have hc := Fintype.card_le_of_injective (tr.2.2 g) hinj
                simpa using hc)]
          grind,
        show B_prod = freshBigFactor F n ν tr.2.1 tt.2.1 * (∏ g : P.BigGroup, P.V g.val ^ (-((tr.2.1 g).card : ℤ))) * r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card) * ∏ g : P.BigGroup, r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card by
            rw [show B_prod = ∏ g : P.BigGroup, bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) by grind]
            unfold bigGroupWeight freshBigFactor
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              ← Finset.prod_pow_eq_pow_sum]
            congr 1
            congr 1
            apply Finset.prod_congr rfl
            intro g _
            rw [(hvalid.2.2.2.2.2 g).2.2.2.2]
            rfl, show S_prod = smallTargetFactor (P := P) F * smallDamping F J tt.1 by
                rw [show S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (tt.1 g) by
                    apply Finset.prod_congr rfl
                    intro g _
                    rw [ite_eq_left (hsg g), hvalid.2.2.2.2.1], prod_smallGroupWeight_eq]]
      unfold rawEdgeWeight
      ring]
  calc _
      ≤ _ := by
        apply mul_le_mul_of_nonneg_left hdamp
        exact mul_nonneg (mul_nonneg (by
            unfold Pattern.auxMass
            exact Finset.prod_nonneg (fun g _ =>
              Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))) (memoryWeight_nonneg r ss)) (mul_nonneg hB_nn (by
            apply Finset.prod_nonneg (fun g _ => ?_)
            rw [ite_eq_left (hsg g)]
            exact smallGroupWeight_nonneg F J g (hV g.val) _))
    _ = _ := mul_one _

end

section
variable (F : FixedData) (r : MemoryParameters F) (n : ℕ) (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell)) (g : P.BigGroup) (B_g : Finset (Fin (J + F.ell)))

section
variable (A_g : Finset (Fin (J + F.ell)))

/-- Inner sum over target labels `b_g` for a single big group. -/
def bigChoiceLabelSum
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card)  :=
  ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g
    else 0

/-- Sum over retrieval maps `f_g` and target labels `b_g` for a single big group. -/
def bigChoiceMapSum  :=
  ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card,
    bigChoiceLabelSum F r n ν delta ss g B_g A_g f_g

end

/-- Sum over retrieved sets `A_g`, retrieval maps `f_g`, and target labels `b_g` for a single big group. -/
def bigChoiceRetrSum  :=
  ∑ A_g : Finset (Fin (J + F.ell)),
    bigChoiceMapSum F r n ν delta ss g B_g A_g

end

lemma prod_le_const_pow {α } [Fintype α] (f : α → ℝ) (C)
    (hf0 : ∀ a, 0 ≤ f a) (hfC : ∀ a, f a ≤ C) :
    ∏ a : α, f a ≤ C ^ Fintype.card α := by
  classical
  rw [← Finset.card_univ]
  exact (show ∀ s : Finset α, ∏ a ∈ s, f a ≤ C ^ s.card by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hfC a) ih (Finset.prod_nonneg (fun x _ => hf0 x))
          (le_trans (hf0 a) (hfC a))) Finset.univ

/-- Sum over `(tr, b)` of the factorized group products is bounded by
`Cbig ^ card BigGroup * Csmall ^ card SmallGroup`. -/
lemma sum_transfer_labels_le (F : FixedData) (r) (n)
    (Cprom Csmall0)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta) (ss) :
    ∑ tr : TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
            bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues delta ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
          else 0) ≤
      bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
        max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g b_g =>
      if b_g ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta ss.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
      else 0
  let F_big : TransferChoice ss → (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun tr g b_g =>
      if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g
      else 0
  rw [show ∑ tr : TransferChoice ss, ∑ b : P.Labels (J + F.ell), (∏ g : P.BigGroup, F_big tr g (b g.val)) * ∏ g : P.SmallGroup, F_small g (b g.val) = (∑ tr : TransferChoice ss, ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) * ∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun tr _ => sum_labels_split _ F_small)]
  rw [show ∑ tr : TransferChoice ss, ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g) = ∏ g : P.BigGroup, ∑ B_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta ss g B_g by
      unfold TransferChoice
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl (fun B _ => (show ∀ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ p : (A : (g : P.BigGroup) → Finset (Fin (J + F.ell))) × ((g : P.BigGroup) → (i : {i : Fin (J + F.ell) // i ∈ A g}) → Fin (ss.2.2 g).card), ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (p.1 g) (p.2 g) = ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta ss g (B g) by
          intro B
          rw [Fintype.sum_sigma]
          rw [show ∑ a : P.BigGroup → Finset (Fin (J + F.ell)), ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ a g} → Fin (ss.2.2 g).card, ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (a g) (f g) = ∑ a : P.BigGroup → Finset (Fin (J + F.ell)), ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta ss g (B g) (a g) from Finset.sum_congr rfl (fun a _ =>
                sum_pi_prod (fun g f_g => bigChoiceLabelSum F r n ν delta ss g (B g) (a g) f_g))]
          exact sum_pi_prod _) B)]
      exact sum_pi_prod _]
  apply mul_le_mul (by
      apply prod_le_const_pow
      · intro g
        refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
          Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
        split_ifs
        · exact bigGroupWeight_nonneg F r n ν delta g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
        positivity
      · intro g
        exact bigGroup_sum_le F r n Cprom hCprom ν delta g (hVlo g.val)
          (htilted_nn g) (htilted_sum g) (ss.2.1 g.val) (ss.2.2 g)) (by
      apply prod_le_const_pow
      · intro g
        refine Finset.sum_nonneg (fun b_g _ => ?_)
        dsimp [F_small]
        split_ifs
        · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
        positivity
      · intro g
        exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0 g (hVlo g.val) _ _)
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun b_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    positivity
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _

/-- For a fixed choice `c : EdgeChoice A s`, summing over `t ∈ S` is bounded by the
sum over target labels `b : P.Labels (J + F.ell)`. -/
lemma sum_target_for_choice_le (r : MemoryParameters F) (n : ℕ) (theta : ℝ) (i : Fin n)
    (A : Model F P J m) (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (S : Finset (P.MemoryState (J + F.ell)))
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    (∑ t ∈ S,
      if edgeChoiceValid A .all i s t c then
        ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
      else 0) ≤
    patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid (A.pattern c.2.2.1)
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
            bigGroupWeight F r n (A.pattern c.2.2.1)
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
          else 0) *
        ∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues
                (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                s.1 g)
              (fun j => (permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              s.1 g)
          else 0 := by
  classical
  set ss := permuteActive c.1 s
  set ν := A.pattern c.2.2.1
  set u := c.2.2.2.1
  set tr := c.2.2.2.2
  set delta := edgeDelta A ν (edgeForward i) ss.2.1 u
  let Term : P.Labels (J + F.ell) → ℝ := fun b =>
    (∏ g : P.BigGroup,
      if bigGroupValid ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
      else 0) *
    ∏ g : P.SmallGroup,
      if b g.val ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta s.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta s.1 g)
      else 0
  calc _
      = _ := by
        rw [← Finset.sum_filter]
    _ ≤ _ :=
        Finset.sum_le_sum (show ∀ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c), ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t ≤ patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1) by
            intro t ht
            have hraw := rawEdgeWeight_mul_weight_le r n A ν _ u ss _
              tr hV htilted (show edgeChoiceValid A .all i s t c by grind).1
            rw [show P.memoryWeight r.v (permuteActive c.2.1 t) = P.memoryWeight r.v t from rfl, show P.memoryWeight r.v ss = P.memoryWeight r.v s from rfl] at hraw
            calc _
                ≤ _ :=
                  mul_le_mul_of_nonneg_right (edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t c) (memoryWeight_nonneg r t)
              _ = _ := by ring
              _ ≤ patternSup A c.2.2.1 *
                  (ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1)) :=
                  mul_le_mul_of_nonneg_left hraw (patternSup_nonneg A c.2.2.1)
              _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
                  Term (P.act c.2.1 t.2.1) := by ring)
    _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          ∑ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
            Term _ := by
        rw [← Finset.mul_sum]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            rw [← Finset.sum_image (by
                intro t₁ ht₁ t₂ ht₂ heq
                have hv₁ : edgeChoiceValid A .all i s t₁ c := by grind
                have hv₂ : edgeChoiceValid A .all i s t₂ c := by grind
                have h1 : t₁.1 = t₂.1 := (valid_target_small A i s t₁ c hv₁).trans
                  (valid_target_small A i s t₂ c hv₂).symm
                have h2 : t₁.2.1 = t₂.2.1 := by
                  funext g j
                  have hj := congrArg (fun b => b g ((c.2.1 g).symm j)) heq
                  simpa [PrimeGroups.act] using hj
                have h3 : t₁.2.2 = t₂.2.2 := by
                  funext g
                  exact (valid_target_mem A i s t₁ c hv₁ g).trans (valid_target_mem A i s t₂ c hv₂ g).symm
                grind)]
            exact Finset.sum_le_univ_sum_of_nonneg (by
                intro b
                apply mul_nonneg
                · apply Finset.prod_nonneg (fun g _ => ?_)
                  split_ifs
                  · exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
                  positivity
                · apply Finset.prod_nonneg (fun g _ => ?_)
                  split_ifs
                  · exact smallGroupWeight_nonneg F J g (hV g.val) _
                  positivity)) (by
            apply mul_nonneg
            · apply mul_nonneg (patternSup_nonneg A c.2.2.1)
              unfold Pattern.auxMass
              exact Finset.prod_nonneg (fun g _ =>
                Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
            · exact memoryWeight_nonneg r s)
