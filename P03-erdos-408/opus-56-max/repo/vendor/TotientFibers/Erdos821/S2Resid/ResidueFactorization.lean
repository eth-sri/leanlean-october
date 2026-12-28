module

public import Erdos821.S2.ResidueFactorizationTask

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Resid

open Erdos821.Blueprint.Graph

variable (P : PrimeGroups)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ)

theorem sum_pi_prod :
    ∑ x : (i : ι) → α i, ∏ i, f i (x i) = ∏ i, ∑ a : α i, f i a := by
  classical
  simpa using
    (Finset.prod_univ_sum (fun i => Finset.univ) f).symm

theorem uniform_pi_average :
    (Fintype.card ((i : ι) → α i) : ℝ)⁻¹ *
        ∑ x : (i : ι) → α i, ∏ i, f i (x i) =
      ∏ i, (Fintype.card (α i) : ℝ)⁻¹ * ∑ a : α i, f i a := by
  classical
  rw [sum_pi_prod, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]

end

theorem uniform_product_average {α β } [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → ℝ) (g : β → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ *
        ∑ z : α × β, f z.1 * g z.2 =
      ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a) *
        ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g b) := by
  classical
  rw [Fintype.card_prod, Nat.cast_mul, show ∑ z : α × β, f z.1 * g z.2 = (∑ a : α, f a) * ∑ b : β, g b by
      calc
        _ =
            ∑ a : α, ∑ b : β, f a * g b := by
          rw [Fintype.sum_prod_type]
        _ = ∑ a : α, f a * ∑ b : β, g b := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.mul_sum]
        _ = _ := by
          rw [← Finset.sum_mul]]
  grind

theorem edge_product_formula (n) (f : Fin (n + 2) → ℝ) :
    ∏ e : Fin (n + 1), f e.castSucc * f e.succ =
      f 0 * f (Fin.last (n + 1)) * ∏ i : Fin n, f i.succ.castSucc ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail :
        ∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ =
          f 1 * f (Fin.last (n + 2)) *
            ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
      calc
        ∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ =
            ∏ e : Fin (n + 1), f e.castSucc.succ * f e.succ.succ := by
          simp
        _ = f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
          simpa only [Fin.succ_zero_eq_one, Fin.succ_last] using ih (fun i => f i.succ)
    calc
      ∏ e : Fin (n + 2), f e.castSucc * f e.succ =
          f 0 * f 1 *
            ∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ := by
        rw [Fin.prod_univ_succ]
        simp
      _ = f 0 * f 1 *
            (f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2) := by
        grind
      _ = f 0 * f (Fin.last (n + 2)) *
            ∏ i : Fin (n + 1), f i.succ.castSucc ^ 2 := by
        rw [Fin.prod_univ_succ]
        have hidx (i : Fin n) : i.succ.castSucc.succ = i.succ.succ.castSucc := by
          apply Fin.ext
          rfl
        have hprod :
            ∏ i : Fin n, f i.succ.castSucc.succ ^ 2 =
              ∏ i : Fin n, f i.succ.succ.castSucc ^ 2 := by
          simp
        rw [show (Fin.succ (0 : Fin (n + 1))).castSucc = Fin.succ 0 by
            apply Fin.ext
            rfl, hprod]
        simp only [Fin.succ_zero_eq_one]
        ring_nf

theorem zmod_finEquiv_val {p } [NeZero p] (z) :
    ZMod.finEquiv p z = z.val := by
  cases p with
  | zero => exact Fin.elim0 z
  | succ n => exact (Fin.cast_val_eq_self z).symm

section
variable {n : ℕ}

def pointResidueFactor (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p) (r)  :=
  ∏ i : Fin (n + 1),
    if p ∈ active i then if r + (h i : ZMod p) = 0 then 1 else 0
    else if r + h i = 0 then q i else 1

def onePrimePointFactor {p } (eta : Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) (r)  :=
  ∏ i : Fin n,
    if i ∈ active then if r + h i = 0 then 1 else 0
    else 1 - eta i * if r + h i = 0 then 1 else 0

theorem pointResidueFactor_fin (q)
    (h : Fin (n + 1) → ℤ) (active)
    {p } [NeZero p] (z) :
    pointResidueFactor q h active p (ZMod.finEquiv p z) =
      ∏ i : Fin (n + 1),
        if p ∈ active i then if (p : ℤ) ∣ z.val + h i then 1 else 0
        else if (p : ℤ) ∣ z.val + h i then q i else 1 := by
  classical
  unfold pointResidueFactor
  apply Finset.prod_congr rfl
  intro i hi
  have hhit : ZMod.finEquiv p z + h i = 0 ↔
      (p : ℤ) ∣ (z.val : ℤ) + h i := by
    rw [zmod_finEquiv_val, ← show (z.val : ℤ) + h i = z.val + h i by simp]
    simpa  using
      ZMod.intCast_zmod_eq_zero_iff_dvd (z.val + h i) p
  grind

end

def globalPrime (g : P.Group) (p : P.Prime g) : P.GroupPrime :=
  ⟨p.val, by
    change p.val ∈ Finset.univ.biUnion P.primes
    grind⟩

section
variable (p : P.GroupPrime)

noncomputable def groupOfPrime : P.Group := by
  classical
  let hp : ∃ g : P.Group, p.val ∈ P.primes g := by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    grind
  exact Classical.choose hp

theorem groupOfPrime_spec :
    p.val ∈ P.primes (groupOfPrime P p) := by
  classical
  exact Classical.choose_spec (show ∃ g : P.Group, p.val ∈ P.primes g from by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    grind)

end

noncomputable def groupPrimeEquiv : P.GroupPrime ≃ Σ g : P.Group, P.Prime g where
  toFun p := ⟨groupOfPrime P p, ⟨p.val, groupOfPrime_spec P p⟩⟩
  invFun gp := globalPrime P gp.1 gp.2
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv gp := by
    rcases gp with ⟨g, p⟩
    let q : P.GroupPrime := globalPrime P g p
    have hg : groupOfPrime P q = g := by
        classical
        by_contra hne
        exact (Finset.disjoint_left.mp (P.disjoint (groupOfPrime P q) g hne)) (groupOfPrime_spec P q) p.property
    apply Sigma.mk.inj_iff.mpr
    refine ⟨hg, ?_⟩
    apply (Subtype.heq_iff_coe_eq (by
      grind)).2
    rfl

abbrev GroupResidues := (g : P.Group) → (p : P.Prime g) → ZMod p.val

abbrev BigGroupResidues := (g : P.BigGroup) → (p : P.Prime g.val) → ZMod p.val

def groupResiduePathFactor {n } (q)
    (h : Fin (n + 1) → ℤ) (active)
    (r : GroupResidues P)  :=
  ∏ g : P.Group, ∏ p : P.Prime g, pointResidueFactor q h active p.val (r g p)

noncomputable def primeCoordinateEquiv (p : P.GroupPrime) :
    Fin p.val ≃ ZMod ((groupPrimeEquiv P p).2.val) := by
    let g := groupOfPrime P p
    let hp : P.Prime g := ⟨p.val, groupOfPrime_spec P p⟩
    letI := P.primeNeZero g hp
    exact (ZMod.finEquiv p.val).toEquiv

noncomputable def residuesEquivSigma : P.Residues ≃
    ((gp : Σ g, P.Prime g) → ZMod gp.2.val) :=
  (groupPrimeEquiv P).piCongr (primeCoordinateEquiv P)

noncomputable def residuesEquivGroup : P.Residues ≃ GroupResidues P :=
  (residuesEquivSigma P).trans
    (Equiv.piCurry (fun g (p : P.Prime g) => ZMod p.val))

section
variable (y : P.Residues)

theorem residuesEquivSigma_apply (p) :
    residuesEquivSigma P y (groupPrimeEquiv P p) = primeCoordinateEquiv P p (y p) := by
  simp [residuesEquivSigma]

theorem residuesEquivGroup_apply (g) (p) :
    residuesEquivGroup P y g p = residuesEquivSigma P y ⟨g, p⟩ := by
  rfl

end

noncomputable def groupResiduesSplit : GroupResidues P ≃
    P.SmallResidues × BigGroupResidues P where
  toFun r := (fun g p => r g.val p, fun g p => r g.val p)
  invFun z g p := by
    by_cases hb : P.big g = false
    · exact z.1 ⟨g, hb⟩ p
    · have ht : P.big g = true := by
        grind
      exact z.2 ⟨g, ht⟩ p
  left_inv r := by
    simp
  right_inv z := by
    rcases z with ⟨s, b⟩
    apply Prod.ext
    · grind
    grind

noncomputable def groupSplitEquiv : P.Group ≃ P.SmallGroup ⊕ P.BigGroup where
  toFun g := by
    by_cases hg : P.big g = false
    · exact Sum.inl ⟨g, hg⟩
    · have ht : P.big g = true := by
        grind
      exact Sum.inr ⟨g, ht⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv g := by
    grind
  right_inv s := by
    grind

def smallResiduePathFactor {n } (q)
    (h : Fin (n + 1) → ℤ) (active)
    (s : P.SmallResidues)  :=
  ∏ g : P.SmallGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (s g p)

section
variable {F : FixedData} {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)

def smallActiveLabelSet
    (i) (g : P.SmallGroup)  :=
  Finset.univ.image (fun j => Q.labels i g.val j)

section
variable (y : P.SmallResidues) (i : Fin (n + 1)) (g : P.SmallGroup)

def smallHitSet  :=
  Finset.univ.filter (fun p =>
    Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0)

def smallGroupVisitFactor  :=
  ∏ p : P.Prime g.val,
    if p.val ∈ Q.active i then
      if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0
    else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
      visitQ F.q n i else 1

end

theorem active_mem_iff_smallActiveLabelSet
    (i) (g) (p) :
    p.val ∈ Q.active i ↔ p ∈ smallActiveLabelSet P Q i g := by
  classical
  constructor
  · intro hp
    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    have hgroup : g' = g.val := by
      by_contra hne
      exact (Finset.disjoint_left.mp (P.disjoint g' g.val hne)) (by grind) p.property
    subst g'
    apply Finset.mem_image.mpr
    grind
  · intro hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    grind

section
variable (hq : Q.Valid) (y : P.SmallResidues)
include hq

theorem smallCompatible_iff_labels_hit :
    Q.SmallCompatible y ↔
      ∀ i g j,
        Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
  constructor
  · intro hy i g j
    exact (hy i g).2 j
  · intro hh i g
    exact ⟨hq.1 i g.val, hh i g⟩

theorem smallGroupVisitFactor_eq_pow (hcompat : Q.SmallCompatible y)
    (i) (g) :
    smallGroupVisitFactor P Q y i g =
      visitQ F.q n i ^
        (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
  classical
  let T := smallActiveLabelSet P Q i g
  let U := smallHitSet P Q y i g
  rw [show smallGroupVisitFactor P Q y i g = ∏ p : P.Prime g.val, if p ∈ U \ T then visitQ F.q n i else 1 by
      unfold smallGroupVisitFactor
      apply Finset.prod_congr rfl
      intro p hp
      by_cases hT : p ∈ T
      · have hA : p.val ∈ Q.active i :=
          (active_mem_iff_smallActiveLabelSet P Q i g p).2 hT
        have hhit := (Finset.mem_filter.mp ((show T ⊆ U by
                intro p hp
                obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩) hT)).2
        grind
      · have hA : p.val ∉ Q.active i := by grind [active_mem_iff_smallActiveLabelSet]
        by_cases hU : p ∈ U
        · have hhit := (Finset.mem_filter.mp hU).2
          grind
        · by_cases hzero :
            Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0
          · exact False.elim (hU
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩))
          grind, Fintype.prod_ite_mem]
  exact Finset.prod_eq_pow_card (by simp)

end

def smallVisitPathFactor
    (y) (i)  :=
  ∏ g : P.SmallGroup, smallGroupVisitFactor P Q y i g

section
variable (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y) (i : Fin (n + 1))
include hq hcompat

theorem smallVisitPathFactor_eq_pow :
    smallVisitPathFactor P Q y i =
      visitQ F.q n i ^
        ∑ g : P.SmallGroup,
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
  classical
  unfold smallVisitPathFactor
  calc
    _ =
        ∏ g : P.SmallGroup, visitQ F.q n i ^
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
      grind [smallGroupVisitFactor_eq_pow]
    _ = _ := by
      simpa using
        Finset.prod_pow_eq_pow_sum Finset.univ
          (fun g => (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card)
          (visitQ F.q n i)

theorem smallDamping_eq_unmarked_rpow :
    Erdos821.S2Core.smallDamping F J
        (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
      F.q ^ (((∑ g : P.SmallGroup,
        (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card : ℕ) : ℝ) / 2) := by
  unfold Erdos821.S2Core.smallDamping
  rw [show Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) = (J + F.ell) * Fintype.card P.SmallGroup + ∑ g : P.SmallGroup, (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card by
      classical
      let T : (g : P.SmallGroup) → Finset (P.Prime g.val) := fun g =>
        smallActiveLabelSet P Q i g
      let U : (g : P.SmallGroup) → Finset (P.Prime g.val) := smallHitSet P Q y i
      have hTU (g : P.SmallGroup) : T g ⊆ U g := by
        intro p hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩
      have hcardT (g : P.SmallGroup) : (T g).card = J + F.ell := by
        dsimp [T, smallActiveLabelSet]
        rw [Finset.card_image_of_injective _ (hq.1 i g.val)]
        simp
      calc
        Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
            ∑ g : P.SmallGroup, (U g).card := by
          simp [Erdos821.S2Core.smallOmega, U, smallHitSet,
            Erdos821.S2Core.translateSmallResidues]
        _ = ∑ g : P.SmallGroup, (T g).card +
              ∑ g : P.SmallGroup, (U g \ T g).card := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro g hg
          have hc := Finset.card_sdiff_add_card_eq_card (hTU g)
          omega
        _ = (J + F.ell) * Fintype.card P.SmallGroup +
              ∑ g : P.SmallGroup, (U g \ T g).card := by
          have hsum : ∑ g : P.SmallGroup, (T g).card =
              Fintype.card P.SmallGroup * (J + F.ell) := by
            simp [hcardT]
          grind]
  simp

end

end

section
variable (q : ℝ) (hq : 0 ≤ q) (k : ℕ)
include hq

theorem rpow_half_nat_sq :
    (q ^ ((k : ℝ) / 2)) ^ 2 = q ^ k := by
  rw [← Real.rpow_natCast q k,
    ← Real.rpow_natCast (q ^ ((k : ℝ) / 2)) 2,
    ← Real.rpow_mul hq]
  congr 1
  ring

theorem sqrt_nat_pow_eq_rpow_half :
    Real.sqrt q ^ k = q ^ ((k : ℝ) / 2) := by
  rw [← Real.rpow_natCast (Real.sqrt q) k, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hq]
  congr 1
  ring

end

theorem prod_fin_endpoints (m) {α } [CommMonoid α]
    (f : Fin (m + 2) → α) :
    ∏ i : Fin (m + 2), f i =
      f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc := by
  have hprod :
      ∏ i : Fin m, f i.castSucc.succ = ∏ i : Fin m, f i.succ.castSucc := by
    simp
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
    apply Fin.ext
    rfl
  calc
    _ =
        _ := by
      rw [Fin.prod_univ_succ]
    _ = _ := by
      rw [Fin.prod_univ_castSucc]
    _ = _ := by
      grind

theorem visit_power_prod_eq_edge_half (q) (hq : 0 ≤ q) (n) (hn : 0 < n)
    (c : Fin (n + 1) → ℕ) :
    ∏ i : Fin (n + 1), visitQ q n i ^ c i =
      ∏ e : Fin n,
        q ^ ((c e.castSucc : ℝ) / 2) * q ^ ((c e.succ : ℝ) / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : Fin (m + 2) → ℝ := fun i => q ^ ((c i : ℝ) / 2)
    have hvisit :
        ∏ i : Fin (m + 2), visitQ q (m + 1) i ^ c i =
          f 0 * f (Fin.last (m + 1)) *
            ∏ i : Fin m, f i.succ.castSucc ^ 2 := by
      rw [prod_fin_endpoints m (fun i => visitQ q (m + 1) i ^ c i)]
      have hzero : visitQ q (m + 1) (0 : Fin (m + 2)) = Real.sqrt q := by
        simp [visitQ]
      have hlast : visitQ q (m + 1) (Fin.last (m + 1)) = Real.sqrt q := by
        simp [visitQ]
      have hinterior (i : Fin m) :
          visitQ q (m + 1) i.succ.castSucc = q := by
        simp [visitQ, show i.val ≠ m by omega]
      grind [rpow_half_nat_sq, sqrt_nat_pow_eq_rpow_half]
    have hedge := edge_product_formula m f
    grind

section
variable {F : FixedData} {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) (hq : Q.Valid)
include hq

section
variable (y : P.SmallResidues)

theorem smallResiduePathFactor_eq_edgeDamping (hcompat : Q.SmallCompatible y)
    (hn : 0 < n) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      ∏ e : Fin n,
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y) := by
  rw [show smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y = ∏ i : Fin (n + 1), smallVisitPathFactor P Q y i by
      classical
      unfold smallResiduePathFactor smallVisitPathFactor smallGroupVisitFactor
        pointResidueFactor
      let f : (g : P.SmallGroup) → (p : P.Prime g.val) → Fin (n + 1) → ℝ :=
        fun g p i =>
          if p.val ∈ Q.active i then
            if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0
          else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
            visitQ F.q n i else 1
      calc
        ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, ∏ i : Fin (n + 1), f g p i =
            ∏ k : Σ g : P.SmallGroup, P.Prime g.val, ∏ i : Fin (n + 1), f k.1 k.2 i := by
              rw [← Fintype.prod_sigma']
        _ = ∏ i : Fin (n + 1), ∏ k : Σ g : P.SmallGroup, P.Prime g.val,
              f k.1 k.2 i := by
          exact Finset.prod_comm
        _ = ∏ i : Fin (n + 1), ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, f g p i := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [← Fintype.prod_sigma']]
  simp_rw [smallVisitPathFactor_eq_pow P Q hq y hcompat]
  simp_rw [smallDamping_eq_unmarked_rpow P Q hq y hcompat]
  exact visit_power_prod_eq_edge_half F.q (le_of_lt F.q_pos) n hn _

theorem smallResiduePathFactor_eq_zero_of_not_compatible (hbad : ¬ Q.SmallCompatible y) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y = 0 := by
  classical
  have hnot : ¬ ∀ i (g : P.SmallGroup) (j : Fin (J + F.ell)),
      Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
    grind [smallCompatible_iff_labels_hit]
  push Not at hnot
  obtain ⟨i, g, j, hres⟩ := hnot
  let p : P.Prime g.val := Q.labels i g.val j
  have hactive : p.val ∈ Q.active i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    grind
  have hhit : y g p + Q.offset i ≠ 0 := by
    positivity
  unfold smallResiduePathFactor
  apply Finset.prod_eq_zero (Finset.mem_univ g)
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  unfold pointResidueFactor
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  grind

end

section
variable (hn : 0 < n)
include hn

theorem smallResiduePathFactor_eq_compatible_edgeDamping (y) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      if Q.SmallCompatible y then
        ∏ e : Fin n,
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y)
      else 0 := by
  grind [smallResiduePathFactor_eq_edgeDamping, smallResiduePathFactor_eq_zero_of_not_compatible]

theorem smallResidueAverage_eq_smallResidueExpression :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ y : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      Q.smallResidueExpression := by
  unfold Erdos821.S2Core.ResiduePath.smallResidueExpression
  simp_rw [smallResiduePathFactor_eq_compatible_edgeDamping P Q hq hn]

end

end

def bigGroupResiduePathFactor {n } (q)
    (h : Fin (n + 1) → ℤ) (active)
    (b : BigGroupResidues P)  :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (b g p)

abbrev BigResidueCoords :=
  (gp : Σ g : P.BigGroup, P.Prime g.val) → ZMod gp.2.val

noncomputable def bigResidueCoordsEquiv : BigGroupResidues P ≃ BigResidueCoords P :=
  (Equiv.piCurry (fun (g : P.BigGroup) (p : P.Prime g.val) => ZMod p.val)).symm

def bigCoordinatePathFactor {n } (q)
    (h : Fin (n + 1) → ℤ) (active)
    (b : BigResidueCoords P)  :=
  ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
    pointResidueFactor q h active gp.2.val (b gp)

theorem bigResidueExpectation_eq_product {F } {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let e := bigResidueCoordsEquiv P
  calc
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      (Fintype.card (BigResidueCoords P) : ℝ)⁻¹ *
        ∑ c : BigResidueCoords P,
          bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c := by
        rw [Fintype.card_congr e]
        congr 1
        exact Fintype.sum_equiv e
          (fun b => bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b)
          (fun c => bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c)
          (fun b => by
              classical
              unfold bigGroupResiduePathFactor bigCoordinatePathFactor
              rw [← Fintype.prod_sigma']
              apply Finset.prod_congr rfl
              intro gp hgp
              rfl)
    _ = ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
          (Fintype.card (ZMod gp.2.val) : ℝ)⁻¹ *
            ∑ r : ZMod gp.2.val,
              pointResidueFactor (visitQ F.q n) Q.offset Q.active gp.2.val r := by
        simpa [bigCoordinatePathFactor] using
          uniform_pi_average
            (ι := Σ g : P.BigGroup, P.Prime g.val)
            (α := fun gp => ZMod gp.2.val)
            _
    _ = _ :=
        Fintype.prod_sigma'
          (fun (g : P.BigGroup) (p : P.Prime g.val) =>
            (Fintype.card (ZMod p.val) : ℝ)⁻¹ *
              ∑ r : ZMod p.val,
                pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r)
    _ = _ := by
        apply Finset.prod_congr rfl
        intro g hg
        apply Finset.prod_congr rfl
        intro p hp
        classical
        let := P.primeNeZero g.val p
        rw [ZMod.card]
        unfold Erdos821.S2Core.onePrimeExpectation
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        simpa [onePrimePointFactor] using
          by
              classical
              apply Finset.prod_congr rfl
              intro i hi
              have hactive := show p.val ∈ Q.active i ↔ i ∈ Q.activeVisits g p by
                  classical
                  constructor
                  · intro hp
                    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
                    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
                    have hgroup : g' = g.val := by
                      by_contra hne
                      exact (Finset.disjoint_left.mp (P.disjoint g' g.val hne)) (by grind) p.property
                    subst g'
                    apply Finset.mem_filter.mpr
                    grind
                  · intro hi
                    obtain ⟨j, hj⟩ := by simpa [Erdos821.S2Core.ResiduePath.activeVisits] using hi
                    apply Finset.mem_biUnion.mpr
                    refine ⟨g.val, Finset.mem_univ _, ?_⟩
                    grind
              by_cases ha : p.val ∈ Q.active i
              · grind
              · by_cases hh : r + Q.offset i = 0 <;>
                  simp [ha, show i ∉ Q.activeVisits g p by grind, hh, eta]

theorem groupResiduePathFactor_split {n } (q)
    (h : Fin (n + 1) → ℤ) (active)
    (s) (b) :
    groupResiduePathFactor P q h active ((groupResiduesSplit P).symm (s, b)) =
      smallResiduePathFactor P q h active s * bigGroupResiduePathFactor P q h active b := by
  classical
  let fs : P.SmallGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (s g p)
  let fb : P.BigGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (b g p)
  calc
    _ =
        _ := by
      unfold groupResiduePathFactor
      apply Finset.prod_congr rfl
      intro g hg
      cases hg' : P.big g with
      | false => simp [groupSplitEquiv, groupResiduesSplit, hg', fs]
      | true => simp [groupSplitEquiv, groupResiduesSplit, hg', fb]
    _ = _ :=
      (groupSplitEquiv P).prod_comp (Sum.elim fs fb)
    _ = _ := by
      simp [smallResiduePathFactor, bigGroupResiduePathFactor, fs, fb,
        Fintype.prod_sum_type]

theorem residueExpectation_eq_smallBigAverages {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ s : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
      ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
  classical
  let e : P.Residues ≃ P.SmallResidues × BigGroupResidues P :=
    (residuesEquivGroup P).trans (groupResiduesSplit P)
  have hfactor (y : P.Residues) :
      P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y =
        smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).2 := by
    rw [← show groupResiduePathFactor P (Erdos821.Blueprint.Graph.visitQ F.q n) Q.offset Q.active (residuesEquivGroup P y) = P.residuePathFactor n (Erdos821.Blueprint.Graph.visitQ F.q n) Q.offset Q.active y by
        classical
        unfold groupResiduePathFactor
        rw [← Fintype.prod_sigma']
        calc
          _ =
              _ := by
            apply Finset.prod_congr rfl
            intro gp hgp
            rw [residuesEquivGroup_apply]
          _ = _ := by
            exact ((groupPrimeEquiv P).prod_comp
              (fun gp =>
                pointResidueFactor (Erdos821.Blueprint.Graph.visitQ F.q n) Q.offset Q.active gp.2.val (residuesEquivSigma P y gp))).symm
          _ = _ := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [residuesEquivSigma_apply]
          _ = _ := by
            unfold PrimeGroups.residuePathFactor
            apply Finset.prod_congr rfl
            intro p hp
            let gp := groupPrimeEquiv P p
            let : NeZero p.val := ⟨(P.prime gp.1 gp.2.val gp.2.property).ne_zero⟩
            change pointResidueFactor (Erdos821.Blueprint.Graph.visitQ F.q n) Q.offset Q.active p.val
              (ZMod.finEquiv p.val (y p)) = _
            grind [pointResidueFactor_fin]]
    have heq : residuesEquivGroup P y = (groupResiduesSplit P).symm (e y) := by
      grind
    grind [groupResiduePathFactor_split]
  calc
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        (Fintype.card (P.SmallResidues × BigGroupResidues P) : ℝ)⁻¹ *
          ∑ z : P.SmallResidues × BigGroupResidues P,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
              bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2 := by
      unfold PrimeGroups.residueExpectation
      rw [Fintype.card_congr e]
      congr 1
      exact Fintype.sum_equiv e
        (fun y => P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y)
        (fun z => smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2)
        hfactor
    _ =
        ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
          ∑ s : P.SmallResidues,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
        ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
          ∑ b : BigGroupResidues P,
            bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
      grind [uniform_product_average]

theorem residueFactorizationTask_proof :
    Erdos821.S2Core.ResidueFactorizationTask := by
  intro F P J m n A Q hn hq
  grind [residueExpectation_eq_smallBigAverages, smallResidueAverage_eq_smallResidueExpression, bigResidueExpectation_eq_product]
