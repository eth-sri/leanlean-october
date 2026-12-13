module

public import Erdos821.P3Clean.ResidueAction
public import Mathlib.Data.Fintype.CardEmbedding
public import Erdos821.Leaves.Damped

/-! The damping factors of a literal clean edge. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {P : PrimeGroups} {F : FixedData}

section
variable {M : ℕ}

def pendingDamping (rho : ℝ) (s : P.MemoryState M) : ℝ :=
  rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices <| s.2.2 g).card)

variable (r : MemoryParameters F) (s : P.MemoryState M)

theorem pendingDamping_nonneg :
    0 ≤ pendingDamping r.rho s := pow_nonneg r.rho_pos.le _

theorem pendingDamping_le_one :
    pendingDamping r.rho s ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le

end

section
variable {J m : ℕ} (A : Model F P J m) (n : ℕ)

theorem rawEdgeWeight_rho (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState <| J + F.ell) (c : TransferChoice s) :
    rawEdgeWeight A n rho ν u s t c =
      pendingDamping rho s * rawEdgeWeight A n 1 ν u s t c * pendingDamping rho t := by
  simp only [rawEdgeWeight, one_pow, mul_one, pendingDamping, pow_add]
  ring

variable (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
  (phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)
  (s t : P.MemoryState <| J + F.ell)

theorem edgeChoiceCoefficient_rho (c : EdgeChoice A s) :
    edgeChoiceCoefficient A n rho theta i s t c =
      (pendingDamping rho s : ℂ) * edgeChoiceCoefficient A n 1 theta i s t c *
        (pendingDamping rho t : ℂ) := by
  simp only [edgeChoiceCoefficient]
  rw [rawEdgeWeight_rho A n rho (A.pattern c.2.2.1) c.2.2.2.1
    (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2]
  simp only [Complex.ofReal_mul]
  change (pendingDamping rho s : ℂ) * _ * (pendingDamping rho t : ℂ) * _ * _ = _
  ring

theorem memoryEdgeKernel_rho :
    memoryEdgeKernel A n rho theta i mode phi s t =
      (pendingDamping rho s : ℂ) * memoryEdgeKernel A n 1 theta i mode phi s t *
        (pendingDamping rho t : ℂ) := by
  classical
  have hc (c : EdgeChoice A s) :
      (if edgeChoiceValid A mode i s t c then
        edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0) =
      (pendingDamping rho s : ℂ) *
        (if edgeChoiceValid A mode i s t c then
          edgeChoiceCoefficient A n 1 theta i s t c * phi s t c else 0) *
        (pendingDamping rho t : ℂ) := by
    by_cases h : edgeChoiceValid A mode i s t c
    · rw [ite_eq_left h, ite_eq_left h, edgeChoiceCoefficient_rho]
      ring
    · simp [*]
  simp only [memoryEdgeKernel]
  simp_rw [hc]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end

theorem memoryMass_nonneg (J n : ℕ)
    (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s : P.MemoryState <| J + F.ell) : 0 ≤ P.memoryMass F J n s := by
  classical
  have ht (g : P.BigGroup) (p : P.Prime g.val) : 0 ≤ tiltedMu F P n g.val p := by
    unfold tiltedMu
    apply inv_nonneg.mpr
    exact mul_pos (mul_pos (hV g.val)
      <| by exact_mod_cast P.prime g.val p.val p.property |>.pos) (hb g p) |>.le
  have hg (g : P.BigGroup) : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) := by
    unfold PrimeGroups.groupMemoryMass
    apply div_nonneg
    · apply Multiset.prod_nonneg
      intro z hz
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hz
      apply ht
    · positivity
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg fun g _ => zpow_nonneg (hV g.val).le _
      · exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ => ht g _
    · exact Finset.prod_nonneg fun g _ => hg g
  positivity

end

/-! Counting the ell-slot extensions of a fixed ordered small prefix. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {g : P.Group}

variable (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val) (d : Fin J → P.Prime g)

def smallPrefixFibre : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j

theorem smallPrefixFibre_nonempty (h : smallPrefixFibre J ell y d |>.Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (y · = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := Finset.mem_filter.mp ha |>.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    grind
  · intro j
    rw [← hprefix j]
    exact hzero _
  · rw [← show (Finset.univ.image a).card = J + ell by
        rw [Finset.card_image_of_injective _ hinj]
        simp]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩

theorem smallPrefixFibre_card (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (y · = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (y · = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, show D.card = J by
      rw [Finset.card_image_of_injective _ hd]
      simp]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val <| Fin.natAdd J i, by
        obtain ⟨ha, hzero, hprefix⟩ := Finset.mem_filter.mp a.property |>.2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        grind⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := Finset.mem_filter.mp a.property |>.2
        have hh := ha <| congrArg Subtype.val hij
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := (Finset.mem_filter.mp a.property |>.2).2.2 j
      exact ha.trans ((Finset.mem_filter.mp b.property |>.2).2.2 j).symm
    · exact congrArg Subtype.val <| congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using (Fintype.card_le_of_injective suffix hinj)

end

/-! The Cauchy estimate for a small-conditioning map, with its fibre count explicit. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem norm_sum_sq_le_card {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := le_trans (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.mpr <| norm_sum_le _ _) (by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (‖f ·‖))

theorem conditioning_normSq_bound {α β : Type*} [Fintype β]
    (s : Finset α) (projection : α → β) (u : β → ℂ) (C : ℝ)
    (hC : ∀ d, ‖u d‖ ^ 2 * ((s.filter (projection · = d)).card : ℝ) ≤ C)
    (f : α → ℂ) :
    (∑ d : β, ‖u d * ∑ a ∈ s.filter (projection · = d), f a‖ ^ 2) ≤
      C * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ d : β, C * ∑ a ∈ s.filter (projection · = d), ‖f a‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul, mul_pow]
      exact le_trans
        (mul_le_mul_of_nonneg_left (norm_sum_sq_le_card _ f) <| sq_nonneg _)
        <| le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right (hC d)
          <| Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_fiberwise

variable (F : FixedData)

/-- The only factorial exponent in the small-conditioning map is ell. -/
theorem small_conditioning_multiplier_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (M z : ℕ) (V : ℝ), M ≤ z → F.vMin ≤ V →
      V ^ (-(F.ell : ℤ)) * ((z - M + F.ell).descFactorial F.ell : ℝ) *
        F.q ^ ((z : ℝ) - (M : ℝ)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    damped_factorial_bound F.q F.vMin F.q_pos F.q_lt F.vMin_pos F.ell
  refine ⟨C, hC, ?_⟩
  intro M z V hMz hV
  have hq : F.q ^ ((z - M : ℕ) : ℝ) ≤ F.q ^ (((z - M : ℕ) : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge F.q_pos F.q_lt.le
    have hh : (0 : ℝ) ≤ ((z - M : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hVpos := F.vMin_pos.trans_le hV
  rw [← Nat.cast_sub hMz]
  exact mul_le_mul_of_nonneg_left hq
    (mul_nonneg (zpow_nonneg hVpos.le _) <| Nat.cast_nonneg _) |>.trans
    <| hbound F.ell (z - M) V le_rfl hV

theorem small_prefix_multiplier_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (g : P.Group) (J : ℕ)
      (y : (p : P.Prime g) → ZMod p.val) (d : Fin J → P.Prime g),
      F.vMin ≤ P.V g →
        P.V g ^ (-(F.ell : ℤ)) * (smallPrefixFibre J F.ell y d |>.card : ℝ) *
          F.q ^ (((Finset.univ.filter (y · = 0)).card : ℝ) -
            ((J + F.ell : ℕ) : ℝ)) ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := small_conditioning_multiplier_uniform F
  refine ⟨C, hC, ?_⟩
  intro P g J y d hV
  by_cases hs : (smallPrefixFibre J F.ell y d).Nonempty
  · obtain ⟨hd, hy, hz⟩ := smallPrefixFibre_nonempty J F.ell y d hs
    have hc := smallPrefixFibre_card J F.ell y d hd hy
    have heq : (Finset.univ.filter (y · = 0)).card - J =
        (Finset.univ.filter (y · = 0)).card - (J + F.ell) + F.ell := by
      omega
    rw [heq] at hc
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) <| zpow_nonneg (F.vMin_pos.trans_le hV).le _)
      (Real.rpow_nonneg F.q_pos.le _) |>.trans <| hbound _ _ _ hz hV
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] using hC.le

def normalizedSmallCoefficient (J : ℕ) (V : ℝ) (z : ℕ) : ℝ :=
  Real.sqrt <| V ^ (-(F.ell : ℤ)) * F.q ^ ((z : ℝ) - ((J + F.ell : ℕ) : ℝ))

end

/-! Converting a constant per small group into the fixed logarithmic exponent. -/

section
open Erdos821.Blueprint.Graph

theorem smallGroup_card (P : PrimeGroups) :
    Fintype.card P.SmallGroup = P.smallGroups.card := by
  rw [Fintype.card_subtype]
  rfl

theorem small_group_gain (F : FixedData) (C : ℝ) (hC : 1 ≤ C)
    (x : ℝ) (P : PrimeGroups) (hP : P.Admissible F x) (hL : 0 < L x) :
    C ^ Fintype.card P.SmallGroup ≤ L x ^ (F.C₀ * Real.log C) := by
  have hCp := zero_lt_one.trans_le hC
  have hs : (Fintype.card P.SmallGroup : ℝ) ≤ F.C₀ * T x := by
    rw [smallGroup_card]
    exact hP.2.1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCp, Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  simpa only [T, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hs <| Real.log_nonneg hC

end

/-! The aggregate conditioning map over all small groups. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance 10000] Classical.propDecidable

local instance (priority := 11000) boolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

theorem conditioning_pi_normSq_bound {I : Type*} [Fintype I] [DecidableEq I]
    {α β : I → Type*} [∀ i, Fintype <| β i]
    (s : ∀ i, Finset <| α i) (projection : ∀ i, α i → β i) (u : I → ℂ)
    (C : ℝ) (hC : ∀ i d, ‖u i‖ ^ 2 * ((s i |>.filter
      (projection i · = d)).card : ℝ) ≤ C) (f : (∀ i, α i) → ℂ) :
    (∑ d : ∀ i, β i,
      ‖(∏ i, u i) * ∑ a ∈ Fintype.piFinset s |>.filter
        fun a => (fun i => projection i <| a i) = d, f a‖ ^ 2) ≤
      C ^ Fintype.card I * ∑ a ∈ Fintype.piFinset s, ‖f a‖ ^ 2 := by
  have hfilter (d : ∀ i, β i)
      (dec : DecidablePred fun (a : ∀ i, α i) => (fun i => projection i <| a i) = d) :
      @Finset.filter _ (fun (a : ∀ i, α i) => (fun i => projection i <| a i) = d) dec (Fintype.piFinset s) =
        Fintype.piFinset (fun i => s i |>.filter (projection i · = d i)) := by
    ext a
    simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
  apply conditioning_normSq_bound (Fintype.piFinset s)
    (fun a i => projection i <| a i) fun _ => ∏ i, u i
  intro d
  rw [hfilter d]
  simp only [norm_prod, ← Finset.prod_pow, Fintype.card_piFinset, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _ : I, C := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        apply hC
    _ = _ := by simp

def smallArrayStates (P : PrimeGroups) (M : ℕ) (y : P.SmallResidues) :
    Finset <| SmallLabels P M :=
  Fintype.piFinset fun g => Finset.univ.filter
    fun a : Fin M → P.Prime g.val => Function.Injective a ∧ ∀ i, y g (a i) = 0

def smallArrayPrefix {P : PrimeGroups} (J ell : ℕ) (a : SmallLabels P <| J + ell) :
    SmallLabels P J := fun g j => a g <| Fin.castAdd ell j

variable (F : FixedData)

def smallArrayCoefficient (P : PrimeGroups) (J : ℕ) (y : P.SmallResidues) : ℂ :=
  ∏ g : P.SmallGroup, (normalizedSmallCoefficient F J (P.V g.val)
    ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)

theorem small_array_conditioning_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (J : ℕ) (y : P.SmallResidues),
      (∀ g : P.SmallGroup, F.vMin ≤ P.V g.val) →
      ∀ f : SmallLabels P (J + F.ell) → ℂ,
        (∑ d : SmallLabels P J,
          ‖smallArrayCoefficient F P J y *
            ∑ a ∈ smallArrayStates P (J + F.ell) y |>.filter
              (smallArrayPrefix J F.ell · = d), f a‖ ^ 2) ≤
          C ^ Fintype.card P.SmallGroup *
            ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := small_prefix_multiplier_uniform F
  refine ⟨C, hC, ?_⟩
  intro P J y hV f
  unfold smallArrayCoefficient smallArrayStates smallArrayPrefix
  refine conditioning_pi_normSq_bound
    (I := P.SmallGroup)
    (α := fun g => Fin (J + F.ell) → P.Prime g.val)
    (β := fun g => Fin J → P.Prime g.val)
    (fun g => Finset.univ.filter
      fun a : Fin (J + F.ell) → P.Prime g.val => Function.Injective a ∧ ∀ i, y g (a i) = 0)
    (fun _ a j => a <| Fin.castAdd F.ell j)
    (fun g => (normalizedSmallCoefficient F J (P.V g.val)
      ((Finset.univ.filter (y g · = 0)).card) : ℂ)) C ?_ f
  intro g d
  have hfilter (dec : DecidablePred fun a : Fin (J + F.ell) → P.Prime g.val =>
      (fun j => a <| Fin.castAdd F.ell j) = d) :
      @Finset.filter _ (fun a => (fun j => a <| Fin.castAdd F.ell j) = d) dec
        (Finset.univ.filter fun a => Function.Injective a ∧ ∀ i, y g (a i) = 0) =
          smallPrefixFibre J F.ell (y g) d := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smallPrefixFibre, funext_iff]
    tauto
  rw [hfilter]
  have hsq : ‖(normalizedSmallCoefficient F J (P.V g.val)
      ((Finset.univ.filter (y g · = 0)).card) : ℂ)‖ ^ 2 =
      P.V g.val ^ (-(F.ell : ℤ)) * F.q ^
        (((Finset.univ.filter (y g · = 0)).card : ℝ) -
          ((J + F.ell : ℕ) : ℝ)) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, normalizedSmallCoefficient]
    apply Real.sq_sqrt
    exact mul_nonneg (zpow_nonneg (F.vMin_pos.trans_le <| hV g).le _)
      <| Real.rpow_nonneg F.q_pos.le _
  rw [hsq]
  have hb := hbound P g.val J (y g) d <| hV g
  simp only [mul_assoc, mul_left_comm, mul_comm] at hb ⊢
  convert hb using 1
  congr 6
  ext p
  simp

theorem small_array_conditioning_log_gain :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ),
        (∑ d : SmallLabels P J,
          ‖smallArrayCoefficient F P J y *
            ∑ a ∈ smallArrayStates P (J + F.ell) y |>.filter
              (smallArrayPrefix J F.ell · = d), f a‖ ^ 2) ≤
          L x ^ Cs * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := small_array_conditioning_uniform F
  refine ⟨F.C₀ * Real.log (max 1 C), ?_⟩
  intro x P hP hL J y f
  have hV (g : P.SmallGroup) := hP.2.2.2.2.1 g.val |>.1
  have hg := small_group_gain F (max 1 C) (le_max_left _ _) x P hP hL
  exact hbound P J y hV f |>.trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hC.le (le_max_right _ _) _ |>.trans hg)
    <| Finset.sum_nonneg fun _ _ => sq_nonneg _

end

/-! The normalized small-conditioning coefficient has exactly the literal edge normalization. -/

section
open Erdos821.Blueprint.Graph Erdos821.S2Core

section
variable (F : FixedData)

theorem normalizedSmallCoefficient_factor (J : ℕ) (V : ℝ) (z : ℕ)
    (hV : 0 ≤ V) :
    normalizedSmallCoefficient F J V z =
      Real.sqrt (V ^ (-(F.ell : ℤ))) * F.q ^ (((z : ℝ) - ((J + F.ell : ℕ) : ℝ)) / 2) := by
  unfold normalizedSmallCoefficient
  rw [Real.sqrt_mul <| zpow_nonneg hV _]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul F.q_pos.le]
  congr 2
  ring

variable (P : PrimeGroups) (J : ℕ) (z : P.SmallGroup → ℕ) (y : P.SmallResidues)
  (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val)
include hV

theorem productSmallCoefficient_factor :
    (∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val) (z g)) =
      Real.sqrt (smallTargetFactor (P := P) F) *
        F.q ^ (((∑ g : P.SmallGroup, (z g : ℝ)) -
          ((J + F.ell : ℕ) : ℝ) * Fintype.card P.SmallGroup) / 2) := by
  simp only [normalizedSmallCoefficient_factor F J _ _ <| hV _]
  rw [Finset.prod_mul_distrib, ← Real.sqrt_prod Finset.univ
    fun g _ => zpow_nonneg (hV g) _, ← Real.rpow_sum_of_pos F.q_pos]
  have he : (∑ g : P.SmallGroup, ((z g : ℝ) - ((J + F.ell : ℕ) : ℝ)) / 2) =
      ((∑ g : P.SmallGroup, (z g : ℝ)) - ((J + F.ell : ℕ) : ℝ) *
        Fintype.card P.SmallGroup) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [he]
  rfl

theorem smallArrayCoefficient_factor :
    smallArrayCoefficient F P J y =
      (Real.sqrt <| smallTargetFactor (P := P) F : ℂ) * (smallDamping F J y : ℂ) := by
  have hcoef : smallArrayCoefficient F P J y =
      ((∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val)
        ((Finset.univ.filter (y g · = 0)).card) : ℝ) : ℂ) := by
    unfold smallArrayCoefficient
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro g _
    congr 3
    ext p
    simp
  rw [hcoef, productSmallCoefficient_factor F P J _ hV, Complex.ofReal_mul]
  congr 1
  congr 1
  unfold smallDamping smallOmega
  simp only [Nat.cast_sum, Nat.cast_add]

end

def smallMarkMass (P : PrimeGroups) (M : ℕ) : ℝ :=
  ∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))

variable (F : FixedData) (P : PrimeGroups) (J : ℕ)

def physicalSmallCoefficient (y : P.SmallResidues) : ℂ :=
  (Real.sqrt <| smallMarkMass P <| J + F.ell : ℂ) * smallArrayCoefficient F P J y

theorem physicalSmallCoefficient_joint
    (y z : P.SmallResidues) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    star (physicalSmallCoefficient F P J y) * physicalSmallCoefficient F P J z =
      (smallMarkMass P (J + F.ell) * smallTargetFactor (P := P) F *
        smallDamping F J y * smallDamping F J z : ℝ) := by
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg fun g _ => zpow_nonneg (hV g) _
  have ht : 0 ≤ smallTargetFactor (P := P) F :=
    Finset.prod_nonneg fun g _ => zpow_nonneg (hV g) _
  simp only [physicalSmallCoefficient, smallArrayCoefficient_factor F P J _ hV,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  grind

end

/-! Exact coordinates and mass factors for a clean edge. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

def stateCoordinates (P : PrimeGroups) (M : ℕ) :
    P.MemoryState M ≃ SmallLabels P M × P.BigLabels M × PendingState P where
  toFun s := (restrictSmall s.2.1, P.restrictBig s.2.1, s.1, s.2.2)
  invFun c := (c.2.2.1, joinLabels c.1 c.2.1, c.2.2.2)
  left_inv := by
    intro s
    have h := splitLabels P M |>.left_inv s.2.1
    change joinLabels (restrictSmall s.2.1) (P.restrictBig s.2.1) = s.2.1 at h
    change (s.1, joinLabels (restrictSmall s.2.1) <| P.restrictBig s.2.1, s.2.2) = s
    rw [h]
  right_inv := by
    intro c
    apply Prod.ext
    · funext g
      exact joinLabels_small c.1 c.2.1 g
    · apply Prod.ext
      · funext g
        exact joinLabels_big c.1 c.2.1 g
      · rfl

def cutoffStateCoordinates (P : PrimeGroups) (M B : ℕ) :
    {s : P.MemoryState M // P.memorySize s ≤ B} ≃
      SmallLabels P M × P.BigLabels M × CutPendingState P B where
  toFun s := (restrictSmall s.val.2.1, P.restrictBig s.val.2.1,
    ⟨(s.val.1, s.val.2.2), s.property⟩)
  invFun c := ⟨(c.2.2.val.1, joinLabels c.1 c.2.1, c.2.2.val.2), c.2.2.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact stateCoordinates P M |>.left_inv s.val
  right_inv := by
    intro c
    apply Prod.ext
    · funext g
      exact joinLabels_small c.1 c.2.1 g
    · apply Prod.ext
      · funext g
        exact joinLabels_big c.1 c.2.1 g
      · apply Subtype.ext
        rfl

theorem mem_smallArrayStates (M : ℕ) (y : P.SmallResidues) (a : SmallLabels P M) :
    a ∈ smallArrayStates P M y ↔
      ∀ g : P.SmallGroup, Function.Injective (a g) ∧ ∀ i, y g (a g i) = 0 := by
  simp only [smallArrayStates, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem smallPhysical_join {M : ℕ} (y : P.SmallResidues)
    (a : SmallLabels P M) (b : P.BigLabels M) :
    P.smallPhysical y (joinLabels a b) ↔ a ∈ smallArrayStates P M y := by
  rw [mem_smallArrayStates]
  unfold PrimeGroups.smallPhysical
  apply forall_congr'
  intro g
  exact iff_of_eq <| congrArg
    (fun f : Fin M → P.Prime g.val => Function.Injective f ∧ ∀ i, y g (f i) = 0)
    <| joinLabels_small a b g

def tiltedIdealMass (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) : ℝ :=
  ∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (a g i)

theorem memoryMass_coordinates (F : FixedData) (J n : ℕ)
    (a : SmallLabels P <| J + F.ell) (b : P.BigLabels <| J + F.ell) (u : PendingState P) :
    P.memoryMass F J n (u.1, joinLabels a b, u.2) =
      (if a ∈ smallArrayStates P (J + F.ell) u.1 then smallMarkMass P <| J + F.ell else 0) *
        tiltedIdealMass F n b * pendingMass F n u := by
  classical
  simp only [PrimeGroups.memoryMass, smallPhysical_join, joinLabels_big,
    smallMarkMass, tiltedIdealMass, pendingMass]
  split_ifs <;> ring

end

/-! The physical conditioning map, in the original small mark measure. -/

open Erdos821.Blueprint.Graph
attribute [local instance 10000] Classical.propDecidable

local instance (priority := 11000) physicalBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

theorem physicalSmallCoefficient_norm_sq (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (y : P.SmallResidues) (z : ℂ) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    ‖physicalSmallCoefficient F P J y * z‖ ^ 2 =
      smallMarkMass P (J + F.ell) * ‖smallArrayCoefficient F P J y * z‖ ^ 2 := by
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg fun g _ => zpow_nonneg (hV g) _
  rw [physicalSmallCoefficient, mul_assoc, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm]

theorem physical_conditioning_log_gain (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ),
        (∑ d : SmallLabels P J,
          ‖physicalSmallCoefficient F P J y *
            ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter
              (smallArrayPrefix J F.ell · = d), f a‖ ^ 2) ≤
          (L x) ^ Cs * (smallMarkMass P (J + F.ell) *
            ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2) := by
  obtain ⟨Cs, hbound⟩ := small_array_conditioning_log_gain F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J y f
  have hV (g : P.SmallGroup) :=
    (F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)).le
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg fun g _ => zpow_nonneg (hV g) _
  simp only [physicalSmallCoefficient_norm_sq F P J y _ hV]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (hbound x P hP hL J y f) hm
  linarith

end Erdos821.P3Clean
