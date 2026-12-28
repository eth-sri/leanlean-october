module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPaidAdmission

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedPaidReserve

open HeckeFamily CenteredMomentFirstAmplifiedPaidAdmission CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentFirstPhysicalSource CenteredMomentSecondRadicalBudget CenteredMomentFirstSecondActiveErrorGates CenteredMomentFirstAnnularInput

variable (N : ℕ) (lower upper cost0 a0 : ℝ)

def fixedNumerator :=
  N *|Real.log (min 1 lower)|+ N *|Real.log (max 1 upper)|+
    |Real.log fixedPresentationCost|+|Real.log cost0|+
    |Real.log (4/(fixedFactor *a0^2))|

lemma fixedNumerator_nonneg:
    0≤fixedNumerator N lower upper cost0 a0 := by unfold fixedNumerator;positivity

variable (theta : ℝ) (hlower : 0<lower) (hcost0 : 0<cost0) (ha0 : 0<a0) (htheta : 0<theta)
include hlower hcost0 ha0 htheta

theorem eventually_source_reserve:
    ∃Z0:ℝ,1<Z0 ∧ ∀Z:ℝ,Z0≤Z→
      ∀{ι α:Type*}[Fintype ι][Fintype α],∀(s:Input ι)(input:Input α),
      Fintype.card ι≤N→Fintype.card α≤N→lower≤s.lower→input.upper≤upper→
      ∀(C D:Ideal O),C≠0→D≠0→∀delta reserve cost a:ℝ,
      0≤delta→0≤reserve→cost0≤cost→a0≤a→
      sourceReserve s input C D Z delta reserve cost a≤delta+reserve+theta := by
  let L:=fixedNumerator N lower upper cost0 a0
  have hL:0≤L:=fixedNumerator_nonneg _ _ _ _ _
  let Z0:=Real.exp (1+L/theta)
  have hZ0:1<Z0:=Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨Z0,hZ0,?_⟩
  intro Z hZZ ι α _ _ s input hn hnc hl hu C D hC hD delta reserve cost a hd hr hc ha
  have hZ:1<Z:=hZ0.trans_le hZZ
  have hlog:=Real.log_le_log (Real.exp_pos _) hZZ
  rw [Real.log_exp] at hlog
  have hsmall:L/Real.log Z≤theta:=by
    apply (div_le_iff₀ (Real.log_pos hZ)).mpr
    have hh: L/theta *theta≤ Real.log Z *theta:=
      by nlinarith
    rw [div_mul_cancel₀ _ htheta.ne'] at hh
    linarith
  exact (show sourceReserve s input C D Z delta reserve cost a≤ delta+reserve+fixedNumerator N lower upper cost0 a0/Real.log Z by
      have hz:=Real.log_pos hZ
      have hN:(0:ℝ)≤N:=Nat.cast_nonneg _
      have hlow: - Fintype.card ι *Real.logb Z (min 1 s.lower)≤N* -Real.logb Z (min 1 lower) :=by
        have hh:=mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hZ (lt_min zero_lt_one hlower) (min_le_min_left 1 hl)) (Nat.cast_nonneg (Fintype.card ι))
        have hh':=mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ)≤N by exact_mod_cast hn) (show 0≤-Real.logb Z (min 1 lower) by
            have hh:=Real.logb_le_logb_of_le hZ (lt_min zero_lt_one hlower) (min_le_left 1 lower)
            rw [Real.logb_one] at hh
            linarith)
        nlinarith
      have hupp: Fintype.card α *Real.logb Z (max 1 input.upper)≤N*Real.logb Z (max 1 upper):=
        (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hZ (lt_of_lt_of_le zero_lt_one (le_max_left 1 input.upper))
              (max_le_max_left 1 hu)) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hnc) (Real.logb_nonneg hZ (le_max_left _ _)))
      have hcost:=Real.logb_le_logb_of_le hZ hcost0 hc
      have hf:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
      have ha':0<a:=ha0.trans_le ha
      have harg:=Real.logb_le_logb_of_le hZ (by positivity) (show 4/((fixedFactor:ℝ)*a^2)≤4/((fixedFactor:ℝ)*a0^2) by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr)
      have hcommon:0≤min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm):=
        le_min (Real.logb_nonneg hZ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hC))) (Real.logb_nonneg hZ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hD)))
      have habs:
          N* -Real.logb Z (min 1 lower) +N*Real.logb Z (max 1 upper)-
            Real.logb Z fixedPresentationCost-Real.logb Z cost0+
            Real.logb Z (4/(fixedFactor*a0^2))≤fixedNumerator N lower upper cost0 a0/Real.log Z:=by
        simp only [Real.logb]
        rw [show N* -(Real.log (min 1 lower)/Real.log Z) +
          N*(Real.log (max 1 upper)/Real.log Z)-Real.log fixedPresentationCost/Real.log Z-
          Real.log cost0/Real.log Z+Real.log (4/(fixedFactor*a0^2))/Real.log Z=
          (N* -Real.log (min 1 lower) +N*Real.log (max 1 upper)-
            Real.log fixedPresentationCost-Real.log cost0+Real.log (4/(fixedFactor*a0^2)))/Real.log Z by ring]
        apply (div_le_div_iff_of_pos_right hz).mpr
        have h1:=mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (min 1 lower))) hN
        have h2:=mul_le_mul_of_nonneg_left (le_abs_self (Real.log (max 1 upper))) hN
        unfold fixedNumerator
        grind
      unfold sourceReserve
      apply max_le
      · linarith
      · exact add_nonneg (add_nonneg hd hr) (div_nonneg (fixedNumerator_nonneg _ _ _ _ _) hz.le)).trans (by linarith)

theorem eventually_actual_amplified_reserves:
    ∃Z0:ℝ,1<Z0 ∧ ∀Z:ℝ,Z0≤Z→
      ∀{ι:Type*}[Fintype ι],∀s:Input ι,
      Fintype.card ι≤N→lower≤s.lower→s.upper≤upper→
      ∀(C D R:Ideal O),C≠0→D≠0→∀B:actualAllocations s.pools C,
      ∀(τ:Character)(t delta reserve cost a:ℝ),
      0≤delta→0≤reserve→cost0≤cost→a0≤a→
      sourceReserve s (child s C R B τ t) C D Z delta reserve cost a≤delta+reserve+theta ∧
      ∀(Q:Ideal O)(k:ℕ)
        (Bp:actualAllocations (activeInput (child s C R B τ t)).pools (Q^k))
        (υ:Character)(v:ℝ),
        sourceReserve s (errorInput s C R B τ t Q k Bp υ v) C D Z delta reserve cost a≤
          delta+reserve+theta := by
  obtain ⟨Z0,hZ0,hbound⟩:=eventually_source_reserve N lower upper cost0 a0 theta
    hlower hcost0 ha0 htheta
  refine ⟨Z0,hZ0,?_⟩
  intro Z hZZ ι _ s hn hl hu C D R hC hD B τ t delta reserve cost a hd hr hc ha
  have hchild := (live_card_le B.val).trans hn
  refine ⟨hbound Z hZZ s _ hn hchild hl hu C D hC hD
    delta reserve cost a hd hr hc ha,?_⟩
  intro Q k Bp υ v
  exact hbound Z hZZ s _ hn ((live_card_le Bp.val).trans hchild) hl hu C D hC hD
    delta reserve cost a hd hr hc ha
