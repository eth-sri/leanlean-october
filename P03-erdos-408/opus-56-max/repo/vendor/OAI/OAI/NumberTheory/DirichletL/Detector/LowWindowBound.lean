module

public import OAI.NumberTheory.DirichletL.Detector.LowCommonBound

public section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem original_ray_compensatedPhysicalProbe_low_loss
    (S) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hinj : Function.Injective ell)
    (hsum : ∑i,ell i≤1/6) (R : Set Id)
    (a b B loss : ℝ) (ha : 0<a) (hab : a≤b) (hloss : 0<loss)
    (W : Fin K→ℝ→ℂ) (hW : ∀i,Function.support (W i)⊆Set.Icc a b) (hWnorm : ∀i x,‖W i x‖≤B)
    (W0 W1) (a0 b0 a1 b1 B0 B1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hB0 : 0≤B0) (hB1 : 0≤B1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1)
    (hWB0 : ∀x,‖W0 x‖≤B0) (hWB1 : ∀x,‖W1 x‖≤B1) :
    ∀η,∃C,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
        (fun i=>canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z^ ell i))) W (fun i=>Z^ ell i)
        (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤C*Z^(3/16+loss) := by
  let D := max 1 B
  have hD : 0<D := by positivity
  have hDc : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
  let Wn := fun i x=>W i x/(D:ℂ)
  let ε := min (loss/512) (1/2)
  have he1 : ε<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heloss : 256*ε≤loss := by grind
  intro η
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop, ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z^ ell i))) Wn (fun i=>Z^ ell i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤C*Z^(3/16+256*ε) by
      have hε : 0<ε := (by positivity)
      have hW : ∀i,Function.support (Wn i)⊆Set.Icc a b := (by
            intro i x hx
            apply hW i
            intro hz
            exact hx (by grind))
      have hWnorm : ∀i x,‖Wn i x‖≤1 := (by
        intro i x
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
        exact (div_le_one hD).mpr ((hWnorm i x).trans (le_max_right _ _)))
      obtain ⟨C,hC,he⟩ := show ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧ ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→OAI.CanonicalQuadraticSieve.Supported P.val)→ (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→ (∀i P,P∈T i→a*Z^ ell i ≤(Ideal.absNorm P.val:ℝ) ∧ (Ideal.absNorm P.val:ℝ)≤b*Z^ ell i)→ ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (T i)) Wn (fun i=>Z^ ell i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤C*Z^(3/16+256*ε) by
          obtain ⟨V,hV,hbudget,hidentity⟩ := show ∃V : Finset (Fin K)→SchwartzMap ℝ ℂ, ∃hV : ∀A,HasCompactSupport (V A:ℝ→ℂ), (∀N : ℕ,∀s : ℝ,0<s→∃B : ℝ,0<B ∧ ∀A : Finset (Fin K),∀Z : ℝ,0<Z→ Summable (fun j : ℕ=>((2:ℝ)^j)^s*gaussianJointMoment (V A) (hV A) N ((2:ℝ)^j/Z)) ∧ ∑'j : ℕ,((2:ℝ)^j)^s*gaussianJointMoment (V A) (hV A) N ((2:ℝ)^j/Z) ≤B*Z^s) ∧ ∀η : HeckeFamily.Character,∀C : CalibrationData,∀W0 W1 : ℝ→ℂ, HasCompactSupport W0→HasCompactSupport W1→ ∀slotPrimes : Fin K→Finset O,(∀i a,a∈slotPrimes i→a≠0)→ ∀P : Fin K→ℝ,(∀i,0<P i)→∀X Y Z : ℝ,0<X→0<Y→0<Z→ compensatedPhysicalProbe η C W0 W1 slotPrimes Wn P X Y Z= ∑A∈(Finset.univ : Finset (Fin K)).powerset, ∑'j : ℕ,∫t : ℝ, (∑p : (i : Fin K)→{a : O // a∈slotPrimes i}, compensationSubsetWeight η Wn P (fun i=>(p i).val) A* compensationRowTest η C W0 W1 (fun i=>(p i).val) A X Y ((2:ℝ)^j) t* selectedSlotFactor Wn P (fun i=>(p i).val) A t)* gaussianJointDensity (V A) (hV A) ((2:ℝ)^j/(Z*∏i∈Finset.univ\A,P i)) t by
              choose V hV hsep hbound using fun A=>
                gaussian_selected_slot_family (fun i : SelectedSlot A=>Wn i.val)
                  (fun i : SelectedSlot A=>(fun _=>|Real.log a|+|Real.log b|) i.val) (fun i=>(fun _=>by positivity) i.val) (fun i=>(fun i=>low_window_log_support (Wn i) a b ha (hW i)) i.val)
              refine ⟨V,hV,?_,?_⟩
              · intro N s hs
                choose B hB hb using fun A=>gaussianJointMoment_summed (V A) (hV A) N s hs
                let B0 := ∑A∈Finset.univ.powerset,B A +1
                refine ⟨B0,by
                    have hh : 0≤∑A∈Finset.univ.powerset,B A :=
                      Finset.sum_nonneg (fun A _=>(hB A).le)
                    positivity,?_⟩
                intro A Z hZ
                obtain ⟨hsm,hbd⟩ := hb A Z hZ
                refine ⟨hsm,hbd.trans ?_⟩
                apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZ.le s)
                have hh := Finset.single_le_sum (fun A _=>(hB A).le) (show A∈(Finset.univ : Finset (Fin K)).powerset by simp)
                linarith
              · intro η C W0 W1 hW0 hW1 slotPrimes hp P hP X Y Z hX hY hZ
                rw [compensatedPhysicalProbe_eq_subsets]
                apply Finset.sum_congr rfl
                intro A hA
                exact compensation_subset_common A Wn (V A) (hV A) (hsep A) η C W0 W1 hW0 hW1 Finset.univ
                  (fun p : ((i : Fin K)→{a : O // a∈slotPrimes i})=>fun i=>(p i).val)
                  (fun p _ i=>hp i _ (p i).property) P hP X Y Z hX hY hZ
          choose C hC he using fun A : Finset (Fin K)=>low_all_gaussian_dyads η S hmax hS.bad ell hell hsum
            a b ε ha hε he1 (V A) (hV A) W0 W1 a0 b0 a1 b1 B0 B1 ha0 ha1 hab1 hB0 hB1
            hW0 hW1 hW0s hW1s hWB0 hWB1
          let C0 := ∑A∈(Finset.univ : Finset (Fin K)).powerset,C A +1
          refine ⟨C0,by
              have hn := Finset.sum_nonneg (fun A (_ : A∈(Finset.univ : Finset (Fin K)).powerset)=>(hC A).le)
              positivity,?_⟩
          filter_upwards [Filter.eventually_all.mpr he] with Z hZ
          have hz1 : 1<Z := (hZ ∅).1
          have hz : 0<Z := lt_trans zero_lt_one hz1
          refine ⟨hz1,?_⟩
          intro T hT hout hdis hnorm
          have hslots : ∀i n,n∈canonicalSlotSupport (T i)→n≠0 := fun i=>canonicalSlotSupport_nonzero _ (hT i)
          rw [hidentity η (calibrationForSet S hmax) W0 W1
            (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0)
            (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1)
            _ hslots (fun i=>Z^ ell i) (fun i=>by positivity)
            (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z (by positivity) (by positivity) hz]
          apply (norm_sum_le _ _).trans
          have hterm (A : Finset (Fin K)) :
              ‖∑'j : ℕ,lowCommonDyad η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (T i)) Wn
                (fun i=>Z^ ell i) A (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) ((2:ℝ)^j)
                (Z*∏i∈Finset.univ\A,Z^ ell i) (V A) (hV A)‖≤C A*Z^(3/16+256*ε) := by
            have hc : Z* ∏i∈Finset.univ\A,Z^ ell i =Z^(1+lowSelectedLength ell A) := by
              rw [show ∏i∈Finset.univ\A,Z^ ell i =Z^ lowSelectedLength ell A by rw [lowSelectedLength,Finset.sum_coe_sort,Real.rpow_sum_of_pos hz],Real.rpow_add hz,Real.rpow_one]
            rw [hc]
            exact ((hZ A).2 T hT hout hdis hnorm A Wn hWnorm).2
          apply (Finset.sum_le_sum (fun A (_ : A∈(Finset.univ : Finset (Fin K)).powerset)=>hterm A)).trans
          rw [←Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hz.le _)
      refine ⟨C,hC,?_⟩
      filter_upwards [he,ProbeRaySlots.power_pools_eventually_disjoint R S (fun _=>a) (fun _=>b) ell
        (fun _=>ha) (fun _=>hab) hinj] with Z hZ hd
      apply hZ.2 _ (fun i=>fun P hP => outside_prime_supported S hS.bad P ((OAI.SevenEighths.ProbeRaySlots.mem_pool R S a b (Z^ ell i) P).mp hP).2.2.2)
        (fun i P hP=>((ProbeRaySlots.mem_pool R S a b (Z^ ell i) P).mp hP).2.2.2)
        (fun i j hij=>hd i j hij)
      intro i P hP
      have hh := ProbeRaySlots.pool_norm_bounds R S ha.le hab (Real.rpow_pos_of_pos (lt_trans zero_lt_one hZ.1) _) P hP
      grind
  refine ⟨D^K*C,by positivity,?_⟩
  filter_upwards [hbound,Filter.eventually_ge_atTop 1] with Z hb hZ
  have heq := show compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z^ ell i))) (fun i x=>(D:ℂ)*Wn i x) (fun i=>Z^ ell i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z= (D:ℂ)^K*compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z^ ell i))) Wn (fun i=>Z^ ell i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z by
      unfold compensatedPhysicalProbe
      simp_rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]
      exact (Finset.mul_sum ..).symm
  rw [show (fun i x=>(D:ℂ)*Wn i x)=W by grind] at heq
  rw [heq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
  calc
    _≤_ := mul_le_mul_of_nonneg_left hb (by positivity)
    _≤D^K*(C*Z^(3/16+loss)) := by gcongr
    _=_ := by ring
