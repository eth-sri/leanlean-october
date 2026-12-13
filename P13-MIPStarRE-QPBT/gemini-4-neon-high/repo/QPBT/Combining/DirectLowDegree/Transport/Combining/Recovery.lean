module

public import QPBT.Combining.DirectLowDegree.Transport.Combining.Parameters

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries

noncomputable section

def combiningLinearForm {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin k → K) :
    MvPolynomial (Fin k) K :=
  ∑ r : Fin k, MvPolynomial.C (c r) * MvPolynomial.X r

private lemma combiningLinearForm_eval {K : Type*} [CommSemiring K] {k : ℕ} (c α : Fin k → K) :
    MvPolynomial.eval α (combiningLinearForm c) = ∑ r : Fin k, c r * α r := by
  simp [combiningLinearForm]

private lemma combiningLinearForm_totalDegree_le_one {K : Type*} [CommSemiring K] [Nontrivial K]
    {k : ℕ} (c : Fin k → K) : (combiningLinearForm c).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun r _ =>
    (MvPolynomial.totalDegree_mul _ _).trans <| by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private lemma combiningLinearForm_injective {K : Type*} [CommSemiring K] {k : ℕ} :
    Function.Injective (combiningLinearForm (K := K) (k := k)) := by
  classical
  intro c c' h; funext r
  have hcoeff : ∀ f : Fin k → K, (combiningLinearForm f).coeff (Finsupp.single r 1) = f r := fun f => by
    rw [combiningLinearForm, MvPolynomial.coeff_sum, Finset.sum_eq_single r]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro s _ hs
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_neg (fun he => hs (Finsupp.single_left_injective one_ne_zero he)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ r) h
  rw [← hcoeff c, h, hcoeff c']

private lemma polynomialAgreement_avg_eq {m : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (g h : MvPolynomial (Fin m) K) :
    avgOver (uniformDistribution (Fin m → K))
        (fun u => if MvPolynomial.eval u g = MvPolynomial.eval u h then (1 : Error) else 0) =
      (polynomialAgreementProbability m K g h : Error) := by
  classical
  simp only [avgOver, uniformDistribution, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, polynomialAgreementProbability, div_eq_mul_inv]
  push_cast; simp

def combinedRestrict {K : Type*} [CommSemiring K] {m k : ℕ}
    (p : MvPolynomial (Fin (m + k)) K) (u : Fin m → K) : MvPolynomial (Fin k) K :=
  MvPolynomial.aeval (fun i => Sum.elim (fun j => MvPolynomial.C (u j)) MvPolynomial.X (finSumFinEquiv.symm i)) p

private lemma eval_combinedRestrict {K : Type*} [CommSemiring K] {m k : ℕ}
    (p : MvPolynomial (Fin (m + k)) K) (u : Fin m → K) (α : Fin k → K) :
    MvPolynomial.eval α (combinedRestrict p u) = MvPolynomial.eval (combinedPoint u α) p := by
  have hcomp : (MvPolynomial.aeval (R := K) α).comp
      (MvPolynomial.aeval (fun i => Sum.elim (fun j => MvPolynomial.C (u j)) MvPolynomial.X (finSumFinEquiv.symm i))) =
      MvPolynomial.aeval (combinedPoint u α) := by
    apply MvPolynomial.algHom_ext; intro i
    rcases hi : finSumFinEquiv.symm i with j | r <;> simp [combinedPoint, hi]
  exact AlgHom.congr_fun hcomp p

private def combinedCoefAlgHom (K : Type*) [CommSemiring K] (m k : ℕ) :
    MvPolynomial (Fin (m + k)) K →ₐ[K] MvPolynomial (Fin k) (MvPolynomial (Fin m) K) :=
  MvPolynomial.aeval fun i =>
    Sum.elim (fun j => MvPolynomial.C (MvPolynomial.X j)) MvPolynomial.X (finSumFinEquiv.symm i)

private lemma combinedCoefAlgHom_monomial {K : Type*} [CommSemiring K] {m k : ℕ}
    (s : Fin (m + k) →₀ ℕ) (a : K) :
    combinedCoefAlgHom K m k (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (Finsupp.comapDomain (combinedCoefficientVar m k) s (combinedCoefficientVar_injective m k).injOn)
        (MvPolynomial.monomial (Finsupp.comapDomain (combinedPointVar m k) s (combinedPointVar_injective m k).injOn) a) := by
  classical
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    MvPolynomial.monomial_eq (s := Finsupp.comapDomain _ s _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    MvPolynomial.monomial_eq (s := Finsupp.comapDomain _ s _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_mul, map_prod, map_mul, map_prod]
  have hC : combinedCoefAlgHom K m k (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
    simp [combinedCoefAlgHom, MvPolynomial.algebraMap_eq]
  rw [hC, ← Fintype.prod_equiv finSumFinEquiv (fun x => combinedCoefAlgHom K m k (MvPolynomial.X (finSumFinEquiv x) ^ s (finSumFinEquiv x))) _ (fun _ => rfl),
    Fintype.prod_sum_type]
  simp [combinedCoefAlgHom, combinedPointVar, combinedCoefficientVar, mul_assoc]

private lemma combinedCoefAlgHom_injective {K : Type*} [CommSemiring K] {m k : ℕ} :
    Function.Injective (combinedCoefAlgHom K m k) := by
  let inv : MvPolynomial (Fin k) (MvPolynomial (Fin m) K) →+* MvPolynomial (Fin (m + k)) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename (combinedPointVar m k)).toRingHom
      (fun r => MvPolynomial.X (combinedCoefficientVar m k r))
  refine Function.LeftInverse.injective (g := inv) fun p => ?_
  have h : inv.comp ((combinedCoefAlgHom K m k : MvPolynomial (Fin (m + k)) K →ₐ[K] _).toRingHom) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [inv, combinedCoefAlgHom, MvPolynomial.algebraMap_eq]
    · intro i; rcases hi : finSumFinEquiv.symm i with j | r
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          combinedCoefAlgHom, MvPolynomial.aeval_X, hi, Sum.elim_inl, inv, MvPolynomial.eval₂Hom_C,
          MvPolynomial.rename_X, RingHom.id_apply]
        rw [combinedPointVar, ← hi, Equiv.apply_symm_apply]
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          combinedCoefAlgHom, MvPolynomial.aeval_X, hi, Sum.elim_inr, inv, MvPolynomial.eval₂Hom_X',
          RingHom.id_apply]
        rw [combinedCoefficientVar, ← hi, Equiv.apply_symm_apply]
  exact RingHom.congr_fun h p

private def combinedCoef {K : Type*} [CommSemiring K] {m k : ℕ}
    (p : MvPolynomial (Fin (m + k)) K) (μ : Fin k →₀ ℕ) : MvPolynomial (Fin m) K :=
  (combinedCoefAlgHom K m k p).coeff μ

private lemma eval_combinedCoef {K : Type*} [CommSemiring K] {m k : ℕ}
    (p : MvPolynomial (Fin (m + k)) K) (u : Fin m → K) (μ : Fin k →₀ ℕ) :
    MvPolynomial.eval u (combinedCoef p μ) = (combinedRestrict p u).coeff μ := by
  have h : (MvPolynomial.mapAlgHom (MvPolynomial.aeval u)).comp (combinedCoefAlgHom K m k) =
      MvPolynomial.aeval (fun i => Sum.elim (fun j => MvPolynomial.C (u j)) MvPolynomial.X (finSumFinEquiv.symm i)) := by
    apply MvPolynomial.algHom_ext; intro i
    rcases hi : finSumFinEquiv.symm i with j | r <;> simp [combinedCoefAlgHom, hi]
  have hp := AlgHom.congr_fun h p
  simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply] at hp
  rw [combinedRestrict, ← hp, combinedCoef, MvPolynomial.coeff_map]; rfl

private lemma eq_sum_monomial_single {B : Type*} [CommSemiring B] {k : ℕ}
    (q : MvPolynomial (Fin k) B)
    (h : ∀ μ : Fin k →₀ ℕ, (∀ r : Fin k, μ ≠ Finsupp.single r 1) → q.coeff μ = 0) :
    q = ∑ r : Fin k, MvPolynomial.monomial (Finsupp.single r 1) (q.coeff (Finsupp.single r 1)) := by
  classical
  have hsub : q.support ⊆ Finset.image (fun r : Fin k => Finsupp.single r 1) Finset.univ := fun μ hμ => by
    by_contra hcon
    exact MvPolynomial.mem_support_iff.mp hμ (h μ fun r hr => hcon (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩))
  conv_lhs => rw [q.as_sum]
  rw [Finset.sum_subset hsub (fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero]),
    Finset.sum_image (fun r _ r' _ h => Finsupp.single_left_injective one_ne_zero h)]

private lemma combinedCoefAlgHom_combinePolyTuple {K : Type*} [CommSemiring K] {m k : ℕ}
    (g : Fin k → MvPolynomial (Fin m) K) :
    combinedCoefAlgHom K m k (combinePolyTuple g) =
      ∑ r : Fin k, MvPolynomial.monomial (Finsupp.single r 1) (g r) := by
  have hren : ∀ h : MvPolynomial (Fin m) K,
      combinedCoefAlgHom K m k (MvPolynomial.rename (combinedPointVar m k) h) = MvPolynomial.C h := by
    intro h; induction h using MvPolynomial.induction_on with
    | C a => simp [combinedCoefAlgHom, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.rename_X, map_mul]
      simp [combinedCoefAlgHom, combinedPointVar]
  rw [combinePolyTuple, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, hren, mul_comm]
  simp [combinedCoefAlgHom, combinedCoefficientVar, MvPolynomial.C_mul_X_eq_monomial]

private lemma combinedCoef_eq_sum {K : Type*} [CommSemiring K] {m k : ℕ}
    (p : MvPolynomial (Fin (m + k)) K) (μ : Fin k →₀ ℕ) :
    combinedCoef p μ = ∑ s ∈ p.support,
      if Finsupp.comapDomain (combinedCoefficientVar m k) s (combinedCoefficientVar_injective m k).injOn = μ
      then MvPolynomial.monomial (Finsupp.comapDomain (combinedPointVar m k) s (combinedPointVar_injective m k).injOn) (p.coeff s)
      else 0 := by
  classical
  rw [combinedCoef]; conv_lhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [combinedCoefAlgHom_monomial, MvPolynomial.coeff_monomial]

private lemma degreeOf_combinedCoef_le {K : Type*} [CommSemiring K] {m k d : ℕ}
    {p : MvPolynomial (Fin (m + k)) K} (hp : ∀ i, p.degreeOf i ≤ d)
    (μ : Fin k →₀ ℕ) (j : Fin m) : (combinedCoef p μ).degreeOf j ≤ d := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro ν hν
  rw [combinedCoef_eq_sum] at hν
  obtain ⟨s, hs, hνs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  split_ifs at hνs
  · have hνeq : ν = Finsupp.comapDomain (combinedPointVar m k) s (combinedPointVar_injective m k).injOn := by
      simpa using MvPolynomial.support_monomial_subset hνs
    subst hνeq
    exact MvPolynomial.degreeOf_le_iff.mp (hp (combinedPointVar m k j)) s hs
  · simp at hνs

open scoped Classical in
def directCombinedRecoveryLocalBound (D : DirectLdParams)
    (p : PolyIndex D.combined.m (DirectScalarQ D) D.d) (u : Fin D.m → DirectScalarQ D) : Error :=
  if IsDirectCombined D p then (1 : Error) / D.q
  else (if ∃ c : Fin D.k → DirectScalarQ D, combinedRestrict p.1 u = combiningLinearForm c then (1 : Error) else 0) +
    ((D.k * D.d : ℕ) : Error) / D.q

open scoped Classical in
theorem directCombinedRecoveryEvent_avg_le (D : DirectLdParams)
    (p : PolyIndex D.combined.m (DirectScalarQ D) D.d)
    (u : Fin D.m → DirectScalarQ D) (b : Fin D.k → DirectScalarQ D) :
    avgOver (uniformDistribution (Fin D.k → DirectScalarQ D)) (fun α =>
        if evalDirectPolyTupleAt u (directTupleOfCombined D p) ≠ b ∧
            MvPolynomial.eval (combinedPoint u α) p.1 = ∑ r : Fin D.k, α r * b r
        then (1 : Error) else 0) ≤
      directCombinedRecoveryLocalBound D p u := by
  classical
  have hq : (0 : ℝ) < D.q := by exact_mod_cast (card_directScalarQ D ▸ Fintype.card_pos (α := DirectScalarQ D))
  have hcomm : ∀ c α : Fin D.k → DirectScalarQ D, ∑ r, α r * c r = ∑ r, c r * α r :=
    fun c α => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [directCombinedRecoveryLocalBound]
  by_cases hc : IsDirectCombined D p
  · rw [if_pos hc]; obtain ⟨g, rfl⟩ := hc
    rw [directTupleOfCombined_directCombinedPolynomial]
    by_cases hub : evalDirectPolyTupleAt u g = b
    · rw [avgOver_congr _ _ _ (fun α => if_neg fun h => h.1 hub), avgOver_zero]; positivity
    · refine (avgOver_mono _ _ (fun α => if MvPolynomial.eval α (combiningLinearForm (evalDirectPolyTupleAt u g)) =
          MvPolynomial.eval α (combiningLinearForm b) then (1 : Error) else 0) fun α => ?_).trans ?_
      · rw [combiningLinearForm_eval, combiningLinearForm_eval, ← hcomm (evalDirectPolyTupleAt u g), ← hcomm b]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (directCombinedPolynomial_eval D g u α ▸ h1.2) h2
        · exact zero_le_one
        · exact le_rfl
      · rw [polynomialAgreement_avg_eq]
        have hsz : polynomialAgreementProbability D.k (DirectScalarQ D)
            (combiningLinearForm (evalDirectPolyTupleAt u g)) (combiningLinearForm b) ≤
            1 / Fintype.card (DirectScalarQ D) := by
          simpa using schwartzZippel_totalDegree (d := 1)
            (fun h => hub (combiningLinearForm_injective h))
            (combiningLinearForm_totalDegree_le_one _) (combiningLinearForm_totalDegree_le_one _)
        refine (show (_ : Error) ≤ ((1 / Fintype.card (DirectScalarQ D) : ℚ≥0) : Error) from
          by exact_mod_cast hsz).trans (by simp [card_directScalarQ])
  · rw [if_neg hc]
    by_cases hu : ∃ c : Fin D.k → DirectScalarQ D, combinedRestrict p.1 u = combiningLinearForm c
    · rw [if_pos hu]
      refine (avgOver_mono _ _ (fun _ => (1 : Error)) fun α => by split_ifs <;> norm_num).trans ?_
      rw [avgOver_uniform_const]; have : (0 : Error) ≤ ((D.k * D.d : ℕ) : Error) / D.q := by positivity
      linarith
    · rw [if_neg hu, zero_add]; push Not at hu
      refine (avgOver_mono _ _ (fun α => if MvPolynomial.eval α (combinedRestrict p.1 u) =
          MvPolynomial.eval α (combiningLinearForm b) then (1 : Error) else 0) fun α => ?_).trans ?_
      · rw [eval_combinedRestrict, combiningLinearForm_eval, ← hcomm b]
        split_ifs with h1 h2; exacts [le_rfl, absurd h1.2 h2, zero_le_one, le_rfl]
      · rw [polynomialAgreement_avg_eq]
        have hdeg : (combinedRestrict p.1 u).totalDegree ≤ D.k * D.d :=
          totalDegree_le_mul_of_degreeOf_le fun r => by
            rw [MvPolynomial.degreeOf_le_iff]; intro μ hμ
            have hne : combinedCoef p.1 μ ≠ 0 := fun h0 =>
              MvPolynomial.mem_support_iff.mp hμ (by rw [← eval_combinedCoef, h0, map_zero])
            have ⟨s, hs, hμs⟩ : ∃ s ∈ p.1.support,
                Finsupp.comapDomain (combinedCoefficientVar D.m D.k) s (combinedCoefficientVar_injective D.m D.k).injOn = μ := by
              by_contra hcon; push Not at hcon
              exact hne (by rw [combinedCoef_eq_sum]; exact Finset.sum_eq_zero fun s hs => if_neg (hcon s hs))
            rw [← hμs]
            exact MvPolynomial.degreeOf_le_iff.mp (degreeOf_le_of_mem_polyFunc p.2 (combinedCoefficientVar D.m D.k r)) s hs
        have hlin : (combiningLinearForm b).totalDegree ≤ D.k * D.d :=
          (combiningLinearForm_totalDegree_le_one b).trans (by simpa using Nat.mul_le_mul D.hk D.hd)
        have hsz : (polynomialAgreementProbability D.k (DirectScalarQ D)
            (combinedRestrict p.1 u) (combiningLinearForm b) : Error) ≤
            ((((D.k * D.d : ℕ) : ℚ≥0) / Fintype.card (DirectScalarQ D) : ℚ≥0) : Error) := by
          exact_mod_cast schwartzZippel_totalDegree (hu b) hdeg hlin
        simpa [card_directScalarQ] using hsz

open scoped Classical in
theorem directCombinedRecoveryLocalBound_avg_le (D : DirectLdParams)
    (p : PolyIndex D.combined.m (DirectScalarQ D) D.d) :
    avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) (directCombinedRecoveryLocalBound D p) ≤
      ((D.combined.m * D.d : ℕ) : Error) / D.q := by
  classical
  have hq : (0 : ℝ) < D.q := by exact_mod_cast (card_directScalarQ D ▸ Fintype.card_pos (α := DirectScalarQ D))
  by_cases hc : IsDirectCombined D p
  · rw [avgOver_congr _ _ (fun _ => (1 : Error) / D.q)
      (fun _ => by rw [directCombinedRecoveryLocalBound, if_pos hc]), avgOver_uniform_const]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by simpa using Nat.mul_le_mul D.combined.hm D.combined.hd : 1 ≤ D.combined.m * D.d)) hq.le
  · obtain ⟨μ, hμ, hne⟩ : ∃ μ : Fin D.k →₀ ℕ, (∀ r : Fin D.k, μ ≠ Finsupp.single r 1) ∧ combinedCoef p.1 μ ≠ 0 := by
      by_contra hcon; push Not at hcon
      have hp : p.1 = combinePolyTuple (fun r => combinedCoef p.1 (Finsupp.single r 1)) :=
        combinedCoefAlgHom_injective (by rw [combinedCoefAlgHom_combinePolyTuple]; exact eq_sum_monomial_single _ hcon)
      exact hc ⟨fun r => ⟨combinedCoef p.1 (Finsupp.single r 1),
        mem_polyFunc_of_degreeOf_le (degreeOf_combinedCoef_le (degreeOf_le_of_mem_polyFunc p.2) _)⟩,
        Subtype.ext hp.symm⟩
    have hlin : avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u => if ∃ c : Fin D.k → DirectScalarQ D, combinedRestrict p.1 u = combiningLinearForm c
          then (1 : Error) else 0) ≤ ((D.m * D.d : ℕ) : Error) / D.q := by
      refine (avgOver_mono _ _ (fun u => if MvPolynomial.eval u (combinedCoef p.1 μ) = MvPolynomial.eval u 0
          then (1 : Error) else 0) fun u => ?_).trans ?_
      · split_ifs with hu h0
        · exact le_rfl
        · obtain ⟨c, hc'⟩ := hu
          exfalso; apply h0; rw [map_zero, eval_combinedCoef, hc']
          rw [combiningLinearForm, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            if_neg (fun he => hμ r he.symm), mul_zero]
        · exact zero_le_one
        · exact le_rfl
      · rw [polynomialAgreement_avg_eq]
        have hdeg : (combinedCoef p.1 μ).totalDegree ≤ D.m * D.d :=
          totalDegree_le_mul_of_degreeOf_le (degreeOf_combinedCoef_le (degreeOf_le_of_mem_polyFunc p.2) μ)
        have hsz : (polynomialAgreementProbability D.m (DirectScalarQ D) (combinedCoef p.1 μ) 0 : Error) ≤
            ((((D.m * D.d : ℕ) : ℚ≥0) / Fintype.card (DirectScalarQ D) : ℚ≥0) : Error) := by
          exact_mod_cast schwartzZippel_totalDegree hne hdeg (by simp)
        simpa [card_directScalarQ] using hsz
    rw [avgOver_congr _ _ _ (fun u => by rw [directCombinedRecoveryLocalBound, if_neg hc]),
      avgOver_add, avgOver_uniform_const]
    have hsplit : ((D.combined.m * D.d : ℕ) : Error) / D.q =
        ((D.m * D.d : ℕ) : Error) / D.q + ((D.k * D.d : ℕ) : Error) / D.q := by
      rw [show D.combined.m * D.d = D.m * D.d + D.k * D.d by simp [DirectLdParams.combined_m, Nat.add_mul]]
      push_cast; ring
    linarith

end

end MIPStarRE.QPBT
