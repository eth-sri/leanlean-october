module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongAggregate

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve SecondPassArithmetic

local notation "O"=>ActualEisensteinCubic.O

theorem actual_complete_finite_split (K)(L eps)(hL:0≤L)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀{σ:Type*}[DecidableEq σ]
      (S:Finset (Ideal O))(D:ℕ)(hbad:fixedBadPrimes⊆S)(_hSp:∀P∈S,Prime P)
      (labels:Finset (Ideal O))(_hlabels:∀I∈labels,I≠0)
      (Ψ:O→*ℂ)(m:O)(slots:Finset σ)
      (lists:σ→Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)))
      (a:σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
      (W:ℝ→ℂ)(_hWc:HasCompactSupport W)(b Z N V R H₀:ℝ),
      1≤Z → 0<R → V≤L → (∀I∈labels, I.absNorm ≤Z^V) →
      (∀t,W t≠0 → t≤b) → b*Z^N≤D →
      Z^(-(N+V))* ∑I∈labels,secondLabelWeight K I*∑z∈nonzeroChildFrequencyBall 1 R,
        ‖outsideCanonicalMarkedRow S D hbad Ψ m (idealGenerator I) z slots lists a W (Z^N)‖^2 ≤
      2*(Z^(-V)* ∑I∈labels,secondLabelWeight K I*∑z∈nonzeroChildFrequencyBall 1 R,
        ‖markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) z)
          W (Z^N) H₀ (indexedIdealMark (fun i:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)=>i.val)
            slots lists a)‖^2)+
      2*C*Z^(-V+eps)*(cubeLogRange b (Z^N)).card*∑j∈cubeLogRange b (Z^N),
        rowFamilyEnergy labels (fun I z=>markedReopenedCubeBin S D
          (progressingCubes S D H₀ (activeCubeLogBin S D b (Z^N) j))
          Ψ m (idealGenerator I) z W (Z^N) H₀ slots lists a) R := by
  obtain ⟨C,hC,hweight⟩:=show ∃C:ℝ,0<C ∧ ∀(Z V:ℝ),1≤Z→V≤L→∀I:Ideal O,I≠0→ (I.absNorm:ℝ)≤Z^V→secondLabelWeight K I≤C*Z^eps by
      let delta:=eps/(L+1)
      obtain ⟨C,hC,hh⟩:=ideal_divisor_power_small (9+4*K) delta (by positivity)
      refine ⟨C,hC,?_⟩
      intro Z V hZ hV I hI hnorm
      have hbudget:L*delta≤eps := by
        have he:(L+1)*delta=eps:=by grind
        nlinarith
      calc
        _≤_:=hh I hI
        _≤C*(Z^L)^delta:=by
          gcongr
          exact hnorm.trans (Real.rpow_le_rpow_of_exponent_le hZ hV)
        _=C*Z^(L*delta):=by rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le]
        _≤_:=by gcongr
  refine ⟨C,hC,?_⟩
  intro σ _ S D hbad hSp labels hlabels Ψ m slots lists a W hWc b Z N V R H₀ hZ hR hV hnorm hW hD
  have hz:0<Z:=zero_lt_one.trans_le hZ
  let bins:=cubeLogRange b (Z^N)
  let short:=fun I z=>markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) z)
    W (Z^N) H₀ (indexedIdealMark (fun i:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)=>i.val) slots lists a)
  let long:=fun j I z=>markedReopenedCubeBin S D
    (progressingCubes S D H₀ (activeCubeLogBin S D b (Z^N) j))
    Ψ m (idealGenerator I) z W (Z^N) H₀ slots lists a
  let ball:=nonzeroChildFrequencyBall 1 R
  have hpoint (I:Ideal O)(z:O):
      ‖outsideCanonicalMarkedRow S D hbad Ψ m (idealGenerator I) z slots lists a W (Z^N)‖^2≤
      2*Z^N*(‖short I z‖^2+bins.card*∑j∈bins,‖long j I z‖^2) := by
    have hh:=original_marked_binned_energy S D Ψ m (idealGenerator I) z W b (Z^N) H₀ slots lists a
      hbad hSp hWc (Real.rpow_pos_of_pos hz _) hW hD
    convert hh using 1
    congr 2
    apply congrArg (fun x:ℝ=>(bins.card:ℝ)*x)
    apply Finset.sum_congr rfl
    intro j hj
    rw [show markedReopenedCubeBin S D (activeCubeLogBin S D b (Z^N) j) Ψ m (idealGenerator I) z W (Z^N) H₀ slots lists a= markedReopenedCubeBin S D (progressingCubes S D H₀ (activeCubeLogBin S D b (Z^N) j)) Ψ m (idealGenerator I) z W (Z^N) H₀ slots lists a by
        unfold markedReopenedCubeBin progressingCubes
        dsimp only
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v hv hn
        have hz:OAI.CompletedGauss.largeCubeCoefficient H₀ (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)=0 := by
          by_contra hh
          exact hn (Finset.mem_filter.mpr ⟨hv,(OAI.CompletedGauss.largeCubeCoefficient_support H₀ _ hh).2⟩)
        grind]
  have hlong (j:ℕ):
      ∑I∈labels,secondLabelWeight K I*∑z∈ball,‖long j I z‖^2 ≤
      C*Z^eps*rowFamilyEnergy labels (long j) R := by
    rw [rowFamilyEnergy,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I hI
    exact (mul_le_mul_of_nonneg_right (hweight Z V hZ hV I (hlabels I hI) (hnorm I hI))
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans (mul_le_mul_of_nonneg_left (finite_nonzero_row_energy_le_majorant (long j I) ball R hR
            (by intro z hz;rw [←eisEmbedding_norm_sq_eq_absNorm_span]
                simpa only [one_mul] using ((mem_nonzeroChildFrequencyBall 1 one_ne_zero R z).mp hz).2)
            (by intro z hz he
                have hn:=((mem_nonzeroChildFrequencyBall 1 one_ne_zero R z).mp hz).1
                simp only [he,mul_zero,map_zero,norm_zero,pow_succ,lt_self_iff_false] at hn)) (by positivity))
  have he:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=labels) (fun I hI=>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=ball) (fun z hz=>hpoint I z))
          (show 0≤secondLabelWeight K I by unfold secondLabelWeight;positivity))) (Real.rpow_nonneg hz.le (-(N+V)))
  rw [show Z^(-(N+V))* ∑I∈labels,secondLabelWeight K I*∑z∈ball, 2*Z^N*(‖short I z‖^2+bins.card*∑j∈bins,‖long j I z‖^2) = 2*Z^(-V)* ∑I∈labels,secondLabelWeight K I*∑z∈ball,‖short I z‖^2 + 2*Z^(-V)*bins.card*∑j∈bins,∑I∈labels,secondLabelWeight K I*∑z∈ball,‖long j I z‖^2 by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      simp_rw [Finset.sum_comm (s:=ball) (t:=bins)]
      rw [Finset.sum_comm (s:=labels) (t:=bins)]
      simp only [←Finset.mul_sum,mul_assoc,mul_left_comm]
      rw [←show Z^(-(N+V))*Z^N=Z^(-V) by
          rw [←Real.rpow_add hz]
          simp]
      ring] at he
  apply he.trans
  have hj:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=bins) (fun j hj=>hlong j))
    (show 0≤2*Z^(-V)*(bins.card:ℝ) by positivity)
  rw [←Finset.mul_sum] at hj
  convert add_le_add_left hj (2*Z^(-V)* ∑I∈labels,secondLabelWeight K I*∑z∈ball,‖short I z‖^2) using 1 <;>
    dsimp [bins,short,long,ball] <;> (try rw [←(Real.rpow_add hz _ _).symm]) <;> ring
