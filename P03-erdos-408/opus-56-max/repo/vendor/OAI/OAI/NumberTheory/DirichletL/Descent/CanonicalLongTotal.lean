module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongFinite

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve

local notation "O"=>ActualEisensteinCubic.O

theorem actual_complete_energy_from_live_bins (K)(b L eps:ℝ)
    (hb:0≤b)(hL:0≤L)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀{σ:Type*}[DecidableEq σ]
      (S:Finset (Ideal O))(D:ℕ)(hbad:fixedBadPrimes⊆S)(_hSp:∀P∈S,Prime P)
      (labels:Finset (Ideal O))(_hlabels:∀I∈labels,I≠0)
      (Ψ:O→*ℂ)(m:O)(slots:Finset σ)
      (lists:σ→Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)))
      (a:σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
      (W:ℝ→ℂ)(_hWc:HasCompactSupport W)(Z N V R H₀ Eshort Elong:ℝ),
      1≤Z → 0<R → N≤L → V≤L → (∀I∈labels,(I.absNorm:ℝ)≤Z^V) →
      (∀t,W t≠0 → t≤b) → b*Z^N≤D → 0≤Elong →
      Z^(-V)* ∑I∈labels,secondLabelWeight K I*∑z∈nonzeroChildFrequencyBall 1 R,
        ‖markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) z)
          W (Z^N) H₀ (indexedIdealMark (fun i:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)=>i.val)
            slots lists a)‖^2 ≤Eshort →
      (∀j∈cubeLogRange b (Z^N),
        (progressingCubes S D H₀ (activeCubeLogBin S D b (Z^N) j)).Nonempty →
        Z^(-V)*rowFamilyEnergy labels (fun I z=>markedReopenedCubeBin S D
          (progressingCubes S D H₀ (activeCubeLogBin S D b (Z^N) j))
          Ψ m (idealGenerator I) z W (Z^N) H₀ slots lists a) R≤Elong) →
      Z^(-(N+V))* ∑I∈labels,secondLabelWeight K I*∑z∈nonzeroChildFrequencyBall 1 R,
        ‖outsideCanonicalMarkedRow S D hbad Ψ m (idealGenerator I) z slots lists a W (Z^N)‖^2 ≤
      2*Eshort+C*Z^eps*Elong := by
  obtain ⟨Cw,hCw,hw⟩:=actual_complete_finite_split K L (eps/2) hL (by positivity)
  obtain ⟨Cb,hCb,hbnd⟩:=show ∃C:ℝ,0<C ∧ ∀X Z:ℝ,0≤X→1≤Z→X≤Z^L→ ((cubeLogRange b X).card:ℝ)^2≤C*Z^(eps/2) by
      have hLp:0<L+1:=by linarith
      obtain ⟨C,hC,hh⟩:=show ∃C : ℝ,0<C ∧ ∀X Z : ℝ,0≤X → 1≤Z → X≤Z^3 → ((cubeLogRange b X).card:ℝ)^2≤C*Z^(3*(eps/2)/(L+1)) by
          let B:=max 1 b
          let deltaLoss:= 3*(eps/2)/(L+1) /2
          let C₀:=1+Real.log B+3/deltaLoss
          have hB : 1≤B:=le_max_left _ _
          have hB0 := zero_lt_one.trans_le hB
          have hδ : 0<deltaLoss:=by positivity
          have hlogB : 0≤Real.log B:=Real.log_nonneg hB
          refine ⟨C₀^2,by positivity,?_⟩
          intro X Z hX hZ hXZ
          have hZ0 := zero_lt_one.trans_le hZ
          have hY : 1≤B*Z^3:=one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hZ)
          have hr : 1≤Z^deltaLoss:=Real.one_le_rpow hZ hδ.le
          have hl : Real.log Z≤Z^deltaLoss/deltaLoss:=Real.log_le_rpow_div hZ0.le hδ
          calc
            _ ≤ _:=pow_le_pow_left₀ (Nat.cast_nonneg _) ((show (cubeLogRange b X).card ≤1+Real.log B+3*Real.log Z by
                rw [cubeLogRange_card,Nat.cast_add,Nat.cast_one]
                have hlog:=(show (OAI.SecondPassArithmetic.normLogBin (max 1 (b*X)):ℝ)≤OAI.SecondPassArithmetic.normLogBin (B*Z^3) by exact_mod_cast OAI.SecondPassArithmetic.normLogBin_mono (zero_lt_one.trans_le (le_max_left _ _)) (by
                          apply max_le hY
                          calc
                            _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) hX
                            _ ≤ _:=mul_le_mul_of_nonneg_left hXZ hB0.le)).trans (Nat.floor_le (Real.log_nonneg hY))
                rw [Real.log_mul hB0.ne' (pow_pos hZ0 3).ne',Real.log_pow] at hlog
                grind).trans (show 1+Real.log B+3*Real.log Z≤C₀*Z^deltaLoss by
                    calc
                      _ ≤ (1+Real.log B)*Z^deltaLoss+3*(Z^deltaLoss/deltaLoss) := by
                        gcongr
                        nlinarith
                      _ = _:=by ring)) 2
            _ = C₀^2*Z^(3*(eps/2)/(L+1)):=by
              rw [mul_pow,←Real.rpow_natCast (Z^deltaLoss) 2,←Real.rpow_mul hZ0.le]
              grind
      refine ⟨C,hC,?_⟩
      intro X Z hX hZ hXL
      have hz := zero_lt_one.trans_le hZ
      have hscale:(Z^((L+1)/3))^3=Z^(L+1) := by
        rw [←Real.rpow_mul_natCast hz.le]
        congr 1
        ring
      have hpow:(Z^((L+1)/3))^(3*(eps/2)/(L+1))=Z^(eps/2) := by
        rw [←Real.rpow_mul hz.le]
        congr 1
        field_simp
      have hbnd:=hh X (Z^((L+1)/3)) hX (Real.one_le_rpow hZ (by positivity))
        (by rw [hscale];exact hXL.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)))
      grind
  refine ⟨2*Cw*Cb,by positivity,?_⟩
  intro σ _ S D hbad hSp labels hlabels Ψ m slots lists a W hWc Z N V R H₀ Eshort Elong
    hZ hR hN hV hnorm hW hD hE hshort hlong
  have hz := zero_lt_one.trans_le hZ
  exact (hw S D hbad hSp labels hlabels Ψ m slots lists a W hWc b Z N V R H₀ hZ hR hV hnorm hW hD).trans (add_le_add (mul_le_mul_of_nonneg_left hshort (by norm_num)) (by
      rw [Real.rpow_add hz _ _]
      convert (mul_le_mul_of_nonneg_left (actual_large_bins_aggregate S D labels Ψ m W b (Z^N) H₀ R Z V Elong slots lists a hlong hE) (show 0≤2*Cw*Z^(eps/2) by positivity)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbnd (Z^N) Z (Real.rpow_nonneg hz.le _) hZ (Real.rpow_le_rpow_of_exponent_le hZ hN)) hE)
            (show 0≤2*Cw*Z^(eps/2) by positivity)) using 1
      · ring
      · rw [←show Z^(eps/2)*Z^(eps/2)=Z^eps by
          rw [←Real.rpow_add hz]
          simp];ring))
