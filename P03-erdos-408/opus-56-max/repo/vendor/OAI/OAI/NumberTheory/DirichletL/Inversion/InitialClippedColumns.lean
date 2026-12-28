module

public import OAI.NumberTheory.DirichletL.Inversion.InitialProfile
public import OAI.NumberTheory.DirichletL.Descent.SecondSeparatedColumns
public import OAI.NumberTheory.DirichletL.Inversion.AmbientProfileTower

@[expose] public noncomputable section

namespace OAI

open FourierBridge JointLogSeparation ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic CompletedGauss SevenEighths.InverseMoment

namespace SevenEighths.InverseInitialClippedColumns

section
variable (w : ℝ → ℂ) (c h : ℝ)

def clippedTest  :=
  childLogTest (fun x => w (c*x)) h

theorem clippedTest_eq_source (x) :
    clippedTest w c h x = InverseInitialProfile.clippedSource w c h x := by
  unfold clippedTest childLogTest InverseInitialProfile.clippedSource
  ring

end

section

variable {ι σ : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

variable (pool : Finset ι)

section
variable (w : ℝ → ℂ)

section
variable (X : ℝ)

def freshColumns  :=
  pool.powerset.filter (fun U => w (primeProductNorm p U/X) ≠ 0)

omit [DecidableEq ι] [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem mem_freshColumns (U) :
    U ∈ freshColumns p pool w X ↔ U ⊆ pool ∧ w (primeProductNorm p U/X) ≠ 0 := by
  simp [freshColumns]

end

section
variable (a b Z N : ℝ)

include hp in
omit [DecidableEq ι] [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem freshColumns_clipping_range (hZ : 1 < Z) (hb : 1 ≤ b)
    (hw : Function.support w ⊆ Set.Icc a b)
    (hn : (freshColumns p pool w (Z^N)).Nonempty) :
    1 ≤ Z^(max 0 N-N) ∧ Z^(max 0 N-N) ≤ b := by
  obtain ⟨U,hU⟩ := hn
  have hz : 0 < Z := by linarith
  refine ⟨Real.one_le_rpow hZ.le (by simp), ?_⟩
  by_cases hN : 0 ≤ N
  · simpa [max_eq_right hN] using hb
  · rw [max_eq_left (by linarith), zero_sub, Real.rpow_neg hz.le]
    calc
      _ = _ := (one_div _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (primeProductNorm_ge_one p hp U) (Real.rpow_nonneg hz.le _)
      _ ≤ b := (hw (((mem_freshColumns p pool w _ U).mp hU).2)).2

include hp in
omit [DecidableEq ι] [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem freshColumns_initial_clipping_shift (η) (hZ : 1 < Z) (hb : 1 ≤ b)
    (hw : Function.support w ⊆ Set.Icc a b)
    (hn : (freshColumns p pool w (Z^N)).Nonempty)
    (hthreshold : Real.log b ≤ 3*η*Real.log Z) :
    0 ≤ max 0 N-N ∧ max 0 N-N ≤ 3*η := by
  have hz := zero_lt_one.trans hZ
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hz _) (freshColumns_clipping_range p hp pool w a b Z N hZ hb hw hn).2
  rw [Real.log_rpow hz] at hl
  refine ⟨sub_nonneg.mpr (le_max_right _ _), ?_⟩
  exact (mul_le_mul_iff_left₀ (Real.log_pos hZ)).mp (hl.trans hthreshold)

end

end

variable (Ψ : Eis →* ℂ) (m : Eis)

section
variable (f k : Eis) (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ) (w : ℝ → ℂ)

theorem canonical_row_zero_of_freshColumns_empty (X h) (he : freshColumns p pool w X = ∅) :
    finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a
      (childLogTest w h) X = 0 := by
  unfold finiteCanonicalMarkedRow fixedChildRow
  apply Finset.sum_eq_zero
  intro U hU
  simp only [secondChildColumn,childLogTest,show w _ = 0 by
      by_contra hw
      have hu : U ∈ freshColumns p pool w X := Finset.mem_filter.mpr ⟨hU,hw⟩
      grind,zero_mul,mul_zero]

theorem canonical_row_clipping_norm {Z } (hZ : 0 < Z) (N h : ℝ) :
    ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a
      (childLogTest w h) (Z^N)‖ =
    ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a
      (clippedTest w (Z^(max 0 N-N)) h) (Z^ max 0 N)‖ := by
  rw [show finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a (childLogTest w h) (Z^N) = logPhase h (Real.log (Z^(max 0 N-N))) * finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a (clippedTest w (Z^(max 0 N-N)) h) (Z^ max 0 N) by
      unfold finiteCanonicalMarkedRow fixedChildRow
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      simp only [secondChildColumn]
      rw [show childLogTest w h (OAI.FirstPassCubeLabels.primeProductNorm p U /Z^N) = logPhase h (Real.log (Z^(max 0 N-N))) * clippedTest w (Z^(max 0 N-N)) h (OAI.FirstPassCubeLabels.primeProductNorm p U /Z^ max 0 N) by
          rw [clippedTest_eq_source]
          simpa only [childLogTest,mul_comm] using
            by
                rw [show OAI.FirstPassCubeLabels.primeProductNorm p U / Z^N = Z^(max 0 N-N) * (OAI.FirstPassCubeLabels.primeProductNorm p U / Z^ max 0 N) by
                    rw [Real.rpow_sub hZ]
                    field_simp [ne_of_gt (Real.rpow_pos_of_pos hZ N),
                      ne_of_gt (Real.rpow_pos_of_pos hZ (max 0 N))], Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hZ _))
                  (ne_of_gt (div_pos (primeProductNorm_pos p hp U) (Real.rpow_pos_of_pos hZ _))), logPhase_add]
                unfold OAI.SevenEighths.InverseInitialProfile.clippedSource
                ring]
      ring,
    norm_mul,logPhase_norm,one_mul]

end

variable (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ) (labels : Finset (Ideal Eis)) (rows : Finset Eis) (D : Ideal Eis → ℝ)

def columnEnergy
    (W) (X)  :=
  ∑ f ∈ labels, D f * ∑ k ∈ rows,
    ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator f) k
      slots lists a W X‖^2

theorem columnEnergy_clipping
    (w) {Z } (hZ : 0 < Z) (N h : ℝ) :
    columnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
      (childLogTest w h) (Z^N) =
    columnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
      (clippedTest w (Z^(max 0 N-N)) h) (Z^ max 0 N) := by
  unfold columnEnergy
  grind [canonical_row_clipping_norm]

section
variable (W : ℝ → ℂ) (X : ℝ)

def normalizedColumnEnergy (Z F : ℝ)  :=
  ∑ f ∈ labels, D f * ∑ k ∈ rows,
    ‖ (Z^(-F/2) : ℝ) *
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator f) k
        slots lists a W X‖^2

theorem columnEnergy_normalization {Z } (hZ : 0 < Z) (F) :
    columnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D W X =
      Z^F * normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a
        labels rows D W X Z F := by
  unfold columnEnergy normalizedColumnEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← mul_assoc, mul_comm (Z^F) (D f), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hZ _),mul_pow,← mul_assoc,show Z^F * (Z^(-F/2))^2 = 1 by
        rw [← Real.rpow_mul_natCast hZ.le, ← Real.rpow_add hZ]
        simp,one_mul]

end

theorem initial_columnEnergy_clipping_normalized
    (w) {Z } (hZ : 0 < Z) (N V h) :
    columnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
      (childLogTest w h) (Z^N) =
      Z^(max 0 N+V) * normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a
        labels rows D (clippedTest w (Z^(max 0 N-N)) h) (Z^ max 0 N) Z (max 0 N+V) := by
  grind [columnEnergy_clipping, columnEnergy_normalization]

end

section
variable (z : Frequency × (Fin 6 → ℝ))

def leftHeight  := z.2 4+z.1.1-z.1.2.2

def rightHeight  := z.2 5+z.1.2.1-z.1.2.2

theorem leftHeight_eq :
    leftHeight z = profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4 := by
  simp [leftHeight,profileHeight,secondLeftSlope,secondRightSlope,secondKernelSlope]
  ring

theorem rightHeight_eq :
    rightHeight z = profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5 := by
  simp [rightHeight,profileHeight,secondLeftSlope,secondRightSlope,secondKernelSlope]
  ring

end

theorem child_height_moment_bound (K) (z) :
    (1+‖leftHeight z‖)^K * (1+‖rightHeight z‖)^K ≤
      tripleHeight (2*K) z.1 * coordinateHeight (2*K) z.2 := by
  have hh := show OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight 0 z * ((1 + ‖OAI.SevenEighths.InverseAmbientProfileTower.inheritedLeft 4 z‖)^K * (1 + ‖OAI.SevenEighths.InverseAmbientProfileTower.inheritedRight 5 z‖)^K) ≤ OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight (0 + 2*K) z by
      have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) (OAI.SevenEighths.InverseAmbientProfileTower.inheritedLeft_bound 4 z) K) (pow_le_pow_left₀ (by positivity) (OAI.SevenEighths.InverseAmbientProfileTower.inheritedRight_bound 5 z) K) (by positivity)
        (pow_nonneg (le_trans zero_le_one (OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight_one_le 1 z)) K)
      rw [← pow_add] at hh
      rw [OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight_add, OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight_eq_pow (2*K)]
      exact mul_le_mul_of_nonneg_left (by grind)
        (le_trans zero_le_one (OAI.SevenEighths.InverseAmbientProfileTower.ambientWeight_one_le 0 z))
  simpa only [InverseAmbientProfileTower.ambientWeight,
    InverseAmbientProfileTower.inheritedLeft,InverseAmbientProfileTower.inheritedRight,
    leftHeight,rightHeight,norm_neg,pow_zero,Finset.prod_const_one,
    mul_one,one_mul,zero_add,tripleHeight,coordinateHeight] using hh

def outerCutoff (ψ : Fin 4 → ℝ → ℂ) (x : Fin 6 → ℝ)  :=
  ψ 0 (x 0)*ψ 1 (x 1)*ψ 2 (x 2)*ψ 3 (x 3)
