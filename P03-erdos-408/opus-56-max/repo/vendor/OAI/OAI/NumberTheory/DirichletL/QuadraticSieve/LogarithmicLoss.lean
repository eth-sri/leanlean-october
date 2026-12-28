module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.SelectedExponents

public section

namespace OAI

open Filter Finset Complex ShortDraftLatticeCount Ideal Set

namespace CanonicalQuadraticSieve

section
variable {α : ℝ} (hexp : HasSieveExponent α)
include hexp

section
variable (hα1 : 1≤α) (hα2 : α≤2) (η : ℝ) (hη : 0<η) (hη1 : η≤1) (l A : ℕ) (hl : 4≤η*l) (hA : 4≤η*A)
include hα1 hα2 hη hη1 l A hl hA

theorem HasSieveExponent.lifted_annular_selected :
    ∃ C : ℝ, 0<C ∧ ∀ (M N : ℝ),
      1≤M → 28≤N → N^(2-1/α)≤M →
      1≤selectedPoissonK fixedCutoffBase M N η →
      ∀ (j : Fin 7) (q : ℝ), 1≤q → q≤7 →
      ∀ (a : idealRange N → ℂ), CoefficientOnShell N (N/q) a →
      annularHighEnergy (2 ^j.val*M) N (selectedPoissonK fixedCutoffBase M N η) a ≤
        C*(M*N)^(260*η)*M*∑J,‖a J‖^2 := by
  have hc0 : 0<fixedCutoffBase := lt_of_lt_of_le (by norm_num) fixedCutoffBase_bounds.1
  obtain ⟨C,hC,hann⟩ := hexp.annular_selected_bound hα1 hα2 η hη hη1 l A hl hA
    (21952*fixedCutoffBase) (by linarith [fixedCutoffBase_bounds.1])
  refine ⟨C*64^(260*η)*64,by positivity,?_⟩
  intro M N hM hN hthreshold hK j q hq hq7 a ha
  let r : ℝ := (2:ℝ)^j.val
  have hr := show 1≤(2:ℝ)^j.val ∧ (2:ℝ)^j.val≤64 by
      refine ⟨one_le_pow₀ (by norm_num),?_⟩
      linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j.val≤6 by omega)]
  have hN0 : 0<N := by linarith
  have hq0 : 0<q := by linarith
  have hNqN : N/q≤N := div_le_self hN0.le hq
  have hβ : 0≤2-1/α := by
    linarith [(div_le_one (by linarith)).mpr hα1]
  let c := cutoffRescaleCoefficient fixedCutoffBase η r q
  have hc := cutoffRescaleCoefficient_bounds fixedCutoffBase η r q hc0.le hη.le hη1 hr.1 hr.2 hq hq7
  have hk := show selectedPoissonK (cutoffRescaleCoefficient fixedCutoffBase η r q) (r*M) (N/q) η = selectedPoissonK fixedCutoffBase M N η by
      have hM : 0<M := (by linarith)
      have hr : 0<r := (show 0<r by positivity)
      unfold selectedPoissonK selectedPoissonT cutoffRescaleCoefficient
      rw [show r*M *(N/q)= r/q *(M*N) by ring,Real.mul_rpow (by positivity) (by positivity)]
      have hp : (r/q)^η≠0 := by positivity
      field_simp
  have hh := hann c _ _ hc.1 hc.2 (by nlinarith) ((le_div_iff₀ hq0).mpr (by nlinarith)) (show (N/q)^(2-1/α)≤r*M by
      calc
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hNqN hβ
        _ ≤ M := hthreshold
        _ ≤ r*M := by nlinarith)
    (by linarith) (coefficientAtScale N (N/q) a)
    (coefficientAtScale_shell N (N/q) a ha)
  dsimp only [c] at hh
  rw [hk,← show annularHighEnergy (r*M) N (selectedPoissonK fixedCutoffBase M N η) a = annularHighEnergy (r*M) (N/q) (selectedPoissonK fixedCutoffBase M N η) (coefficientAtScale N (N/q) a) by
      unfold annularHighEnergy
      simp_rw [coefficientAtScale_row_sum N (N/q) a (fun J hJ => (ha J hJ).2)],
    ←coefficientAtScale_energy N (N/q) a (fun J hJ => (ha J hJ).2)] at hh
  have hp : (r*M *(N/q))^(260*η)≤64^(260*η)*(M*N)^(260*η) := by
    calc
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        calc
          _ ≤ 64*M *N := by gcongr; exact hr.2
          _ = _ := by ring
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  change annularHighEnergy (r*M) N _ a≤_
  apply hh.trans
  calc
    _ ≤ C*(64^(260*η)*(M*N)^(260*η))*(64*M)*∑J,‖a J‖^2 := by
      gcongr
      exact hr.2
    _ = _ := by ring

theorem HasSieveExponent.ball_selected_high :
    ∃ C, 0<C ∧ ∀ M N,
      1≤M → 28≤N → N^(2-1/α)≤M →
      1≤selectedPoissonK fixedCutoffBase M N η →
      ∀ a, CoefficientOnShell N N a →
      ballQuadraticEnergy M N a ≤
        (sieveNorm (selectedPoissonK fixedCutoffBase M N η) N+
          C*(M*N)^(260*η)*M)*∑J,‖a J‖^2 := by
  obtain ⟨C,hC,hann⟩ := hexp.lifted_annular_selected hα1 hα2 η hη hη1 l A hl hA
  refine ⟨14*C,by positivity,?_⟩
  intro M N hM hN hthreshold hK a ha
  have hf (j : Fin 7) := hann M N hM hN hthreshold hK j 1 (by norm_num) (by norm_num)
    (liftingFreeCoefficient N a) (by simpa  using (by
        intro J hJ
        have hj : a J≠0 := by
          intro hz
          exact hJ (by simp only [liftingFreeCoefficient,hz,ite_self])
        exact ha J hj))
  have hd (j : Fin 7) := hann M N hM hN hthreshold hK j 7 (by norm_num) (by norm_num)
    (liftingDividedCoefficient N a) (liftingDividedCoefficient_shell N N a ha)
  have hsf := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hf j)
  have hsd := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hd j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsf hsd
  have he := liftingCoefficient_energy N a
  have hb := ballQuadraticEnergy_lifted_annuli M N (selectedPoissonK fixedCutoffBase M N η)
    (by linarith) a
  calc
    _ ≤ sieveNorm (selectedPoissonK fixedCutoffBase M N η) N* ∑J,‖a J‖^2 +
      2*(7*(C*(M*N)^(260*η)*M*∑J,‖liftingFreeCoefficient N a J‖^2)+
        7*(C*(M*N)^(260*η)*M*∑J,‖liftingDividedCoefficient N a J‖^2)) := by linarith
    _ = _ := by
      grind

end

theorem HasSieveExponent.low_threshold
    (hα : 1≤α) (hα2 : α≤2) (η) (hη : 0<η) (hη1 : η≤1)
    (c) (hc : 4≤c) :
    ∃ C, 0<C ∧ ∀ M N, 1≤M → 1≤N → N^(2-1/α)≤M → M≤N^2 →
      sieveNorm (selectedPoissonK c M N η) N≤C*(M*N)^(6*η)*M := by
  obtain ⟨C,hC,hrev⟩ := hexp.reverse η hη
  have hc0 : 0<c := by linarith
  refine ⟨C*c^η*(1+c^α),by positivity,?_⟩
  intro M N hM hN hthreshold hupper
  have hM0 : 0<M := by linarith
  have hN0 : 0<N := by linarith
  have hP : 1≤M*N := by nlinarith
  have hP0 : 0<M*N := by positivity
  have hNM := improved_threshold_ge_column α N M hα hN hthreshold
  have hNP : N≤M*N := by nlinarith
  have hK := (selectedPoisson_bounds c M N η hc hM hN hupper hη.le).2.1
  have hKP := (selectedPoisson_upper c c M N η hc le_rfl hM hN hη.le hη1).2.2
  have hprod : selectedPoissonK c M N η*N≤c*(M*N)^4 := by
    nlinarith
  have hsmall : (selectedPoissonK c M N η*N)^η≤c^η*(M*N)^(4*η) := by
    calc
      _ ≤ (c*(M*N)^4)^η := Real.rpow_le_rpow (by positivity) hprod hη.le
      _ = _ := by
        rw [Real.mul_rpow hc0.le (by positivity)]
        congr 1
        rw [←Real.rpow_natCast,←Real.rpow_mul hP0.le]
        norm_num
  have hsum : N+ selectedPoissonK c M N η ^α≤(1+c^α)*(M*N)^(2*η)*M := by
    calc
      _ ≤ _ := add_le_add hNM (by
          apply (show selectedPoissonK c M N η ^α≤c^α*(M*N)^(η*α)*N by
              have hα : 0<α := (by linarith)
              calc
                _ ≤ _ := Real.rpow_le_rpow (by
                    unfold selectedPoissonK selectedPoissonT
                    positivity) (show selectedPoissonK c M N η≤c*(M*N)^η*N^(1/α) by
                    unfold selectedPoissonK selectedPoissonT
                    rw [mul_div_assoc]
                    exact mul_le_mul_of_nonneg_left (by
                        apply (div_le_iff₀ hM0).mpr
                        have he : N^2=N^(2-1/α)*N^(1/α) := by
                          rw [←Real.rpow_add hN0]
                          simp
                        rw [he]
                        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hthreshold (Real.rpow_nonneg hN0.le (1/α))) (by positivity)) hα.le
                _ = _ := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow hc0.le (by positivity),←Real.rpow_mul (by positivity : 0≤M*N),
                    ←Real.rpow_mul hN0.le, show 1/α *α=1 by field_simp,Real.rpow_one]).trans
          exact mul_le_mul (mul_le_mul_of_nonneg_left (show (M*N)^(η*α)≤(M*N)^(2*η) from Real.rpow_le_rpow_of_exponent_le hP (by nlinarith)) (Real.rpow_nonneg hc0.le _))
            hNM hN0.le (by positivity))
      _ ≤ _ := by
        exact add_le_add (le_mul_of_one_le_left hM0.le (show 1≤(M*N)^(2*η) from Real.one_le_rpow hP (by positivity))) le_rfl
      _ = _ := by ring
  have hpowers : (M*N)^(4*η)*(M*N)^(2*η)=(M*N)^(6*η) := by
    rw [←Real.rpow_add hP0]
    congr 1
    ring
  calc
    _ ≤ _ := hrev _ _ hK hN
    _ ≤ C*(c^η*(M*N)^(4*η))*((1+c^α)*(M*N)^(2*η)*M) := by gcongr
    _ = C*c^η*(1+c^α)*((M*N)^(4*η)*(M*N)^(2*η))*M := by ring
    _ = _ := by grind

section
variable (hα1 : 1≤α) (hα2 : α≤2)
include hα1 hα2

theorem HasSieveExponent.shell_threshold :
    ∀ρ : ℝ, 0<ρ → ∃C : ℝ, 0<C ∧ ∀M N : ℝ,
      1≤M → 1≤N → N^(2-1/α)≤M →
      ∀a : idealRange N → ℂ, CoefficientOnShell N N a →
      ballQuadraticEnergy M N a≤C*(M*N)^ρ*M*∑J,‖a J‖^2 := by
  intro ρ hρ
  let η := min 1 (ρ/600)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  have hηρ : η≤ρ/600 := min_le_right _ _
  obtain ⟨l,hl⟩ := exists_nat_gt (4/η)
  have horder : 4≤η*l := by
    linarith [(div_lt_iff₀ hη).mp hl]
  obtain ⟨CH,hCH,hhigh⟩ := hexp.ball_selected_high hα1 hα2 η hη hη1 l l horder horder
  obtain ⟨CL,hCL,hlow⟩ := hexp.low_threshold hα1 hα2 η hη hη1 fixedCutoffBase fixedCutoffBase_bounds.1
  let I := QuadraticInitialBound.initialSieveConstant
  have hI : 0<I := QuadraticInitialBound.initialSieveConstant_pos
  let C := 790*I+CL+CH
  have hC : 0<C := by positivity
  refine ⟨C,hC,?_⟩
  intro M N hM hN hthreshold a ha
  have hP : 1≤M*N := by nlinarith
  have hPρ := Real.one_le_rpow hP hρ.le
  have hE : 0≤∑J,‖a J‖^2 := by positivity
  have hM0 := le_trans zero_le_one hM
  have hscale {x y : ℝ} (hxy : x≤y) :
      x*M*∑J,‖a J‖^2 ≤ y*M*∑J,‖a J‖^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hM0) hE
  have hmatrix := FiniteSieveOperator.energy_bound (matrix M N) a
  by_cases hlarge : N^2≤M
  · calc
      _ ≤ _ := hmatrix.trans (mul_le_mul_of_nonneg_right (sieveNorm_large_rows M N hM hN hlarge) hE)
      _ = 5*I *1*M*∑J,‖a J‖^2 := by ring
      _ ≤ _ := hscale (mul_le_mul
        (by linarith)
        hPρ zero_le_one hC.le)
  by_cases hsmall : N≤28
  · calc
      _ ≤ _ := hmatrix.trans (mul_le_mul_of_nonneg_right (show sieveNorm M N≤785*QuadraticInitialBound.initialSieveConstant*M by
          have hceil : (⌈N⌉₊:ℝ)≤28 := by
            exact_mod_cast Nat.ceil_le.mpr hsmall
          have hs : (⌈N⌉₊:ℝ)^2≤784 := by
            nlinarith
          have hc := QuadraticInitialBound.initialSieveConstant_pos
          have hb := sieveNorm_initial M N hM hN
          nlinarith) hE)
      _ = 785*I *1*M*∑J,‖a J‖^2 := by ring
      _ ≤ _ := hscale (mul_le_mul
        (by linarith)
        hPρ zero_le_one hC.le)
  have hupper := le_of_not_ge hlarge
  calc
    _ ≤ _ := hhigh M N hM (by linarith only [hsmall]) hthreshold ((selectedPoisson_bounds fixedCutoffBase M N η fixedCutoffBase_bounds.1 hM hN hupper hη.le).2.1) a ha
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (add_le_add (hlow M N hM hN hthreshold hupper) le_rfl) hE
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (show 6*η≤ρ by linarith only [hηρ,hη])) hCL.le) hM0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (show 260*η≤ρ by linarith)) hCH.le) hM0)) hE
    _ = (CL+CH)*(M*N)^ρ*M*∑J,‖a J‖^2 := by ring
    _ ≤ _ := hscale (mul_le_mul_of_nonneg_right
      (by linarith)
      (Real.rpow_nonneg (by positivity) _))

theorem HasSieveExponent.improve : HasSieveExponent (2-1/α) := by
  have hfrac : 1/α≤1 := (div_le_one (by linarith)).mpr hα1
  have hpos : 0≤1/α := by positivity
  apply hasSieveExponent_of_shell_threshold (2-1/α) (by linarith) (by linarith)
  exact hexp.shell_threshold hα1 hα2

end

end

theorem sieveNorm_sharp :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ M N : ℝ, 1≤M → 1≤N →
      sieveNorm M N≤C*(M*N)^ε*(M+N) := by
  simpa only [HasSieveExponent,Real.rpow_one] using hasSieveExponent_one_of_improvement (fun _α hα hα2 h => h.improve hα.le hα2)
