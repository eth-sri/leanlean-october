module

public import Mathlib
public import PottsDiscontinuity.SixVertex.Cor34BetheLimits
public import PottsDiscontinuity.SixVertex.Cor34Spectral

/-! # Corollary 3.4: conditional identification with the Perron root

The eigenvector equation is an explicit premise corresponding to the Bethe ansatz theorem.
-/

@[expose] public section

open Filter Topology
open Matrix Set
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

/-- The continuously normalized Bethe coordinate wave on the `n`-particle state block. -/
noncomputable def cor34_normalizedBlockWave {N n : ℕ} (ε : ℝ)
    (p : Fin n → ℝ) : State N n → ℂ :=
  fun x => cor34_normalizedCoordinate ε p (BetheAnsatz.positions x)

private theorem cor34_scalar_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semiring K] (z : K) (v : ι → K) :
    Matrix.scalar ι z *ᵥ v = z • v := by
  simp

private theorem cor34_det_eq_zero_of_mulVec_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {M : Matrix ι ι K} {v : ι → K} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) : M.det = 0 := by
  have hsmul : M.det • v = 0 := by
    calc
      M.det • v = (M.adjugate * M) *ᵥ v := by
        simp_all [Matrix.adjugate_mul, Matrix.smul_mulVec]
      _ = M.adjugate *ᵥ (M *ᵥ v) := by simp
      _ = 0 := by simp_all
  simp_all

/-- One-sided form of the simple-top-root argument. The eigenvector equation is needed only
on the physical side `ε<0`, matching the finite-parameter Bethe identity. -/
private theorem cor34_local_eigenvalue_uniqueness_left
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {μ : ℝ → ℂ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) 0)
    (hHerm : ∀ t, (A t).IsHermitian)
    (hsimple : (A 0).charpoly.rootMultiplicity (sSup (spectrum ℝ (A 0))) = 1)
    (hμ : Tendsto μ (𝓝 0) (𝓝 (sSup (spectrum ℝ (A 0)) : ℝ)))
    (hEig : ∀ᶠ t in 𝓝[<] 0, ∃ ψ : ι → ℂ, ψ ≠ 0 ∧
      (A t).map (algebraMap ℝ ℂ) *ᵥ ψ = μ t • ψ) :
    ∀ᶠ t in 𝓝[<] 0, μ t = (sSup (spectrum ℝ (A t))) := by
  let ρ : ℝ := sSup (spectrum ℝ (A 0))
  have hbranch := AnalyticTools.exists_analytic_charpolyRootBranch_of_simple_with_local_uniqueness
       hA (by
      have hmem := (AnalyticTools.largestSpectrum_isGreatest (hHerm 0)).1
      simp_all [Matrix.mem_spectrum_iff_isRoot_charpoly]) hsimple
  obtain ⟨branch, hbranch0, hbranchAnalytic, W, V, hWopen, hVopen, hWbase, hVbase,
      hbranch, hunique⟩ := hbranch
  have hμre : Tendsto (fun t => (μ t).re) (𝓝 0) (𝓝 ρ) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hμ
    assumption
  have hbranch_pf : ∀ᶠ t in 𝓝 0,
      sSup (spectrum ℝ (A t)) = branch t := by
    have hpair : Tendsto (fun t => (t, sSup (spectrum ℝ (A t))))
        (𝓝 0) (𝓝 (0, ρ)) := by
      have hc  :=
        continuousAt_id.prodMk (AnalyticTools.continuousAt_pfRoot_of_entrywise_analytic hA (hHerm 0)
            (Filter.Eventually.of_forall hHerm))
      assumption
    filter_upwards [hpair.eventually (hWopen.mem_nhds hWbase),
      Filter.Eventually.of_forall hHerm] with t hW hHt
    exact hunique t _ hW (by
        have hmem := (AnalyticTools.largestSpectrum_isGreatest hHt).1
        simp_all [Matrix.mem_spectrum_iff_isRoot_charpoly])
  have hμ_real_eventually : ∀ᶠ t in 𝓝[<] 0, μ t = (μ t).re := by
    filter_upwards [hEig] with t ht
    obtain ⟨ψ, hψne, hψ⟩ := ht
    let AC : Matrix ι ι ℂ := (A t).map (algebraMap ℝ ℂ)
    have hAC : AC.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp  [AC]
      simpa using congrArg (algebraMap ℝ ℂ) ((hHerm t).apply i j)
    have hμreal : μ t = (μ t).re := by
      let q : ℂ := star ψ ⬝ᵥ ψ
      have hself := hAC.star_dotProduct_mulVec_comm ψ ψ
      rw [hψ] at hself
      have hqstar : star q = q := by
        grind [star_dotProduct]
      have hμq : star (μ t) * q = μ t * q := by
        grind [dotProduct_smul, smul_eq_mul]
      have him' : -(μ t).im = (μ t).im := by
        have := congrArg Complex.im (mul_right_cancel₀ (by
            have hsum : (star ψ ⬝ᵥ ψ) =
                (∑ i, (Complex.normSq (ψ i) : ℝ)) := by
              simp [dotProduct, Complex.normSq_eq_conj_mul_self]
            change star ψ ⬝ᵥ ψ ≠ 0
            rw [hsum]
            exact_mod_cast (ne_of_gt (by
                obtain ⟨i, hi⟩ := Function.ne_iff.mp hψne
                refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
                simp_all))) hμq)
        assumption
      have him : (μ t).im = 0 := by linarith
      apply Complex.ext
      all_goals simp_all
    exact hμreal
  have hμ_root_eventually : ∀ᶠ t in 𝓝[<] 0,
      (A t).charpoly.eval (μ t).re = 0 := by
    filter_upwards [hμ_real_eventually, hEig] with t hreal hEig_t
    obtain ⟨ψ, hψne, hψ⟩ := hEig_t
    let m := (μ t).re
    let AC : Matrix ι ι ℂ := (A t).map (algebraMap ℝ ℂ)
    have hzero : (Matrix.scalar ι (m : ℂ) - AC) *ᵥ ψ = 0 := by
      grind [Matrix.sub_mulVec, cor34_scalar_mulVec_eq_smul]
    have hdetC  :=
      cor34_det_eq_zero_of_mulVec_eq_zero hψne hzero
    have hmap : (algebraMap ℝ ℂ).mapMatrix (Matrix.scalar ι m - A t) =
        Matrix.scalar ι (m : ℂ) - AC := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [AC]
      · simp [AC, hij]
    have hdetR : (Matrix.scalar ι m - A t).det = 0 := by
      apply (algebraMap ℝ ℂ).injective
      grind [RingHom.map_det]
    grind [Matrix.eval_charpoly]
  have hmCurve : Tendsto (fun t => (t, (μ t).re)) (𝓝 0) (𝓝 (0, ρ)) := by
    have hprod  :=
      continuousAt_id.tendsto.prodMk hμre
    grind [nhds_prod_eq]
  have hbranch_mu : ∀ᶠ t in 𝓝[<] 0, (μ t).re = branch t := by
    filter_upwards [(hmCurve.mono_left
        (by grind [nhdsWithin_le_nhds])).eventually (hWopen.mem_nhds hWbase),
      hμ_root_eventually] with t hW hroot
    exact hunique t _ hW hroot
  filter_upwards [hμ_real_eventually, hbranch_mu, (hbranch_pf.filter_mono
      (by grind [nhdsWithin_le_nhds]))]
    with t hreal hμb hpfb
  grind

/-- A normalized Bethe eigenvalue branch converging to the infinity PF root is the PF root
near zero if its normalized wave is eventually a nonzero eigenvector of the normalized block. -/
theorem cor34_bethe_eigenbranch_eventually_pfRoot {N n : ℕ}
    (hn : 0 < n) (hbound : 2 * n ≤ N)
    {μ : ℝ → ℂ} {ψ : ℝ → State N n → ℂ}
    (hμ : Tendsto μ (𝓝 0) (𝓝 (pfRoot (infinityBlock N n))))
    (hEig : ∀ᶠ ε in 𝓝[<] 0,
      ψ ε ≠ 0 ∧
        Matrix.mulVec ((cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ))
          (ψ ε) =
          μ ε • ψ ε) :
    ∀ᶠ ε in 𝓝[<] 0,
      μ ε = (pfRoot (cor34_normalizedTransferBlock N n ε)) := by
  have : Nonempty (State N n) := ⟨packed (by omega)⟩
  let A : ℝ → Matrix _ _ ℝ :=
    cor34_normalizedTransferBlock N n
  have hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) 0 := by
    intro i j
    exact cor34_normalizedTransferBlock_entry_analyticAt i j 0
  have hμ' : Tendsto μ (𝓝 0)
      (𝓝 (sSup (spectrum ℝ (A 0)) : ℝ)) := by
    grind [cor34_normalizedTransferBlock_zero, pfRoot]
  have hnear := cor34_local_eigenvalue_uniqueness_left
    (by assumption) (by
      grind [cor34_normalizedTransferBlock_isHermitian]) (by
      grind [cor34_normalizedTransferBlock_zero, pfRoot, rootMultiplicity_infinityBlock_pfRoot]) hμ' (by
      filter_upwards [hEig] with t ht
      grind)
  assumption

/-- The even normalized eigenvalue is the physical Bethe eigenvalue multiplied by
`(-ε/2)^n = (-2/ε)^(-n)`. -/
private theorem cor34_normalizedRegularEigenvalue_scale {n : ℕ} (ε : ℝ)
    (hε : ε < 0) (p : Fin n → ℝ) :
    cor34_normalizedRegularEigenvalue ε p =
      ((-ε / 2 : ℝ) ^ n) *
        BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 / ε)) p := by
  let q : ℂ := (-ε / 2 : ℝ)
  let c : ℝ := Real.sqrt (2 - 2 / ε)
  have hroot : c ^ 2 = 2 - 2 / ε := by
    have hrec : 2 / ε < 0 := div_neg_of_pos_of_neg (by norm_num) hε
    grind
  have hcoeff : q * c ^ 2 = (1 - ε : ℝ) := by
    dsimp [q]
    exact_mod_cast (by
        grind)
  have hL (j : Fin n) :
      cor34_normalizedL ε (p j) = q * BetheAnsatz.L c (BetheAnsatz.z (p j)) := by
    grind [cor34_normalizedL, BetheAnsatz.L]
  have hM (j : Fin n) :
      cor34_normalizedM ε (p j) = q * BetheAnsatz.M c (BetheAnsatz.z (p j)) := by
    grind [cor34_normalizedM, BetheAnsatz.M]
  have hprodL :
      (∏ j : Fin n, cor34_normalizedL ε (p j)) =
        q ^ n * ∏ j : Fin n, BetheAnsatz.L c (BetheAnsatz.z (p j)) := by
    simp_all [Finset.prod_mul_distrib]
  have hprodM :
      (∏ j : Fin n, cor34_normalizedM ε (p j)) =
        q ^ n * ∏ j : Fin n, BetheAnsatz.M c (BetheAnsatz.z (p j)) := by
    simp_all [Finset.prod_mul_distrib]
  grind [cor34_normalizedRegularEigenvalue, BetheAnsatz.eigenvalueRegular]

/-- Even-parity conditional Corollary 3.4 for a continuous family based at the discrete
solution. -/
theorem cor34_even_bethe_branch_eventually_pfRoot {N n r : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 ≤ r)
    (hEig : ∀ᶠ ε in 𝓝[<] 0,
      cor34_normalizedBlockWave (N := N) (n := n) ε (p ε) ≠ 0 ∧
        Matrix.mulVec
          ((cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ))
            (cor34_normalizedBlockWave (N := N) (n := n) ε (p ε)) =
          cor34_normalizedRegularEigenvalue ε (p ε) •
            cor34_normalizedBlockWave (N := N) (n := n) ε (p ε)) :
    ∀ᶠ ε in 𝓝[<] 0,
      cor34_normalizedRegularEigenvalue ε (p ε) =
        (pfRoot (cor34_normalizedTransferBlock N n ε)) := by
  apply cor34_bethe_eigenbranch_eventually_pfRoot hnpos hbound
  · grind [cor34_normalizedRegularEigenvalue_tendsto_pfRoot]
  exact hEig

/-- The even conditional conclusion in physical eigenvalue units. -/
theorem cor34_even_bethe_branch_eventually_physical_pfRoot {N n r : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 ≤ r)
    (hEig : ∀ᶠ ε in 𝓝[<] 0,
      cor34_normalizedBlockWave (N := N) (n := n) ε (p ε) ≠ 0 ∧
        Matrix.mulVec
          ((cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ))
            (cor34_normalizedBlockWave (N := N) (n := n) ε (p ε)) =
          cor34_normalizedRegularEigenvalue ε (p ε) •
            cor34_normalizedBlockWave (N := N) (n := n) ε (p ε)) :
    ∀ᶠ ε in 𝓝[<] 0,
      BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 / ε)) (p ε) =
        (pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n)) := by
  have hnear := cor34_even_bethe_branch_eventually_pfRoot
    hp hp0 hNpos hbound hnpos hn hN hr hEig
  filter_upwards [hnear, self_mem_nhdsWithin] with ε hnear hεmem
  have hε  := hεmem
  have hscale := cor34_normalizedRegularEigenvalue_scale ε hε (p ε)
  rw [(cor34_pfRoot_normalizedTransferBlock_eq
        (by omega) hε)] at hnear
  let q : ℂ := (-ε / 2 : ℝ)
  have hbaseInv : ((-2 / ε)⁻¹) = (-ε / 2) := by
    grind
  have hfactor :
      (pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n) / (-2 / ε) ^ n : ℝ) =
        q ^ n * (pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n)) := by
    dsimp [q]
    exact_mod_cast (by
        grind [inv_pow])
  rw [hfactor] at hnear
  have hqne : q ≠ 0 := by
    dsimp [q]
    simp_all [ne_of_lt]
  grind [pow_ne_zero]

end PottsDiscontinuity.SixVertex
