module

public import Mathlib
public import PottsDiscontinuity.AnalyticTools.Continuity
public import PottsDiscontinuity.AnalyticTools.Identity
public import PottsDiscontinuity.Bethe.DiscreteBase
public import PottsDiscontinuity.Bethe.DiscreteCore
public import PottsDiscontinuity.Bethe.RatioProducts
public import PottsDiscontinuity.Bethe.Theorem23
public import PottsDiscontinuity.BetheAnsatz.Conventions
public import PottsDiscontinuity.BetheAnsatz.Defs
public import PottsDiscontinuity.BetheAnsatz.Scattering
public import PottsDiscontinuity.BetheAnsatz.ZeroRootTheorem
public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius
public import PottsDiscontinuity.SixVertex.InfinityLimit
public import PottsDiscontinuity.SixVertex.InfinityPerron
public import PottsDiscontinuity.SixVertex.InfinityValue

@[expose] public section

open Finset Complex Filter Matrix Set Topology
open scoped BigOperators
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

/-! ### Part 1: Spectral analyticity and normalized transfer block -/

private lemma transferBlock_sqrt_entry {N n : ℕ} (x y : State N n) {Δ : ℝ} (hΔ : Δ < 1) :
    transferBlock N (Real.sqrt (2 - 2 * Δ)) n x y =
      if x = y then 2 else if Interlaced x.1 y.1 then (2 - 2 * Δ) ^ (x.1 \ y.1).card else 0 := by
  classical
  rw [transferBlock_apply, transferMatrix_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · have hval : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    by_cases hi : Interlaced x.1 y.1
    · have hcard : (Finset.univ.filter fun i => Psi x.1 i ≠ Psi y.1 i).card = 2 * (x.1 \ y.1).card := by
        simpa [arrowDistance] using arrowDistance_state x y
      simp [hxy, hval, hi, hcard, pow_mul, Real.sq_sqrt (show 0 ≤ 2 - 2 * Δ by linarith)]
    · simp [hxy, hval, hi]

private lemma analyticAt_pfRoot_transferBlock {N n : ℕ} (hn : n ≤ N) {Δ : ℝ} (hΔ : Δ < -1) :
    AnalyticAt ℝ (fun d => pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n)) Δ := by
  classical
  have : Nonempty (State N n) := ⟨packed hn⟩
  have hA : ∀ x y : State N n, AnalyticAt ℝ (fun d => transferBlock N (Real.sqrt (2 - 2 * d)) n x y) Δ := fun x y => by
    have hP : AnalyticAt ℝ (fun d => if x = y then 2 else if Interlaced x.1 y.1 then (2 - 2 * d) ^ (x.1 \ y.1).card else 0) Δ := by
      split_ifs <;> fun_prop
    exact hP.congr (by filter_upwards [Iio_mem_nhds (show Δ < 1 by linarith)] with d hd; exact (transferBlock_sqrt_entry x y hd).symm)
  obtain ⟨_, _, _, _, hsimple, _⟩ := transferBlock_perronFrobenius (Real.sqrt_pos.2 (by linarith : 0 < 2 - 2 * Δ)) hn
  exact AnalyticTools.analyticAt_pfRoot_of_simple hA (transferBlock_isHermitian n)
    (Eventually.of_forall fun _ => transferBlock_isHermitian n) hsimple

private noncomputable def normBlock (N n : ℕ) (ε : ℝ) : Matrix (State N n) (State N n) ℝ :=
  fun x y =>
    if x = y then 2 * (-ε / 2) ^ n
    else if Interlaced x.1 y.1 then (-ε / 2) ^ (n - (x.1 \ y.1).card) * (1 - ε) ^ (x.1 \ y.1).card
    else 0

private lemma normBlock_zero (N n : ℕ) : normBlock N n 0 = infinityBlock N n := by
  classical
  ext x y; by_cases hxy : x = y
  · subst y; by_cases hn0 : n = 0 <;> simp [normBlock, infinityBlock, hn0]
  · by_cases hi : Interlaced x.1 y.1
    · have hmle : (x.1 \ y.1).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans_eq x.2
      have hdis : (x.1 \ y.1).card = n ↔ Disjoint x.1 y.1 := by
        rw [← arrowDistance_eq_two_mul_iff x y, arrowDistance_state]; omega
      by_cases hd : Disjoint x.1 y.1
      · simp [normBlock, infinityBlock, hxy, hi, hd, hdis.mpr hd]
      · have hexp : n - (x.1 \ y.1).card ≠ 0 := by have := mt hdis.mp hd; omega
        simp [normBlock, infinityBlock, hxy, hi, hd, hexp]
    · simp [normBlock, infinityBlock, hxy, hi]

private lemma normBlock_isHermitian {N n : ℕ} (ε : ℝ) : (normBlock N n ε).IsHermitian := by
  classical
  rw [Matrix.isHermitian_iff_isSymm]; ext x y
  by_cases hxy : x = y
  · subst y; rfl
  · simp [normBlock, hxy, eq_comm, interlaced_comm, Finset.card_sdiff_comm (x.2.trans y.2.symm)]

private lemma normBlock_eq_scaled {N n : ℕ} {ε : ℝ} (hε : ε < 0) :
    normBlock N n ε = ((-2 / ε : ℝ) ^ n)⁻¹ • transferBlock N (Real.sqrt (2 - 2 / ε)) n := by
  classical
  have hε0 : ε ≠ 0 := hε.ne
  ext x y; by_cases hxy : x = y
  · subst y
    have hq : ((-2 / ε : ℝ) ^ n)⁻¹ = (-ε / 2) ^ n := by rw [← inv_pow]; congr 1; field_simp
    simp [normBlock, transferBlock_apply_self, hq, mul_comm]
  · by_cases hi : Interlaced x.1 y.1
    · have hmle : (x.1 \ y.1).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans_eq x.2
      have h1 : 1 / ε < 1 := (one_div_neg.mpr hε).trans zero_lt_one
      have hraw := transferBlock_sqrt_entry x y h1
      simp only [hxy, hi, ↓reduceIte, show 2 - 2 * (1 / ε) = 2 - 2 / ε by ring] at hraw
      simp only [normBlock, hxy, hi, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hraw]
      let q : ℝ := -2 / ε
      have hq : q ≠ 0 := div_ne_zero (by norm_num) hε0
      rw [show (-ε / 2 : ℝ) = q⁻¹ by dsimp [q]; field_simp, inv_pow,
        show (2 - 2 / ε : ℝ) = q * (1 - ε) by dsimp [q]; field_simp; ring, mul_pow,
        show (-2 / ε : ℝ) ^ n = q ^ (x.1 \ y.1).card * q ^ (n - (x.1 \ y.1).card) by
          dsimp [q]; rw [← pow_add, Nat.add_sub_of_le hmle]]
      field_simp [hq]
    · simp [normBlock, hxy, hi, transferBlock_apply, transferMatrix_apply, show x.1 ≠ y.1 from fun h => hxy (Subtype.ext h)]

private lemma pfRoot_normBlock_eq {N n : ℕ} (hn : n ≤ N) {ε : ℝ} (hε : ε < 0) :
    pfRoot (normBlock N n ε) = pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n) / (-2 / ε) ^ n := by
  classical
  have : Nonempty (State N n) := ⟨packed hn⟩
  have hbase : 0 < (-2 / ε : ℝ) := div_pos_of_neg_of_neg (by norm_num) hε
  have hq : 0 ≤ ((-2 / ε : ℝ) ^ n)⁻¹ := by positivity
  have hA := transferBlock_isHermitian (N := N) (c := Real.sqrt (2 - 2 / ε)) n
  have hspec : (spectrum ℝ (transferBlock N (Real.sqrt (2 - 2 / ε)) n)).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  rw [normBlock_eq_scaled hε]
  change sSup (spectrum ℝ _) = _
  rw [spectrum.smul_eq_smul _ _ hspec, Real.sSup_smul_of_nonneg hq]
  simp [pfRoot, div_eq_mul_inv, mul_comm]

private lemma bethe_eigenbranch_eventually_pfRoot {N n : ℕ} (hn : 0 < n) (hbound : 2 * n ≤ N)
    {μ : ℝ → ℂ} (hμ : Tendsto μ (𝓝 0) (𝓝 (pfRoot (infinityBlock N n) : ℂ)))
    (hEig : ∀ᶠ ε in 𝓝[<] 0, ∃ ψ : State N n → ℂ, ψ ≠ 0 ∧
      (normBlock N n ε).map (algebraMap ℝ ℂ) *ᵥ ψ = μ ε • ψ) :
    ∀ᶠ ε in 𝓝[<] 0, μ ε = (pfRoot (normBlock N n ε) : ℂ) := by
  classical
  have : Nonempty (State N n) := ⟨packed (by omega)⟩
  let A := normBlock N n
  have hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) 0 := fun i j => by
    dsimp [A, normBlock]; split_ifs <;> fun_prop
  have hHerm : ∀ t, (A t).IsHermitian := normBlock_isHermitian
  let ρ : ℝ := sSup (spectrum ℝ (A 0))
  have hsimple : (A 0).charpoly.rootMultiplicity ρ = 1 := by
    simpa [A, ρ, normBlock_zero, pfRoot] using rootMultiplicity_infinityBlock_pfRoot hn hbound
  have hroot0 : (A 0).charpoly.eval ρ = 0 :=
    (Matrix.mem_spectrum_iff_isRoot_charpoly.1 (AnalyticTools.largestSpectrum_isGreatest (hHerm 0)).1).eq_zero
  obtain ⟨branch, _, _, W, _, hWopen, _, hWbase, _, _, hunique⟩ :=
    AnalyticTools.exists_analytic_charpolyRootBranch_of_simple_with_local_uniqueness hA hroot0 hsimple
  have hpfCont : ContinuousAt (fun t => sSup (spectrum ℝ (A t))) 0 :=
    AnalyticTools.continuousAt_pfRoot_of_entrywise_analytic hA (hHerm 0) (Eventually.of_forall hHerm)
  have hμre : Tendsto (fun t => (μ t).re) (𝓝 0) (𝓝 ρ) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hμ
    simpa [A, ρ, normBlock_zero, pfRoot, Function.comp_def] using h
  have hbranch_pf : ∀ᶠ t in 𝓝[<] 0, sSup (spectrum ℝ (A t)) = branch t := by
    have hpair : Tendsto (fun t => (t, sSup (spectrum ℝ (A t)))) (𝓝 0) (𝓝 (0, ρ)) :=
      (continuousAt_id.prodMk hpfCont).tendsto
    filter_upwards [(hpair.eventually (hWopen.mem_nhds hWbase)).filter_mono nhdsWithin_le_nhds] with t hW
    exact hunique t _ hW
      (Matrix.mem_spectrum_iff_isRoot_charpoly.1 (AnalyticTools.largestSpectrum_isGreatest (hHerm t)).1).eq_zero
  have hμ_real_root : ∀ᶠ t in 𝓝[<] 0, μ t = (μ t).re ∧ (A t).charpoly.eval (μ t).re = 0 := by
    filter_upwards [hEig] with t ⟨ψ, hψne, hψ⟩
    let AC : Matrix _ _ ℂ := (A t).map (algebraMap ℝ ℂ)
    have hAC : AC.IsHermitian := Matrix.IsHermitian.ext fun i j => by
      simpa [AC] using congrArg (algebraMap ℝ ℂ) ((hHerm t).apply i j)
    have hq_ne : star ψ ⬝ᵥ ψ ≠ 0 := by
      have hsum : star ψ ⬝ᵥ ψ = (∑ i, Complex.normSq (ψ i) : ℝ) := by
        simp [dotProduct, Complex.normSq_eq_conj_mul_self]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hψne
      rw [hsum]; exact_mod_cast (Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩).ne'
    have hself := hAC.star_dotProduct_mulVec_comm ψ ψ
    rw [hψ, dotProduct_smul, smul_eq_mul, star_mul', ← star_dotProduct ψ ψ] at hself
    have hstar : star (μ t) = μ t := mul_right_cancel₀ hq_ne (by simpa [mul_comm] using hself)
    have him : (μ t).im = 0 := by have := congrArg Complex.im hstar; simp at this; linarith
    have hreal : μ t = (μ t).re := Complex.ext rfl him
    refine ⟨hreal, ?_⟩
    have hzero : (Matrix.scalar _ ((μ t).re : ℂ) - AC) *ᵥ ψ = 0 := by
      rw [Matrix.sub_mulVec, hψ, hreal]
      ext i; simp [Matrix.scalar, Matrix.diagonal, Matrix.mulVec, dotProduct]
    have hdetC : (Matrix.scalar _ ((μ t).re : ℂ) - AC).det = 0 := by
      have hsmul : (Matrix.scalar _ ((μ t).re : ℂ) - AC).det • ψ = 0 := by
        rw [← Matrix.one_mulVec ψ, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hψne
      exact (mul_eq_zero.mp (congrFun hsmul i)).resolve_right hi
    have hmap : (algebraMap ℝ ℂ).mapMatrix (Matrix.scalar _ (μ t).re - A t) = Matrix.scalar _ ((μ t).re : ℂ) - AC := by
      ext i j; by_cases hij : i = j <;> simp [AC, Matrix.scalar, hij]
    rw [Matrix.eval_charpoly]
    exact (algebraMap ℝ ℂ).injective (by rw [RingHom.map_det, hmap, hdetC, map_zero])
  have hpairμ : Tendsto (fun t => (t, (μ t).re)) (𝓝[<] 0) (𝓝 (0, ρ)) :=
    (continuousAt_id.tendsto.prodMk_nhds hμre).mono_left nhdsWithin_le_nhds
  filter_upwards [hμ_real_root, hpairμ.eventually (hWopen.mem_nhds hWbase), hbranch_pf] with t ⟨hreal, hroot⟩ hW hpf
  rw [hreal, hunique t _ hW hroot, ← hpf]; rfl

/-! ### Part 2: Normalized Bethe wave and nonvanishing at `ε = 0` -/

private def pairCount (n : ℕ) : ℕ := ∑ k : Fin n, (Finset.Ioi k).card

private noncomputable def normAmp {n : ℕ} (ε : ℝ) (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
    BetheAnsatz.z (p (σ k)) * (1 + ((-ε / 2 : ℝ) : ℂ) * (Complex.exp (-(I * (p (σ k) : ℂ))) + BetheAnsatz.z (p (σ l))))

private noncomputable def normCoord {n : ℕ} (ε : ℝ) (p : Fin n → ℝ) (y : Fin n → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), normAmp ε p σ * BetheAnsatz.planeWave p σ y

private noncomputable def normBlockWave {N n : ℕ} (ε : ℝ) (p : Fin n → ℝ) : State N n → ℂ :=
  fun x => normCoord ε p (BetheAnsatz.positions x)

private lemma normBlockWave_eq_scaled {N n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (p : Fin n → ℝ) :
    normBlockWave (N := N) ε p = (((-ε / 2 : ℝ) : ℂ) ^ pairCount n) • BetheAnsatz.blockWave (1 / ε) p := by
  let q : ℂ := ((-ε / 2 : ℝ) : ℂ)
  have hfac : ∀ x y : ℝ, BetheAnsatz.z x * (1 + q * (Complex.exp (-(I * (x : ℂ))) + BetheAnsatz.z y)) =
      q * (BetheAnsatz.z x * BetheAnsatz.scattering (1 / ε) x y) := fun x y => by
    have hq : q * (-2 * ((1 / ε : ℝ) : ℂ)) = 1 := by dsimp [q]; push_cast; field_simp [hε]
    unfold BetheAnsatz.scattering
    linear_combination -BetheAnsatz.z x * hq
  ext x; simp only [normBlockWave, normCoord, Pi.smul_apply, smul_eq_mul, BetheAnsatz.blockWave, BetheAnsatz.coordinateWave,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hamp : normAmp ε p σ = q ^ pairCount n * BetheAnsatz.amplitude (1 / ε) p σ := by
    unfold normAmp BetheAnsatz.amplitude pairCount
    change (Equiv.Perm.sign σ : ℤ) * ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
        (BetheAnsatz.z (p (σ k)) * (1 + q * (Complex.exp (-(I * (p (σ k) : ℂ))) + BetheAnsatz.z (p (σ l))))) = _
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]; ring
  rw [hamp]; ring

private lemma tendsto_normCoord {n : ℕ} {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0) (y : Fin n → ℤ) :
    Tendsto (fun ε => normCoord ε (p ε) y) (𝓝 0) (𝓝 (normCoord 0 (p 0) y)) := by
  have hcoord : ∀ j : Fin n, Continuous (fun q : ℝ × (Fin n → ℝ) => (q.2 j : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)
  have hF : Continuous (fun q : ℝ × (Fin n → ℝ) => normCoord q.1 q.2 y) := by
    unfold normCoord normAmp BetheAnsatz.planeWave BetheAnsatz.z
    refine continuous_finsetSum _ fun σ _ => Continuous.mul ?_ ?_
    · refine continuous_const.mul <| continuous_finsetProd _ fun k _ => continuous_finsetProd _ fun l _ => ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul (hcoord (σ k)))).mul
        (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.neg.div_const 2)).mul
          ((Complex.continuous_exp.comp (continuous_const.mul (hcoord (σ k))).neg).add
            (Complex.continuous_exp.comp (continuous_const.mul (hcoord (σ l)))))))
    · exact continuous_finsetProd _ fun k _ =>
        Complex.continuous_exp.comp ((continuous_const.mul (hcoord (σ k))).mul continuous_const)
  simpa only [Function.comp_def, id_eq] using hF.continuousAt.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hp)

private lemma normCoord_zero_ne_zero {N n : ℕ} (hN : 0 < N) (hbound : 2 * n ≤ N) :
    normCoord 0 (Bethe.discreteBaseSolution N n) (fun k => ((2 * k.val + 1 : ℕ) : ℤ)) ≠ 0 := by
  let z : Fin n → ℂ := fun j => BetheAnsatz.z (Bethe.discreteBaseSolution N n j)
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => z i ^ (n + j.val)
  have hdet : normCoord 0 (Bethe.discreteBaseSolution N n) (fun k => ((2 * k.val + 1 : ℕ) : ℤ)) = M.det := by
    rw [Matrix.det_apply' M]; unfold normCoord
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : normAmp 0 (Bethe.discreteBaseSolution N n) σ =
        (Equiv.Perm.sign σ : ℤ) * ∏ k : Fin n, z (σ k) ^ (n - 1 - k.val) := by
      simp [normAmp, z]
    have h2 : BetheAnsatz.planeWave (Bethe.discreteBaseSolution N n) σ (fun k => ((2 * k.val + 1 : ℕ) : ℤ)) =
        ∏ k : Fin n, z (σ k) ^ (2 * k.val + 1) := by
      unfold BetheAnsatz.planeWave
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [z]; rw [BetheAnsatz.z, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, h2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add]; congr 1; omega
  have hpS := Bethe.discreteBaseSolution_mem_S_n hN hbound
  have hZinj : Function.Injective z := fun i j hij => hpS.2.1.injective <| by
    have hargs := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by simpa using (hpS.1 i).1) (by simpa using (hpS.1 i).2.le)
      (by simpa using (hpS.1 j).1) (by simpa using (hpS.1 j).2.le) hij
    simpa using congrArg Complex.im hargs
  have hfac : M = Matrix.diagonal (fun i => z i ^ n) * Matrix.vandermonde z := by
    ext i j; simp [M, Matrix.mul_apply, Matrix.diagonal, Matrix.vandermonde, pow_add]
  rw [hdet, hfac, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (BetheAnsatz.z_ne_zero _))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hZinj)

private lemma eventually_normBlockWave_ne_zero {N n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (hp0 : p 0 = Bethe.discreteBaseSolution N n) (hN : 0 < N) (hbound : 2 * n ≤ N) :
    ∀ᶠ ε in 𝓝 0, normBlockWave (N := N) ε (p ε) ≠ 0 := by
  let f : Fin n → Fin N := fun k => ⟨2 * k.val + 1, by omega⟩
  have hf_mono : StrictMono f := fun i j hij => by change 2 * i.val + 1 < 2 * j.val + 1; omega
  let x₀ : State N n := ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf_mono.injective]; simp⟩
  have hpos : BetheAnsatz.positions x₀ = fun k => ((2 * k.val + 1 : ℕ) : ℤ) := by
    have horder : f = x₀.1.orderEmbOfFin x₀.2 := Finset.orderEmbOfFin_unique x₀.2 (fun k => by simp [x₀]) hf_mono
    funext k; change ((x₀.1.orderEmbOfFin x₀.2 k).val : ℤ) = _; rw [← horder]
  have hlim : Tendsto (fun ε => normCoord ε (p ε) (fun k => ((2 * k.val + 1 : ℕ) : ℤ))) (𝓝 0)
      (𝓝 (normCoord 0 (Bethe.discreteBaseSolution N n) (fun k => ((2 * k.val + 1 : ℕ) : ℤ)))) := by
    rw [← hp0]; exact tendsto_normCoord hp _
  exact (hlim.eventually_ne (normCoord_zero_ne_zero hN hbound)).mono fun ε hε h0 =>
    hε (by have := congrFun h0 x₀; simpa [normBlockWave, hpos] using this)

/-! ### Part 3: Normalized Bethe eigenvalues, scaling, limits, and analyticity -/

private lemma deriv_theta_at_zero {Δ y : ℝ} (hΔ : Δ < -1) :
    deriv (fun t : ℝ => Bethe.theta Δ t y) 0 =
      -1 + 2 * (1 + Real.cos y - 2 * Δ) / ((1 + Real.cos y - 2 * Δ) ^ 2 + (Real.sin y) ^ 2) := by
  let d := 1 + Real.cos y - 2 * Δ
  have hd : 0 < d := by linarith [Real.neg_one_le_cos y]
  have hfrac : HasDerivAt (fun t => (Real.sin t - Real.sin y) / (Real.cos t + Real.cos y - 2 * Δ)) (1 / d) 0 := by
    have h1 := ((Real.hasDerivAt_sin 0).sub_const (Real.sin y)).fun_div
      (((Real.hasDerivAt_cos 0).add_const (Real.cos y)).sub_const (2 * Δ)) (by rw [Real.cos_zero]; exact hd.ne')
    convert h1 using 1
    rw [Real.sin_zero, Real.cos_zero]; change 1 / d = (1 * d - (0 - Real.sin y) * (-0)) / d ^ 2; field_simp [hd.ne']; ring
  have htan : HasDerivAt (fun t => Real.arctan ((Real.sin t - Real.sin y) / (Real.cos t + Real.cos y - 2 * Δ)))
      ((1 + ((-Real.sin y) / d) ^ 2)⁻¹ * (1 / d)) 0 := by
    have h := (Real.hasDerivAt_arctan ((Real.sin 0 - Real.sin y) / (Real.cos 0 + Real.cos y - 2 * Δ))).comp 0 hfrac
    simpa [Function.comp_def, Real.sin_zero, Real.cos_zero, d] using h
  have htheta : HasDerivAt (fun t => Bethe.theta Δ t y) (-1 + 2 * ((1 + ((-Real.sin y) / d) ^ 2)⁻¹ * (1 / d))) 0 := by
    unfold Bethe.theta
    have h := ((hasDerivAt_const (0 : ℝ) y).fun_sub (hasDerivAt_id 0)).fun_add (htan.const_mul 2)
    simpa using h
  rw [htheta.deriv]
  change -1 + 2 * ((1 + (-Real.sin y / d) ^ 2)⁻¹ * (1 / d)) = -1 + 2 * d / (d ^ 2 + Real.sin y ^ 2)
  have h1 : 1 + (-Real.sin y / d) ^ 2 ≠ 0 := by positivity
  have h2 : d ^ 2 + Real.sin y ^ 2 ≠ 0 := by positivity
  field_simp [hd.ne', h1, h2]

private noncomputable def dCorr (ε y : ℝ) : ℝ :=
  2 * ε * (ε * (1 + Real.cos y) - 2) / ((ε * (1 + Real.cos y) - 2) ^ 2 + ε ^ 2 * (Real.sin y) ^ 2)

private noncomputable def normL (ε x : ℝ) : ℂ :=
  ((-ε / 2 : ℝ) : ℂ) + ((1 - ε : ℝ) : ℂ) * BetheAnsatz.z x / (1 - BetheAnsatz.z x)

private noncomputable def normM (ε x : ℝ) : ℂ :=
  ((-ε / 2 : ℝ) : ℂ) - ((1 - ε : ℝ) : ℂ) / (1 - BetheAnsatz.z x)

private noncomputable def normRegEig {n : ℕ} (ε : ℝ) (p : Fin n → ℝ) : ℂ :=
  (∏ j : Fin n, normL ε (p j)) + ∏ j : Fin n, normM ε (p j)

private noncomputable def normZeroEig (N : ℕ) {n : ℕ} (ε : ℝ) (p : Fin n → ℝ) (l : Fin n) : ℂ :=
  (((-ε : ℝ) : ℂ) + ((1 - ε : ℝ) : ℂ) * ((N : ℝ) - 1 + ∑ j ∈ Finset.univ.erase l, (-1 + dCorr ε (p j)))) *
    ∏ j ∈ Finset.univ.erase l, normM ε (p j)

private lemma normRegEig_scale {n : ℕ} {ε : ℝ} (hε : ε < 0) (p : Fin n → ℝ) :
    normRegEig ε p = (((-ε / 2 : ℝ) : ℂ) ^ n) * BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 / ε)) p := by
  let q : ℂ := ((-ε / 2 : ℝ) : ℂ)
  let c : ℝ := Real.sqrt (2 - 2 / ε)
  have hc2 : (c : ℂ) ^ 2 = ((2 - 2 / ε : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith [div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hε])
  have hqc : q * (c : ℂ) ^ 2 = ((1 - ε : ℝ) : ℂ) := by
    rw [hc2]; dsimp [q]; push_cast; field_simp [hε.ne]; ring
  have hL : ∀ j, normL ε (p j) = q * BetheAnsatz.L c (BetheAnsatz.z (p j)) := fun j => by
    unfold normL BetheAnsatz.L; rw [← hqc]; ring
  have hM : ∀ j, normM ε (p j) = q * BetheAnsatz.M c (BetheAnsatz.z (p j)) := fun j => by
    unfold normM BetheAnsatz.M; rw [← hqc]; ring
  unfold normRegEig BetheAnsatz.eigenvalueRegular
  simp_rw [hL, hM, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma normZeroEig_scale {N n : ℕ} (l : Fin n) {ε : ℝ} (hInv : 1 / ε < -1) (hε : ε < 0) (p : Fin n → ℝ) :
    normZeroEig N ε p l = (((-ε / 2 : ℝ) : ℂ) ^ n) * BetheAnsatz.eigenvalueZero N (Real.sqrt (2 - 2 / ε)) p l := by
  let q : ℂ := ((-ε / 2 : ℝ) : ℂ)
  let c : ℝ := Real.sqrt (2 - 2 / ε)
  have hc2R : c ^ 2 = 2 - 2 / ε := Real.sq_sqrt (by linarith [div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hε])
  have hc2 : (c : ℂ) ^ 2 = ((2 - 2 / ε : ℝ) : ℂ) := by exact_mod_cast hc2R
  have hqc : q * (c : ℂ) ^ 2 = ((1 - ε : ℝ) : ℂ) := by
    rw [hc2]; dsimp [q]; push_cast; field_simp [hε.ne]; ring
  have hanis : BetheAnsatz.anisotropy c = 1 / ε := by unfold BetheAnsatz.anisotropy; rw [hc2R]; ring
  have hderivC : ∀ j, deriv (fun t : ℝ => (Bethe.theta (BetheAnsatz.anisotropy c) t (p j) : ℂ)) 0 =
      ((-1 + dCorr ε (p j) : ℝ) : ℂ) := fun j => by
    have hdiff : DifferentiableAt ℝ (fun t => Bethe.theta (BetheAnsatz.anisotropy c) t (p j)) 0 := by
      rw [hanis]; exact (Bethe.analyticAt_theta_left hInv 0 (p j)).differentiableAt
    rw [hdiff.hasDerivAt.ofReal_comp.deriv, hanis, deriv_theta_at_zero hInv]
    congr 1; unfold dCorr
    have hden : (1 + Real.cos (p j) - 2 * (1 / ε)) ^ 2 + Real.sin (p j) ^ 2 ≠ 0 := by
      have : 0 < 1 + Real.cos (p j) - 2 * (1 / ε) := by linarith [Real.neg_one_le_cos (p j)]
      positivity
    have hden' : (ε * (1 + Real.cos (p j)) - 2) ^ 2 + ε ^ 2 * Real.sin (p j) ^ 2 ≠ 0 := by
      have hneg : ε * (1 + Real.cos (p j)) - 2 < 0 := by nlinarith [Real.neg_one_le_cos (p j)]
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_neg hneg) (by positivity)).ne'
    field_simp [hε.ne, hden, hden']
  have hM : ∀ j, normM ε (p j) = q * BetheAnsatz.M c (BetheAnsatz.z (p j)) := fun j => by
    unfold normM BetheAnsatz.M; rw [← hqc]; ring
  have hpow : q * q ^ (n - 1) = q ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt l.isLt)]
  unfold normZeroEig BetheAnsatz.eigenvalueZero
  change _ = q ^ n * ((2 + (c : ℂ) ^ 2 * ((N : ℂ) - 1) + (c : ℂ) ^ 2 *
      ∑ j ∈ Finset.univ.erase l, deriv (fun t : ℝ => (Bethe.theta (BetheAnsatz.anisotropy c) t (p j) : ℂ)) 0) *
      ∏ j ∈ Finset.univ.erase l, BetheAnsatz.M c (BetheAnsatz.z (p j)))
  simp_rw [hderivC, hM]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, Fintype.card_fin]
  have hq2 : q * 2 = ((-ε : ℝ) : ℂ) := by dsimp [q]; push_cast; ring
  have hcoef : ((-ε : ℝ) : ℂ) + ((1 - ε : ℝ) : ℂ) * ((N : ℝ) - 1 + ∑ j ∈ Finset.univ.erase l, ((-1 + dCorr ε (p j) : ℝ) : ℂ)) =
      q * (2 + (c : ℂ) ^ 2 * ((N : ℂ) - 1) + (c : ℂ) ^ 2 * ∑ j ∈ Finset.univ.erase l, ((-1 + dCorr ε (p j) : ℝ) : ℂ)) := by
    rw [← hq2, ← hqc]; push_cast; ring
  have hcast_sum : ((N : ℝ) - 1 + ∑ j ∈ Finset.univ.erase l, (-1 + dCorr ε (p j)) : ℂ) =
      ((N : ℝ) : ℂ) - 1 + ∑ j ∈ Finset.univ.erase l, ((-1 + dCorr ε (p j) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sum]
  rw [hcast_sum, hcoef, ← hpow]; ring

/-! ### Part 4: Unified cyclotomic evaluation for ALL `r ≥ 0` -/

private lemma cyclotomic_complement_product (n r : ℕ) (hm : n + 2 * r ≠ 0) :
    (∏ j ∈ Finset.range (2 * r),
      (1 - Complex.exp (((Real.pi * ((n + 1 + 2 * j : ℕ) : ℝ) / (n + 2 * r : ℝ) : ℝ) : ℂ) * I))) =
      (2 ^ r : ℂ) * ∏ j ∈ Finset.range r,
        ((1 + Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (n + 2 * r : ℝ))) : ℂ) := by
  have hmR : (n + 2 * r : ℝ) ≠ 0 := by exact_mod_cast hm
  let θ : ℕ → ℝ := fun j => Real.pi * ((n + 1 + 2 * j : ℕ) : ℝ) / (n + 2 * r : ℝ)
  let f : ℕ → ℂ := fun j => 1 - Complex.exp ((θ j : ℂ) * I)
  have hpair : ∀ j ∈ Finset.range r, f j * f (r + (r - 1 - j)) = (2 - 2 * Real.cos (θ j) : ℂ) := fun j hj => by
    have hjr : j < r := Finset.mem_range.mp hj
    have hangle : θ (r + (r - 1 - j)) = -θ j + 2 * Real.pi := by
      dsimp [θ]
      rw [show n + 1 + 2 * (r + (r - 1 - j)) = 2 * (n + 2 * r) - (n + 1 + 2 * j) by omega,
        Nat.cast_sub (by omega : n + 1 + 2 * j ≤ 2 * (n + 2 * r))]
      push_cast; field_simp; ring
    have hexp : Complex.exp ((θ (r + (r - 1 - j)) : ℂ) * I) = Complex.exp (-(θ j : ℂ) * I) := by
      rw [hangle]; convert Complex.exp_mul_I_periodic (-θ j) using 1; push_cast; ring
    dsimp [f]; rw [hexp, Complex.exp_ofReal_mul_I]
    have hneg : Complex.exp (-(θ j : ℂ) * I) = (Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * I := by
      simpa [sub_eq_add_neg] using Complex.exp_ofReal_mul_I (-θ j)
    rw [hneg]
    have hcs : (Real.cos (θ j) : ℂ) ^ 2 + (Real.sin (θ j) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (θ j)
    ring_nf; rw [Complex.I_sq]; linear_combination hcs
  have h1 : ∏ j ∈ Finset.range (2 * r), f j = ∏ j ∈ Finset.range r, (2 - 2 * Real.cos (θ j) : ℂ) := by
    rw [show 2 * r = r + r by omega, Finset.prod_range_add,
      ← Finset.prod_range_reflect (fun j => f (r + j)) r, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hpair
  rw [h1, ← Finset.prod_range_reflect]
  have h2 : ∀ j ∈ Finset.range r,
      (2 - 2 * Real.cos (θ (r - 1 - j)) : ℂ) = 2 * ((1 + Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (n + 2 * r : ℝ))) : ℂ) := fun j hj => by
    have hjr : j < r := Finset.mem_range.mp hj
    have harg : θ (r - 1 - j) = Real.pi - Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (n + 2 * r : ℝ) := by
      dsimp [θ]; rw [show n + 1 + 2 * (r - 1 - j) = n + 2 * r - (2 * j + 1) by omega,
        Nat.cast_sub (by omega : 2 * j + 1 ≤ n + 2 * r)]
      push_cast; field_simp
    rw [harg, Real.cos_pi_sub]; push_cast; ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma base_z_eq_halfRoot_zpow {N n : ℕ} (hnN : n < N) (j : Fin n) :
    BetheAnsatz.z (Bethe.discreteBaseSolution N n j) =
      Complex.exp (Real.pi * I / ((N - n : ℕ) : ℂ)) ^ (2 * (j.val : ℤ) + 1 - (n : ℤ)) := by
  have hm : ((N - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hnN).ne'
  rw [BetheAnsatz.z, ← Complex.exp_int_mul]; congr 1
  dsimp [Bethe.discreteBaseSolution, Bethe.discreteBetheIndex]; push_cast; field_simp [hm]; ring

private lemma normRegEig_tendsto_pfRoot {N n r : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hnpos : 0 < n) (hn : Even n) (hN : N = 2 * (n + r)) :
    Tendsto (fun ε => normRegEig ε (p ε)) (𝓝 0) (𝓝 (pfRoot (infinityBlock N n) : ℂ)) := by
  let m : ℕ := n + 2 * r
  have hNm : N - n = m := by dsimp [m]; omega
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  let η : ℂ := Complex.exp (Real.pi * I / (m : ℂ))
  have hηroot : IsPrimitiveRoot η (2 * m) := by
    rw [show η = Complex.exp (2 * Real.pi * I / ((2 * m : ℕ) : ℂ)) by dsimp [η]; congr 1; push_cast; field_simp [hmR]]
    exact Complex.isPrimitiveRoot_exp (2 * m) (by omega)
  have hζroot : IsPrimitiveRoot (η ^ 2) m := hηroot.pow (by omega) (by omega)
  have hηm : η ^ m = -1 := (hηroot.pow (by omega) (by omega)).eq_neg_one_of_two_right
  let k : ℕ := 2 * m + 1 - n
  have hkodd : Odd k := Nat.Odd.sub_even (by dsimp [m]; omega) ⟨m, by omega⟩ hn
  have hbase_z : ∀ j : Fin n, BetheAnsatz.z (Bethe.discreteBaseSolution N n j) = η ^ (k + 2 * j.val) := fun j => by
    rw [base_z_eq_halfRoot_zpow (by omega) j, hNm]
    have hexp : (2 * (j.val : ℤ) + 1 - (n : ℤ)) = ((k + 2 * j.val : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) := by dsimp [k, m]; omega
    rw [hexp, zpow_sub₀ (Complex.exp_ne_zero _), zpow_natCast, zpow_natCast, hηroot.pow_eq_one, div_one]
  have hz_ne1 : ∀ j : Fin n, BetheAnsatz.z (Bethe.discreteBaseSolution N n j) ≠ 1 := fun j h => by
    rw [hbase_z j] at h
    have hdvd : 2 ∣ k + 2 * j.val := dvd_trans ⟨m, by omega⟩ ((hηroot.pow_eq_one_iff_dvd _).mp h)
    obtain ⟨a, ha⟩ := hkodd; obtain ⟨b, hb⟩ := hdvd; omega
  have hprodz : ∏ j : Fin n, BetheAnsatz.z (Bethe.discreteBaseSolution N n j) = 1 := by
    have hsum : ∑ j : Fin n, Bethe.discreteBaseSolution N n j = 0 := by
      have hpS := Bethe.discreteBaseSolution_mem_S_n hNpos (by omega : 2 * n ≤ N)
      have h1 : ∑ j : Fin n, Bethe.discreteBaseSolution N n j = ∑ j : Fin n, Bethe.discreteBaseSolution N n (Fin.rev j) :=
        (Equiv.sum_comp (Function.Involutive.toPerm Fin.rev Fin.rev_rev) _).symm
      have h2 : ∑ j : Fin n, Bethe.discreteBaseSolution N n (Fin.rev j) = -∑ j : Fin n, Bethe.discreteBaseSolution N n j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => hpS.2.2 j
      linarith
    unfold BetheAnsatz.z; rw [← Complex.exp_sum, ← Finset.mul_sum]; norm_cast; rw [hsum]; simp
  have hcontL : ∀ j : Fin n, Tendsto (fun ε => normL ε (p ε j)) (𝓝 0)
      (𝓝 (BetheAnsatz.z (p 0 j) / (1 - BetheAnsatz.z (p 0 j)))) := fun j => by
    have hZ : Tendsto (fun ε => BetheAnsatz.z (p ε j)) (𝓝 0) (𝓝 (BetheAnsatz.z (p 0 j))) :=
      (by unfold BetheAnsatz.z; fun_prop : Continuous BetheAnsatz.z).continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hp)
    have h1 := ((by fun_prop : Continuous fun ε : ℝ => ((-ε / 2 : ℝ) : ℂ)).continuousAt.tendsto).add
      (((by fun_prop : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ)).continuousAt.tendsto).mul
        (hZ.div (tendsto_const_nhds.sub hZ) (sub_ne_zero.mpr (by rw [hp0]; exact (hz_ne1 j).symm))))
    simpa [normL, div_eq_mul_inv, mul_assoc] using h1
  have hcontM : ∀ j : Fin n, Tendsto (fun ε => normM ε (p ε j)) (𝓝 0)
      (𝓝 (-1 / (1 - BetheAnsatz.z (p 0 j)))) := fun j => by
    have hZ : Tendsto (fun ε => BetheAnsatz.z (p ε j)) (𝓝 0) (𝓝 (BetheAnsatz.z (p 0 j))) :=
      (by unfold BetheAnsatz.z; fun_prop : Continuous BetheAnsatz.z).continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hp)
    have h1 := ((by fun_prop : Continuous fun ε : ℝ => ((-ε / 2 : ℝ) : ℂ)).continuousAt.tendsto).sub
      (((by fun_prop : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ)).continuousAt.tendsto).div
        (tendsto_const_nhds.sub hZ) (sub_ne_zero.mpr (by rw [hp0]; exact (hz_ne1 j).symm)))
    simpa [normM, neg_div] using h1
  have hlim : Tendsto (fun ε => normRegEig ε (p ε)) (𝓝 0)
      (𝓝 ((2 : ℂ) / ∏ j : Fin n, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)))) := by
    have h := (tendsto_finsetProd Finset.univ fun j _ => hcontL j).add (tendsto_finsetProd Finset.univ fun j _ => hcontM j)
    rw [hp0] at h
    unfold normRegEig; convert h using 2
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, hprodz, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hn.neg_one_pow]; ring
  have htotal : ∏ i ∈ Finset.range m, (1 - η ^ (k + 2 * i)) = 2 := by
    have hα : (η ^ k) ^ m = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hηm, hkodd.neg_one_pow]
    have heval := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hζroot (α := η ^ k) (a := -1) (by omega) hα)
    norm_num [Polynomial.eval_prod] at heval
    trans (∏ i ∈ Finset.range m, (1 - (η ^ 2) ^ i * η ^ k))
    · refine Finset.prod_congr rfl fun i _ => ?_; rw [← pow_mul, ← pow_add, add_comm]
    · exact heval.symm
  have hden : ∏ j : Fin n, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) =
      ∏ i ∈ Finset.range n, (1 - η ^ (k + 2 * i)) := by
    simp_rw [hbase_z]; exact Fin.prod_univ_eq_prod_range (fun i => 1 - η ^ (k + 2 * i)) n
  have hmCast : (m : ℝ) = (n : ℝ) + 2 * r := by dsimp [m]; push_cast; rfl
  have hcomp : ∏ j ∈ Finset.range (2 * r), (1 - η ^ (k + 2 * (n + j))) =
      (2 ^ r : ℂ) * ∏ j ∈ Finset.range r, ((1 + Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((n : ℝ) + 2 * r))) : ℂ) := by
    rw [← cyclotomic_complement_product n r hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show k + 2 * (n + j) = 2 * m + (n + 1 + 2 * j) by dsimp [k, m]; omega, pow_add, hηroot.pow_eq_one, one_mul]
    dsimp [η]; rw [← Complex.exp_nat_mul]; congr 2; rw [← hmCast]; push_cast; field_simp [hmR]
  have hval : (2 : ℂ) / ∏ j : Fin n, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) =
      (pfRoot (infinityBlock N n) : ℂ) := by
    rw [pfRoot_infinityBlock_value hnpos hN, hden]
    have hne : (∏ i ∈ Finset.range n, (1 - η ^ (k + 2 * i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => by
        rw [← hbase_z ⟨i, Finset.mem_range.mp hi⟩]; exact sub_ne_zero.mpr (hz_ne1 _).symm
    have hsplit : (∏ i ∈ Finset.range n, (1 - η ^ (k + 2 * i))) * ∏ j ∈ Finset.range (2 * r), (1 - η ^ (k + 2 * (n + j))) = 2 := by
      rw [← Finset.prod_range_add]; exact htotal
    rw [← hsplit, mul_div_cancel_left₀ _ hne, hcomp]; push_cast; rfl
  rwa [hval] at hlim

private lemma normZeroEig_tendsto_pfRoot {N n q r : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hnpos : 0 < n) (hnq : n + 1 = 2 * q) (hN : N = 2 * (n + r)) :
    Tendsto (fun ε => normZeroEig N ε (p ε) ⟨q - 1, by omega⟩) (𝓝 0) (𝓝 (pfRoot (infinityBlock N n) : ℂ)) := by
  let l : Fin n := ⟨q - 1, by omega⟩
  let m : ℕ := n + 2 * r
  have hNm : N - n = m := by dsimp [m]; omega
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  let η : ℂ := Complex.exp (Real.pi * I / (m : ℂ))
  let ζ : ℂ := η ^ 2
  have hηroot : IsPrimitiveRoot η (2 * m) := by
    rw [show η = Complex.exp (2 * Real.pi * I / ((2 * m : ℕ) : ℂ)) by dsimp [η]; congr 1; push_cast; field_simp [hmR]]
    exact Complex.isPrimitiveRoot_exp (2 * m) (by omega)
  have hζroot : IsPrimitiveRoot ζ m := hηroot.pow (by omega) (by omega)
  let s : ℕ := m + 1 - q
  have hbase_z : ∀ j : Fin n, BetheAnsatz.z (Bethe.discreteBaseSolution N n j) = ζ ^ (s + j.val) := fun j => by
    rw [base_z_eq_halfRoot_zpow (by omega) j, hNm]
    have h1 : (2 * (j.val : ℤ) + 1 - (n : ℤ)) = 2 * (((s + j.val : ℕ) : ℤ) - (m : ℤ)) := by dsimp [s, m]; omega
    rw [h1, _root_.zpow_mul, show η ^ (2 : ℤ) = ζ by norm_cast, zpow_sub₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)),
      zpow_natCast, zpow_natCast, hζroot.pow_eq_one, div_one]
  have hz_ne1 : ∀ j ∈ Finset.univ.erase l, BetheAnsatz.z (Bethe.discreteBaseSolution N n j) ≠ 1 := fun j hj h => by
    have hjl : j.val ≠ q - 1 := fun hv => (Finset.ne_of_mem_erase hj) (Fin.ext hv)
    rw [hbase_z j] at h
    have hdvd := (hζroot.pow_eq_one_iff_dvd _).mp h
    have hlt1 : 0 < s + j.val := by dsimp [s, m]; omega
    have hlt2 : s + j.val < 2 * m := by dsimp [s, m]; omega
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by nlinarith
    have : s + j.val = m := by rw [ht, ht1, mul_one]
    dsimp [s, m] at this; omega
  have hcontM : ∀ j ∈ Finset.univ.erase l, Tendsto (fun ε => normM ε (p ε j)) (𝓝 0)
      (𝓝 (-1 / (1 - BetheAnsatz.z (p 0 j)))) := fun j hj => by
    have hZ : Tendsto (fun ε => BetheAnsatz.z (p ε j)) (𝓝 0) (𝓝 (BetheAnsatz.z (p 0 j))) :=
      (by unfold BetheAnsatz.z; fun_prop : Continuous BetheAnsatz.z).continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hp)
    have h1 := ((by fun_prop : Continuous fun ε : ℝ => ((-ε / 2 : ℝ) : ℂ)).continuousAt.tendsto).sub
      (((by fun_prop : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ)).continuousAt.tendsto).div
        (tendsto_const_nhds.sub hZ) (sub_ne_zero.mpr (by rw [hp0]; exact (hz_ne1 j hj).symm)))
    simpa [normM, neg_div] using h1
  have hcontD : ∀ j ∈ Finset.univ.erase l, Tendsto (fun ε => dCorr ε (p ε j)) (𝓝 0) (𝓝 0) := fun j _ => by
    have hpj : ContinuousAt (fun ε => p ε j) 0 := (continuous_apply j).continuousAt.comp hp
    have hc : ContinuousAt (fun ε => dCorr ε (p ε j)) 0 := by
      unfold dCorr; fun_prop (disch := norm_num)
    simpa [dCorr] using hc.tendsto
  have hlim : Tendsto (fun ε => normZeroEig N ε (p ε) l) (𝓝 0)
      (𝓝 ((m : ℂ) / ∏ j ∈ Finset.univ.erase l, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)))) := by
    have hsum : Tendsto (fun ε => ∑ j ∈ Finset.univ.erase l, (-1 + dCorr ε (p ε j))) (𝓝 0)
        (𝓝 (∑ _j ∈ Finset.univ.erase l, ((-1 : ℝ) + 0))) :=
      tendsto_finsetSum (Finset.univ.erase l) fun j hj => (tendsto_const_nhds (x := (-1 : ℝ))).add (hcontD j hj)
    have hsumC : Tendsto (fun ε => ((N : ℝ) : ℂ) - 1 + (∑ j ∈ Finset.univ.erase l, (-1 + dCorr ε (p ε j)) : ℝ)) (𝓝 0)
        (𝓝 (((N : ℝ) : ℂ) - 1 + (∑ _j ∈ Finset.univ.erase l, ((-1 : ℝ) + 0) : ℝ))) :=
      (tendsto_const_nhds (x := ((N : ℝ) : ℂ) - 1)).add (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum)
    have hfac := ((by fun_prop : Continuous fun ε : ℝ => ((-ε : ℝ) : ℂ)).continuousAt.tendsto).add
      (((by fun_prop : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ)).continuousAt.tendsto).mul hsumC)
    have hprod := tendsto_finsetProd (Finset.univ.erase l) fun j hj => hcontM j hj
    have h := hfac.mul hprod; rw [hp0] at h
    unfold normZeroEig; convert h using 1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_univ, Fintype.card_fin, (show Even (n - 1) from ⟨q - 1, by omega⟩).neg_one_pow,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    have hmC : (m : ℂ) = (N : ℂ) - 1 + ((n - 1 : ℕ) : ℂ) * (-1) := by
      rw [Nat.cast_sub hnpos]; dsimp [m]; rw [hN]; push_cast; ring
    simp [hmC, div_eq_mul_inv]
  let g : ℕ → ℂ := fun i => if i = q - 1 then 1 else 1 - ζ ^ (s + i)
  have hden : ∏ j ∈ Finset.univ.erase l, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) =
      ∏ i ∈ Finset.range n, g i := by
    rw [← Fin.prod_univ_eq_prod_range g n, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [g, l, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j.val ≠ q - 1 := fun hv => (Finset.ne_of_mem_erase hj) (Fin.ext hv)
    simp [hne, hbase_z j]
  have htotal : (∏ i ∈ Finset.range n, g i) * ∏ j ∈ Finset.range (2 * r), (1 - ζ ^ (q + j)) = (m : ℂ) := by
    have h1 : ∏ i ∈ Finset.range n, g i =
        (∏ i ∈ Finset.range (q - 1), (1 - ζ ^ (s + i))) * ∏ i ∈ Finset.range (n - q), (1 - ζ ^ (i + 1)) := by
      have hpre : ∏ i ∈ Finset.range (q - 1), g i = ∏ i ∈ Finset.range (q - 1), (1 - ζ ^ (s + i)) :=
        Finset.prod_congr rfl fun i hi => by simp [g, show i ≠ q - 1 by have := Finset.mem_range.mp hi; omega]
      have hpost : ∏ i ∈ Finset.range (n - q), g (q + i) = ∏ i ∈ Finset.range (n - q), (1 - ζ ^ (i + 1)) :=
        Finset.prod_congr rfl fun i _ => by
          have hexp : s + (q + i) = m + (i + 1) := by dsimp [s, m]; omega
          simp only [g, show q + i ≠ q - 1 by omega, ↓reduceIte]; rw [hexp, pow_add, hζroot.pow_eq_one, one_mul]
      have hq_prod : ∏ i ∈ Finset.range q, g i = ∏ i ∈ Finset.range (q - 1), (1 - ζ ^ (s + i)) := by
        rw [show q = (q - 1) + 1 by omega, Finset.prod_range_succ, hpre]; simp [g]
      conv_lhs => rw [show n = q + (n - q) by omega, Finset.prod_range_add]
      rw [hq_prod, hpost]
    have h2 : (∏ i ∈ Finset.range (n - q), (1 - ζ ^ (i + 1))) *
        (∏ j ∈ Finset.range (2 * r), (1 - ζ ^ (q + j))) *
        (∏ i ∈ Finset.range (q - 1), (1 - ζ ^ (s + i))) = ∏ i ∈ Finset.range (m - 1), (1 - ζ ^ (i + 1)) := by
      rw [show m - 1 = (n - q) + 2 * r + (q - 1) by dsimp [m]; omega, Finset.prod_range_add, Finset.prod_range_add]
      congr 1
      · congr 1; refine Finset.prod_congr rfl fun j _ => by congr 2; omega
      · refine Finset.prod_congr rfl fun i _ => by congr 2; dsimp [s, m]; omega
    have hord : ∏ i ∈ Finset.range (m - 1), (1 - ζ ^ (i + 1)) = (m : ℂ) := by
      have hζ' : IsPrimitiveRoot ζ (m - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have h := hζ'.prod_one_sub_pow_eq_order
      norm_cast at h; rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    rw [h1, ← hord, ← h2]; ring
  have hmCast : (m : ℝ) = (n : ℝ) + 2 * r := by dsimp [m]; push_cast; rfl
  have hcomp : ∏ j ∈ Finset.range (2 * r), (1 - ζ ^ (q + j)) =
      (2 ^ r : ℂ) * ∏ j ∈ Finset.range r, ((1 + Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((n : ℝ) + 2 * r))) : ℂ) := by
    rw [← cyclotomic_complement_product n r hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [ζ, η]; rw [← pow_mul, ← Complex.exp_nat_mul]; congr 2
    rw [show 2 * (q + j) = n + 1 + 2 * j by omega, ← hmCast]; push_cast; field_simp [hmR]
  have hval : (m : ℂ) / ∏ j ∈ Finset.univ.erase l, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) =
      (pfRoot (infinityBlock N n) : ℂ) := by
    rw [pfRoot_infinityBlock_value hnpos hN, hden]
    have hne : (∏ i ∈ Finset.range n, g i) ≠ 0 := by
      rw [← hden]; exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hz_ne1 j hj).symm
    rw [← htotal, mul_div_cancel_left₀ _ hne, hcomp]; push_cast; rfl
  rwa [hval] at hlim

/-! ### Part 5: Analyticity, Bethe ansatz restriction, and main Corollary 3.4 -/

private lemma discreteBetheEquation_to_betheEquations {Δ : ℝ} {N n : ℕ} (p : Fin n → ℝ)
    (hBE : Bethe.DiscreteBetheEquation Δ N n p) : BetheAnsatz.BetheEquations N Δ p := fun j => by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hphase : Complex.exp (I * ((2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) : ℂ)) = (-1 : ℂ) ^ (n - 1) := by
    rw [show I * ((2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) : ℂ) =
        ((j.val : ℤ) : ℂ) * (2 * Real.pi * I) + ((n - 1 : ℕ) : ℂ) * (-(Real.pi * I)) by
          unfold Bethe.discreteBetheIndex; push_cast [Nat.cast_sub hn]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [show I * (N : ℂ) * (p j : ℂ) = I * (((N : ℝ) * p j : ℝ) : ℂ) by push_cast; ring, hBE j,
    show I * ((2 * Real.pi * Bethe.discreteBetheIndex n j - ∑ k, Bethe.theta Δ (p j) (p k) : ℝ) : ℂ) =
      I * ((2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) : ℂ) + -(I * ((∑ k, Bethe.theta Δ (p j) (p k) : ℝ) : ℂ)) by
        push_cast; ring,
    Complex.exp_add, hphase]

private lemma restrict_full_eigen {N n : ℕ} {c Δ : ℝ} {p : Fin n → ℝ} {μ : ℂ}
    (hfull : (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ BetheAnsatz.betheVector Δ p =
      μ • BetheAnsatz.betheVector Δ p) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ BetheAnsatz.blockWave Δ p = μ • BetheAnsatz.blockWave Δ p := by
  classical
  ext x; have hx := congrFun hfull x.1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : Finset (Fin N) => y.card = n)] at hx
  have h0 : ∑ y : {y : Finset (Fin N) // y.card ≠ n},
      ((transferMatrix N c).map (algebraMap ℝ ℂ)) x.1 y.1 * BetheAnsatz.betheVector Δ p y.1 = 0 :=
    Finset.sum_eq_zero fun y _ => by simp [BetheAnsatz.betheVector_eq_zero Δ p y.2]
  rw [h0, add_zero] at hx
  have h1 : ∀ y : State N n, BetheAnsatz.betheVector Δ p y.1 = BetheAnsatz.blockWave Δ p y := fun y => by
    simp [BetheAnsatz.betheVector, BetheAnsatz.extendByZero, BetheAnsatz.blockWave, y.2]
  simp_rw [h1] at hx
  simpa [transferBlock] using hx

/-- For odd particle number, the fixed middle index is the unique zero momentum. -/
theorem cor34_odd_S_n_center_zero {n q : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ Bethe.S_n n) (hnq : n + 1 = 2 * q) :
    p ⟨q - 1, by omega⟩ = 0 := by
  have hrev : Fin.rev (⟨q - 1, by omega⟩ : Fin n) = ⟨q - 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
  have hs := hp.2.2 ⟨q - 1, by omega⟩; rw [hrev] at hs; linarith

private lemma exists_regular_cutoff {n : ℕ} {d₀ d₁ : ℝ} {p : ℝ → Fin n → ℝ} (S : Finset (Fin n))
    (hd₀ : d₀ < d₁) (hpAnalytic : AnalyticOnNhd ℝ p (Iio d₁))
    (hp : ∀ d ≤ d₀, p d ∈ Bethe.S_n n) (hS : ∀ d ≤ d₀, ∀ j ∈ S, p d j ≠ 0) :
    ∃ d₂, d₀ < d₂ ∧ d₂ < d₁ ∧ ∀ d < d₂, ∀ j ∈ S, p d j ∈ Ioo (-Real.pi) Real.pi ∧ p d j ≠ 0 := by
  have hnear : ∀ᶠ d in 𝓝 d₀, ∀ j ∈ S, p d j ∈ Ioo (-Real.pi) Real.pi ∧ p d j ≠ 0 :=
    Filter.eventually_all_finset S |>.2 fun j hj =>
      have hc : ContinuousAt (fun d => p d j) d₀ := (continuous_apply j).continuousAt.comp (hpAnalytic d₀ hd₀).continuousAt
      (hc.eventually (isOpen_Ioo.mem_nhds ((hp d₀ le_rfl).1 j))).and (hc.eventually_ne (hS d₀ le_rfl j hj))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min ((d₀ + d₁) / 2) (d₀ + δ / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), fun d hd j hj => ?_⟩
  by_cases hle : d ≤ d₀
  · exact ⟨(hp d hle).1 j, hS d hle j hj⟩
  · exact hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [lt_of_lt_of_le hd (min_le_right _ _)])) j hj

private lemma analyticAt_ofReal {f : ℝ → ℝ} {d : ℝ} (hf : AnalyticAt ℝ f d) :
    AnalyticAt ℝ (fun t => (f t : ℂ)) d := (Complex.ofRealCLM.analyticAt _).comp hf

private lemma analyticAt_normLM {n : ℕ} {d d₁ : ℝ} {p : ℝ → Fin n → ℝ}
    (hd₁ : d₁ < -1) (hpAnalytic : AnalyticOnNhd ℝ p (Iio d₁)) (hd : d < d₁)
    (j : Fin n) (hrange : p d j ∈ Ioo (-Real.pi) Real.pi) (hne0 : p d j ≠ 0) :
    AnalyticAt ℝ (fun t => normL (1 / t) (p t j)) d ∧ AnalyticAt ℝ (fun t => normM (1 / t) (p t j)) d := by
  have hd0 : d ≠ 0 := by linarith
  have hpj : AnalyticAt ℝ (fun t => p t j) d :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt (p d)).comp (hpAnalytic d hd)
  have hZ : AnalyticAt ℝ (fun t => BetheAnsatz.z (p t j)) d := by
    unfold BetheAnsatz.z
    exact ((analyticAt_id.cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_const.mul (analyticAt_ofReal hpj)))
  have hden_ne : 1 - BetheAnsatz.z (p d j) ≠ 0 := sub_ne_zero.mpr <| fun h => hne0 <| by
    have hargs := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := I * (p d j : ℂ)) (y := 0)
      (by simp [hrange.1]) (by simp [hrange.2.le]) (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
      (by simpa [BetheAnsatz.z] using h.symm)
    simpa using congrArg Complex.im hargs
  have h1 : AnalyticAt ℝ (fun t : ℝ => ((-(1 / t) / 2 : ℝ) : ℂ)) d := analyticAt_ofReal (by fun_prop (disch := exact hd0))
  have h2 : AnalyticAt ℝ (fun t : ℝ => ((1 - 1 / t : ℝ) : ℂ)) d := analyticAt_ofReal (by fun_prop (disch := exact hd0))
  exact ⟨h1.add ((h2.mul hZ).div (analyticAt_const.sub hZ) hden_ne),
    h1.sub (h2.div (analyticAt_const.sub hZ) hden_ne)⟩

private lemma identify_by_analytic_continuation {N n : ℕ} {d₀ d₂ : ℝ} {G : ℝ → ℂ}
    (hn : n ≤ N) (hd₀₂ : d₀ < d₂) (hd₂ : d₂ < -1)
    (hG : AnalyticOnNhd ℝ G (Iio d₂))
    (hTail : ∀ᶠ d in atBot, (pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n) : ℂ) = G d) :
    pfRoot (transferBlock N (Real.sqrt (2 - 2 * d₀)) n) = (G d₀).re := by
  obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp hTail
  have hEq := AnalyticTools.analytic_eqOn_of_eqOn_open_preconnected
    (fun d hd => analyticAt_pfRoot_transferBlock hn (lt_trans hd hd₂))
    (fun d hd => (Complex.reCLM.analyticAt _).comp (hG d hd))
    isPreconnected_Iio isOpen_Iio (V := Iio (min d₀ b)) nonempty_Iio
    (fun d hd => lt_of_lt_of_le hd ((min_le_left _ _).trans hd₀₂.le))
    (fun d hd => by
      have h := congrArg Complex.re (hb d (le_of_lt (lt_of_lt_of_le hd (min_le_right _ _))))
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h)
  exact hEq hd₀₂

/-- The real Bethe eigenvalue `Λ(p)` in the two source formulas, selected by root parity. -/
noncomputable def cor34BetheLambda (N n : ℕ) (c : ℝ) (p : Fin n → ℝ) : ℝ := by
  classical
  exact if he : Even n then
    2 * ∏ j : Fin n, ‖BetheAnsatz.M c (BetheAnsatz.z (p j))‖
  else
    let q : ℕ := n / 2 + 1
    let l : Fin n := ⟨q - 1, by
      have ho : Odd n := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := ho
      omega
    ⟩
    (2 + c ^ 2 * ((N : ℝ) - 1) + c ^ 2 *
      ∑ j ∈ Finset.univ.erase l,
        deriv (fun t => Bethe.theta (BetheAnsatz.anisotropy c) t (p j)) 0) *
      ∏ j ∈ Finset.univ.erase l, ‖BetheAnsatz.M c (BetheAnsatz.z (p j))‖

private lemma betheAnsatz_even {N n : ℕ} {c : ℝ} (hc : 2 < c) (hn : Even n) (p : Fin n → ℝ)
    (hrange : ∀ j, p j ∈ Ioo (-Real.pi) Real.pi) (hnz : ∀ j, p j ≠ 0)
    (hBA : BetheAnsatz.BetheEquations N (BetheAnsatz.anisotropy c) p) :
    (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ BetheAnsatz.betheVector (BetheAnsatz.anisotropy c) p =
      BetheAnsatz.eigenvalueRegular c p • BetheAnsatz.betheVector (BetheAnsatz.anisotropy c) p := by
  rcases n with _ | _ | m
  · exact BetheAnsatz.betheAnsatz_zero N c p
  · obtain ⟨k, hk⟩ := hn; omega
  · exact BetheAnsatz.betheAnsatz_regular hc p hrange hnz hBA

/-- Theorem 2.3 supplies a density-controlled Bethe state at `Δ₀`; Corollary 3.4 identifies its
real Bethe eigenvalue with the `r`-sector Perron root for every sufficiently large even `N`. -/
theorem cor34_final_exists_family_at_endpoint (r : ℕ) {d₀ : ℝ} (hd₀ : d₀ < -1) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
      let n := N / 2 - r
      ∃ hn : 0 < n, ∃ hs : 2 * n ≤ N, ∃ p : Fin n → ℝ,
        ∃ hp : p ∈ Bethe.S_n n,
        Bethe.DiscreteBetheEquation d₀ N n p ∧
        Bethe.densityNorm d₀ hd₀
          (fun x => Bethe.rootStepDensity N n p hp hn hs x - Bethe.rho d₀ x)
          (Bethe.rootStepDensity_error_bddAbove hd₀ _ hp hn hs) ≤ K / N ∧
        cor34BetheLambda N n (Real.sqrt (2 - 2 * d₀)) p =
          Lambda (Real.sqrt (2 - 2 * d₀)) N r := by
  obtain ⟨K, hK, N₀, hN₀, d₁, hd₀₁, hd₁, hfamily⟩ := Bethe.theorem23 r hd₀
  refine ⟨K, hK, N₀, hN₀, fun N hlarge hEvenN => ?_⟩
  let n : ℕ := N / 2 - r
  obtain ⟨hn, hs, p, hp, hBE, hpAnalytic, ⟨P, hPanalytic, hP0, hformula⟩, hDensity⟩ := hfamily N hlarge hEvenN
  obtain ⟨mN, hmN⟩ := hEvenN
  have hN : N = 2 * (n + r) := by dsimp [n]; omega
  have hNpos : 0 < N := by omega
  have hc0 : 2 < Real.sqrt (2 - 2 * d₀) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hinv_lt : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[<] 0) atBot := by
    simpa [one_div] using tendsto_inv_nhdsLT_zero
  have hε_small : ∀ᶠ ε : ℝ in 𝓝[<] 0,
      1 / ε ≤ d₀ ∧ 1 / ε < -1 - 32 * (n : ℝ) ^ 2 ∧ normBlockWave (N := N) ε (P ε) ≠ 0 :=
    (hinv_lt.eventually (Filter.eventually_le_atBot d₀)).and
      ((hinv_lt.eventually (Filter.eventually_lt_atBot _)).and
        ((eventually_normBlockWave_ne_zero hPanalytic.continuousAt hP0 hNpos hs).filter_mono nhdsWithin_le_nhds))
  have hscale_cancel : ∀ d < d₁, (((-2 * d : ℝ) : ℂ) ^ n) * (((-(1 / d) / 2 : ℝ) : ℂ) ^ n) = 1 := fun d hd => by
    rw [← mul_pow]; have hd0 : d ≠ 0 := by linarith
    have : ((-2 * d : ℝ) : ℂ) * ((-(1 / d) / 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp [hd0]
    rw [this, one_pow]
  have hrecip_atBot : Tendsto (fun d : ℝ => 1 / d) atBot (𝓝[<] (0 : ℝ)) := by
    simpa only [one_div] using tendsto_inv_atBot_nhdsLT_zero
  have hsm_blk : ∀ (ε : ℝ) (hε : ε < 0) (c : ℝ),
      (((-2 / ε : ℝ) ^ n)⁻¹ • transferBlock N c n).map (algebraMap ℝ ℂ) =
        (((-ε / 2 : ℝ) : ℂ) ^ n) • (transferBlock N c n).map (algebraMap ℝ ℂ) := fun ε hε c => by
    ext i j; simp [Matrix.map_apply]; left
    rw [← inv_pow]; congr 1; field_simp [hε.ne]
  have htail_of : ∀ (M : ℝ → (Fin n → ℝ) → ℂ),
      (∀ᶠ ε in 𝓝[<] 0, M ε (P ε) = (pfRoot (normBlock N n ε) : ℂ)) →
      ∀ᶠ d in atBot, (pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n) : ℂ) =
        (((-2 * d : ℝ) : ℂ) ^ n) * M (1 / d) (p d) := fun M hPF => by
    filter_upwards [hrecip_atBot.eventually hPF, Filter.eventually_lt_atBot (min d₀ (-1))] with d hε hlt
    have hd0 : d ≤ d₀ := (lt_of_lt_of_le hlt (min_le_left _ _)).le
    have hdneg : d < 0 := lt_trans (lt_of_lt_of_le hlt (min_le_right _ _)) (by norm_num)
    rw [← hformula d hd0, pfRoot_normBlock_eq (by omega) (one_div_neg.mpr hdneg),
      show 2 / (1 / d) = 2 * d by field_simp [hdneg.ne],
      show (-2 / (1 / d) : ℝ) = -2 * d by field_simp [hdneg.ne]] at hε
    rw [hε]; push_cast
    have hne : (-2 * (d : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show (-2 * d : ℝ) ≠ 0 by linarith))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  refine ⟨hn, hs, p d₀, hp d₀ le_rfl, hBE d₀ le_rfl, hDensity d₀ le_rfl, ?_⟩
  rcases Nat.even_or_odd n with hnEven | hnOdd
  · have hnz : ∀ d ≤ d₀, ∀ j ∈ Finset.univ, p d j ≠ 0 := fun d hd j _ hj => by
      have hrev : Fin.rev j = j := (hp d hd).2.1.injective (by rw [(hp d hd).2.2 j, hj, neg_zero])
      have hv := congrArg Fin.val hrev; simp only [Fin.val_rev] at hv; obtain ⟨k, hk⟩ := hnEven; omega
    obtain ⟨d₂, hd₀₂, hd₂₁, hreg⟩ := exists_regular_cutoff Finset.univ hd₀₁ hpAnalytic hp hnz
    let G : ℝ → ℂ := fun d => (((-2 * d : ℝ) : ℂ) ^ n) * normRegEig (1 / d) (p d)
    have hG_eq : ∀ d < d₁, G d = BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 * d)) (p d) := fun d hd => by
      have hε : 1 / d < 0 := one_div_neg.mpr (by linarith)
      dsimp [G]; rw [normRegEig_scale hε, show 2 / (1 / d) = 2 * d by field_simp [show d ≠ 0 by linarith],
        ← mul_assoc, hscale_cancel d hd, one_mul]
    have hG_an : AnalyticOnNhd ℝ G (Iio d₂) := fun d hd => by
      have hd1 := lt_trans hd hd₂₁
      have hsC : AnalyticAt ℝ (fun t : ℝ => (((-2 * t : ℝ) : ℂ) ^ n)) d := (analyticAt_ofReal (by fun_prop)).pow n
      exact hsC.mul ((Finset.analyticAt_fun_prod _ fun j _ =>
        (analyticAt_normLM hd₁ hpAnalytic hd1 j (hreg d hd j (Finset.mem_univ _)).1 (hreg d hd j (Finset.mem_univ _)).2).1).add
        (Finset.analyticAt_fun_prod _ fun j _ =>
          (analyticAt_normLM hd₁ hpAnalytic hd1 j (hreg d hd j (Finset.mem_univ _)).1 (hreg d hd j (Finset.mem_univ _)).2).2))
    have hPF_eps : ∀ᶠ ε in 𝓝[<] 0, normRegEig ε (P ε) = (pfRoot (normBlock N n ε) : ℂ) := by
      refine bethe_eigenbranch_eventually_pfRoot hn hs
        (normRegEig_tendsto_pfRoot hPanalytic.continuousAt hP0 hNpos hn hnEven hN) ?_
      filter_upwards [self_mem_nhdsWithin, hε_small] with ε (hε : ε < 0) ⟨hdle, _, hwave⟩
      refine ⟨normBlockWave ε (P ε), hwave, ?_⟩
      let c := Real.sqrt (2 - 2 / ε)
      have h2e : 2 / ε < -2 := by rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring]; linarith [lt_of_le_of_lt hdle hd₀]
      have hc : 2 < c := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have hcΔ : BetheAnsatz.anisotropy c = 1 / ε := by
        unfold BetheAnsatz.anisotropy; rw [Real.sq_sqrt (by linarith)]; ring
      have hPe : P ε = p (1 / ε) := by simpa [one_div_one_div] using (hformula (1 / ε) hdle).symm
      have hfull : (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ BetheAnsatz.betheVector (1 / ε) (P ε) =
          BetheAnsatz.eigenvalueRegular c (P ε) • BetheAnsatz.betheVector (1 / ε) (P ε) := by
        rw [← hcΔ]
        exact betheAnsatz_even hc hnEven (P ε) (fun j => (hPe ▸ hp (1 / ε) hdle).1 j)
          (fun j => hPe ▸ hnz (1 / ε) hdle j (Finset.mem_univ _))
          (by rw [hcΔ]; exact discreteBetheEquation_to_betheEquations _ (hPe ▸ hBE (1 / ε) hdle))
      have hblk := restrict_full_eigen hfull
      rw [normBlock_eq_scaled hε, normBlockWave_eq_scaled hε.ne, normRegEig_scale hε,
        hsm_blk ε hε c, Matrix.smul_mulVec, Matrix.mulVec_smul, hblk, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hid := identify_by_analytic_continuation (by omega) hd₀₂ (lt_trans hd₂₁ hd₁) hG_an (htail_of _ hPF_eps)
    rw [hG_eq d₀ hd₀₁, Bethe.ratio_eigenvalueRegular hc0 (hp d₀ le_rfl), Complex.ofReal_re] at hid
    simpa [cor34BetheLambda, hnEven, Lambda, n] using hid.symm
  · have hnotEven : ¬ Even n := Nat.not_even_iff_odd.mpr hnOdd
    let q : ℕ := n / 2 + 1
    have hnq : n + 1 = 2 * q := by obtain ⟨k, hk⟩ := hnOdd; dsimp [q]; omega
    let l : Fin n := ⟨q - 1, by omega⟩
    have hnz : ∀ d ≤ d₀, ∀ j ∈ Finset.univ.erase l, p d j ≠ 0 := fun d hd j hj hz =>
      (Finset.ne_of_mem_erase hj) ((hp d hd).2.1.injective (hz.trans (cor34_odd_S_n_center_zero (hp d hd) hnq).symm))
    obtain ⟨d₂, hd₀₂, hd₂₁, hreg⟩ := exists_regular_cutoff (Finset.univ.erase l) hd₀₁ hpAnalytic hp hnz
    let G : ℝ → ℂ := fun d => (((-2 * d : ℝ) : ℂ) ^ n) * normZeroEig N (1 / d) (p d) l
    have hG_eq : ∀ d < d₁, G d = BetheAnsatz.eigenvalueZero N (Real.sqrt (2 - 2 * d)) (p d) l := fun d hd => by
      have hd0 : d ≠ 0 := by linarith
      have hε : 1 / d < 0 := one_div_neg.mpr (by linarith)
      have hInv : 1 / (1 / d) < -1 := by rw [one_div_one_div]; linarith
      dsimp [G]; rw [normZeroEig_scale l hInv hε, show 2 / (1 / d) = 2 * d by field_simp [hd0],
        ← mul_assoc, hscale_cancel d hd, one_mul]
    have hG_an : AnalyticOnNhd ℝ G (Iio d₂) := fun d hd => by
      have hd1 := lt_trans hd hd₂₁
      have hd0 : d ≠ 0 := by linarith
      have hsC : AnalyticAt ℝ (fun t : ℝ => (((-2 * t : ℝ) : ℂ) ^ n)) d := (analyticAt_ofReal (by fun_prop)).pow n
      have hD : ∀ j ∈ Finset.univ.erase l, AnalyticAt ℝ (fun t => -1 + dCorr (1 / t) (p t j)) d := fun j _ => by
        have hpj : AnalyticAt ℝ (fun t => p t j) d :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt (p d)).comp (hpAnalytic d hd1)
        have hden : ((1 / d) * (1 + Real.cos (p d j)) - 2) ^ 2 + (1 / d) ^ 2 * Real.sin (p d j) ^ 2 ≠ 0 := by
          have hneg : (1 / d) * (1 + Real.cos (p d j)) - 2 < 0 := by
            have h1 : 1 / d < 0 := one_div_neg.mpr (by linarith)
            nlinarith [Real.neg_one_le_cos (p d j)]
          exact (add_pos_of_pos_of_nonneg (sq_pos_of_neg hneg) (by positivity)).ne'
        unfold dCorr; fun_prop (disch := first | exact hd0 | exact hden)
      have hpref : AnalyticAt ℝ (fun t => (((-(1 / t) : ℝ) : ℂ) + ((1 - 1 / t : ℝ) : ℂ) *
          ((N : ℝ) - 1 + ∑ j ∈ Finset.univ.erase l, (-1 + dCorr (1 / t) (p t j))))) d :=
        (analyticAt_ofReal (by fun_prop (disch := exact hd0))).add
          ((analyticAt_ofReal (by fun_prop (disch := exact hd0))).mul
            (analyticAt_const.add (analyticAt_ofReal (Finset.analyticAt_fun_sum _ hD))))
      exact hsC.mul (hpref.mul (Finset.analyticAt_fun_prod _ fun j hj =>
        (analyticAt_normLM hd₁ hpAnalytic hd1 j (hreg d hd j hj).1 (hreg d hd j hj).2).2))
    have hPF_eps : ∀ᶠ ε in 𝓝[<] 0, normZeroEig N ε (P ε) l = (pfRoot (normBlock N n ε) : ℂ) := by
      refine bethe_eigenbranch_eventually_pfRoot hn hs
        (normZeroEig_tendsto_pfRoot hPanalytic.continuousAt hP0 hn hnq hN) ?_
      filter_upwards [self_mem_nhdsWithin, hε_small] with ε (hε : ε < 0) ⟨hdle, hΔ_large, hwave⟩
      refine ⟨normBlockWave ε (P ε), hwave, ?_⟩
      let c := Real.sqrt (2 - 2 / ε)
      have h2e : 2 / ε < -2 := by rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring]; linarith [lt_of_le_of_lt hdle hd₀]
      have hc : 2 < c := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have hcΔ : BetheAnsatz.anisotropy c = 1 / ε := by
        unfold BetheAnsatz.anisotropy; rw [Real.sq_sqrt (by linarith)]; ring
      have hPe : P ε = p (1 / ε) := by simpa [one_div_one_div] using (hformula (1 / ε) hdle).symm
      have hpS : P ε ∈ Bethe.S_n n := hPe ▸ hp (1 / ε) hdle
      have hctr : P ε l = 0 := cor34_odd_S_n_center_zero hpS hnq
      have hfull : (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ BetheAnsatz.betheVector (1 / ε) (P ε) =
          BetheAnsatz.eigenvalueZero N c (P ε) l • BetheAnsatz.betheVector (1 / ε) (P ε) := by
        rcases BetheAnsatz.betheAnsatz_all hc hs (by rwa [hcΔ]) (P ε) (fun j => hpS.1 j) hpS.2.1.injective
            (by rw [hcΔ]; exact discreteBetheEquation_to_betheEquations _ (hPe ▸ hBE (1 / ε) hdle)) with
          ⟨hnz', _⟩ | ⟨l', hl', hfull'⟩
        · exact (hnz' l hctr).elim
        · have : l' = l := hpS.2.1.injective (hl'.trans hctr.symm)
          subst l'; simpa only [hcΔ] using hfull'
      have hblk := restrict_full_eigen hfull
      have hInv : 1 / ε < -1 := lt_of_le_of_lt hdle hd₀
      rw [normBlock_eq_scaled hε, normBlockWave_eq_scaled hε.ne, normZeroEig_scale l hInv hε,
        hsm_blk ε hε c, Matrix.smul_mulVec, Matrix.mulVec_smul, hblk, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hid := identify_by_analytic_continuation (by omega) hd₀₂ (lt_trans hd₂₁ hd₁) hG_an (htail_of (fun ε p => normZeroEig N ε p l) hPF_eps)
    rw [hG_eq d₀ hd₀₁, Bethe.ratio_eigenvalueZero hc0 (hp d₀ le_rfl) l (cor34_odd_S_n_center_zero (hp d₀ le_rfl) hnq),
      Complex.ofReal_re] at hid
    simpa [cor34BetheLambda, hnotEven, q, l, Lambda, n] using hid.symm

end PottsDiscontinuity.SixVertex
