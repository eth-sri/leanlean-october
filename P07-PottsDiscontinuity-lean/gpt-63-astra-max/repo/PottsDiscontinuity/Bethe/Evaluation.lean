module

public import PottsDiscontinuity.SixVertex.BethePerron

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.Bethe
open Real Finset Filter Topology Set BetheAnsatz SixVertex
open scoped Classical

variable {N n r : ℕ} {l c δ C : ℝ} {x : Fin n → ℝ}

lemma coupling_sq (hc : cosh l = -anisotropy c) : c^2 = (exp l+1)^2/exp l := by
  rw [cosh_eq,exp_neg,anisotropy] at hc
  have he := exp_pos l
  field_simp at hc ⊢
  linarith

lemma phase_z (a : ℝ) : z a = phase a := by rw [z,phase,mul_comm]

/-- Möbius form of the Bethe multiplier. -/
lemma log_M (hl : 0 < l) (hc : cosh l = -anisotropy c) {a : ℝ} (ha : a ∈ Ioo (-π) π) (ha' : a ≠ 0) :
    log ‖M c (z (kMap l a))‖ = regLog l a - logChord a := by
  let E : ℂ := ↑(exp l)
  let w := phase a
  have hw : w ≠ 1 := by
    intro he
    exact ha' (phase_inj ha ⟨by linarith [pi_pos],pi_pos⟩ (by simpa [w,phase] using he))
  have hE := one_lt_exp_iff.mpr hl
  have h1 : E-w ≠ 0 := ofReal_sub_ne_zero hE (by simp [w,phase])
  have h2 : E+1 ≠ 0 := by unfold E; exact_mod_cast (show exp l+1 ≠ 0 by positivity)
  have h3 : E ≠ 0 := by unfold E; exact_mod_cast (exp_pos l).ne'
  have hw' := sub_ne_zero.mpr hw.symm
  have hm : M c (z (kMap l a)) = E * ((exp (-(2*l)):ℂ)*w-1)/(1-w) := by
    have hk : z (kMap l a) = (E*w-1)/(E-w) := by rw [z,exp_I_mul_kMap_unit hl]; unfold w phase E;rw [mul_comm Complex.I]
    have he : 1 - (E*w-1)/(E-w) = (E+1)*(1-w)/(E-w) := by field_simp;ring
    rw [M,hk,he,← Complex.ofReal_pow,coupling_sq hc,← exp_twice,exp_neg]
    simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_inv]
    unfold E at *
    field_simp; ring
  have h4 : (exp (-(2*l)):ℂ)*w-1 ≠ 0 := sub_ne_zero.mpr (by
    intro he;have : exp (-(2*l)) = 1 := by simpa only [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _),show ‖w‖ = 1 by simp [w,phase],mul_one,norm_one] using congrArg norm he
    linarith [exp_lt_one_iff.mpr (show -(2*l) < 0 by linarith)])
  rw [hm,norm_div,norm_mul,log_div (mul_ne_zero (norm_ne_zero_iff.mpr h3) (norm_ne_zero_iff.mpr h4))
    (norm_ne_zero_iff.mpr hw'),log_mul (norm_ne_zero_iff.mpr h3) (norm_ne_zero_iff.mpr h4),norm_sub_rev (1:ℂ) w]
  simp [E,regLog,logChord,w]

lemma kernel_zero (ht : |δ| < 1) : kernel δ 0 = (1+δ)/(1-δ) := by
  have h1 := (abs_lt.mp ht).2
  rw [kernel,cos_zero,mul_one,show 1-2*δ+δ^2=(1-δ)^2 by ring]
  field_simp;ring

/-- The exceptional prefactor at a zero momentum is the local mesh size
correction, multiplied by the regular part of the multiplier. -/
lemma central (hl : 0 < l) (hc : cosh l = -anisotropy c) (h : Fit N n r)
    {i : Fin n} (hi : x i = 0) :
    2 + c^2 * ((N:ℝ)-1) + c^2 * ∑ j ∈ univ.erase i,
        deriv (fun s => theta (anisotropy c) s (kMap l (x j))) 0 =
      (↑(N-n:ℕ):ℝ) * deriv (countMap N x (exp (-l))) 0 * exp (regLog l 0) := by
  let t := exp (-l)
  have ht : t < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht' : |t| < 1 := by rwa [abs_of_pos (exp_pos _)]
  have h2 : t^2 < 1 := pow_lt_one₀ (exp_pos _).le ht (by decide)
  let U := exp l * (1-t^2)
  have hu : exp (regLog l 0) = U := by
    rw [regLog,exp_add,← exp_twice,show phase 0 = 1 by simp [phase],mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,abs_of_neg (sub_neg.mpr h2),neg_sub,Real.exp_log (sub_pos.mpr h2)]
  have hc₁ : U * kernel t 0 = c^2 := by
    rw [kernel_zero ht',coupling_sq hc,← mul_div_assoc,div_eq_iff (sub_pos.mpr ht).ne']
    unfold U t
    have he := one_lt_exp_iff.mpr hl
    rw [exp_neg];field_simp;ring
  have hc₂ : U * kernel (t^2) 0 = c^2 - 2 := by
    rw [kernel_zero (sq_param ht'),coupling_sq hc,← mul_div_assoc,div_eq_iff (sub_pos.mpr h2).ne']
    unfold U
    unfold t; rw [exp_neg]; field_simp; ring
  have hd (j) : c^2 * deriv (fun s => theta (anisotropy c) s (kMap l (x j))) 0 =
      -(U * kernel (t^2) (0-x j)) := by
    have hd := deriv_theta_left_kMap hl hc 0 (x j)
    rw [kMap_zero,← kernel_eq_Xi,← kernel_eq_Xi,← exp_twice] at hd
    have hp : 0 < kernel t 0 := by unfold t;rw [kernel_eq_Xi];exact Xi_pos hl _
    rw [hd,← hc₁]
    change _ * (-kernel (t^2) (0-x j) / kernel t 0) = _
    field_simp
  rw [hu,deriv_countMap N x (exp_pos _).le ht,slopeMap,superpose,mul_div_cancel₀ _ h.mpos.ne',mul_sum]
  simp_rw [hd]
  change _ = (↑N * kernel t 0 - ∑ j, kernel (t^2) (0 - x j)) * U
  rw [sum_neg_distrib,← mul_sum,← sum_erase_add _ _ (mem_univ i),hi,sub_zero]
  linarith [congrArg ((N:ℝ)*·) hc₁]

lemma log_eigenvalue (hl : 0 < l) (hc : 2 < c) (hc' : cosh l = -anisotropy c)
    (h : Roots N n r (exp (-l)) δ C x) :
    log (cor34BetheLambda N n c (kMap l ∘ x)) = log (if Even (N-n) then 2 else (↑(N-n:ℕ):ℝ)) +
      ∑ i, regularized (regLog l) (countMap N x (exp (-l))) (x i) := by
  let D := countMap N x (exp (-l))
  have h0 : D 0 = 0 := count_zero h.sym
  have hm (j) : ‖M c (z (kMap l (x j)))‖ ≠ 0 := norm_ne_zero_iff.mpr (ratio_M_ne_zero hc _)
  have he (s : Finset (Fin n)) (hs : ∀ j ∈ s, x j ≠ 0) :
      log (∏ j ∈ s, ‖M c (z (kMap l (x j)))‖) = ∑ j ∈ s, regularized (regLog l) D (x j) := by
    rw [Real.log_prod (fun i _ => hm i)]
    exact sum_congr rfl fun i hi => (log_M hl hc' (h.interior i) (hs i hi)).trans
      (regularized_eq h.circ h0 (h.mem i) (hs i hi)).symm
  simp only [show Even (N-n) = Even n from propext (by rw [h.diff, Nat.even_iff,Nat.even_iff];omega)]
  unfold cor34BetheLambda
  simp only [Function.comp_apply]
  split
  next hn =>
    have hnz (j) : x j ≠ 0 := by
      intro hj
      have hrev : j.rev = j := h.strict.injective (by simp [h.sym j,hj])
      grind
    rw [Real.log_mul (by norm_num) (prod_ne_zero_iff.mpr (fun j _ => hm j)),he _ (fun j _ => hnz j)]
  next hn =>
    let i : Fin n := ⟨n/2+1-1,by grind⟩
    have hi : x i = 0 := by
      have hr : i.rev = i := by unfold i;grind
      have := h.sym i
      rw [hr] at this;linarith
    have hne (j) (hj : j ∈ univ.erase i) : x j ≠ 0 := fun hj' =>
      (mem_erase.mp hj).1 (h.strict.injective (hj'.trans hi.symm))
    have hd : 0 < deriv D 0 := h.circ.pos.trans_le (h.circ.lower 0 zero_band)
    rw [central hl hc' h.toFit hi,
      Real.log_mul (mul_ne_zero (mul_pos h.mpos hd).ne' (exp_pos _).ne') (prod_ne_zero_iff.mpr (fun j _ => hm j)),
      Real.log_mul (mul_pos h.mpos hd).ne' (exp_pos _).ne',Real.log_exp,Real.log_mul h.mpos.ne' hd.ne',he _ hne,
      ← sum_erase_add _ _ (mem_univ i),hi,regularized_zero h0]
    ring

open intervalIntegral
open MeasureTheory (volume)

lemma kernel_sym (u a b : ℝ) : kernel u (a-b) = kernel u (b-a) := by
  rw [← neg_sub,kernel,kernel,cos_neg]

lemma count_integral (hl : 0 < l) (h : Fit N n r) (x : Fin n → ℝ) :
    (↑(N-n:ℕ):ℝ) / (2*π) * (∫ y in (-π)..π, weight l y * deriv (countMap N x (exp (-l))) y) =
      N * avg (exp (-l)) (weight l) 0 - ∑ i, avg (exp (-(2*l))) (weight l) (x i) := by
  let t := exp (-l)
  have ht : t < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht' : |t| < 1 := by rwa [abs_of_pos (exp_pos _)]
  let g i y := kernel (t^2) (x i-y) * weight l y
  have hg (i) : IntervalIntegrable (g i) volume (-π) π := by
    refine (weight_ii hl).continuousOn_mul ?_
    exact ((kernel_cont (sq_param ht')).comp (show Continuous fun y => x i-y by fun_prop)).continuousOn
  let f y := kernel t (0-y) * weight l y
  have hf : IntervalIntegrable f volume (-π) π := by
    refine (weight_ii hl).continuousOn_mul ?_
    exact ((kernel_cont ht').comp (show Continuous fun y : ℝ => 0-y by fun_prop)).continuousOn
  have he (y) : weight l y * deriv (countMap N x (exp (-l))) y =
      (N * f y - ∑ i, g i y) / (↑(N-n:ℕ):ℝ) := by
    rw [deriv_countMap N x (exp_pos _).le ht,slopeMap,superpose,mul_div_assoc']
    simp only [f,g,← sum_mul,kernel_sym _ _ y,sub_zero]
    change _ = ((N:ℝ)*(kernel t y * weight l y)-(∑ i, kernel (t^2) (y-x i))*weight l y) / _
    unfold t;ring
  simp_rw [he]
  have hg' : IntervalIntegrable (fun y => ∑ i, g i y) volume (-π) π := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ (fun i _ => hg i)
  rw [integral_div,integral_sub (hf.const_mul _) hg',integral_const_mul,integral_finsetSum (fun i _ => hg i)]
  have := h.mpos
  simp only [avg,← exp_twice,← mul_sum]
  unfold f g t
  field_simp

/-- A common bulk term and the contribution of the unoccupied counting grid.
The regularized quadrature accounts for both possible parities. -/
lemma evaluation (hl : 0 < l) (hc : 2 < c) (hc' : cosh l = -anisotropy c) (r : ℕ) :
    ∃ δ C K : ℝ, ∀ᶠ N : ℕ in atTop, Even N →
      let n := N/2-r
      ∃ D G, CircleMap D δ C ∧ D 0 = 0 ∧ (∀ y ∈ band, G y ∈ band ∧ D (G y) = y) ∧
        Fit N n r ∧ |log (Lambda c N r) - N*avg (exp (-l)) (weight l) 0 +
        holes (N-n) n r G (regularized (dressed l) D)| ≤ K/(↑(N-n:ℕ):ℝ) := by
  obtain ⟨δ,C,hf⟩ := perron_bethe r hl hc hc'
  obtain ⟨K,hq⟩ := regularized_quadrature (f:=dressed l) (fun x _ => dressed_analytic hl x) δ C
  refine ⟨δ,C,K,?_⟩
  filter_upwards [hf] with N hf hN
  obtain ⟨x,h,he⟩ := hf hN
  let D := countMap N x (exp (-l))
  have h0 : D 0 = 0 := count_zero h.sym
  obtain ⟨G,hG,hG'⟩ := h.circ.pre
  refine ⟨D,G,h.circ,h0,hG,h.toFit,?_⟩
  have hi := hq h.circ h0 h.smooth (Nat.sub_pos_of_lt h.lt) G hG
  rw [h.split hG' (regularized (dressed l) D)] at hi
  erw [count_integral hl h.toFit] at hi
  rw [← he,log_eigenvalue hl hc hc' h]
  have heq (j) : regularized (regLog l) (countMap N x (exp (-l))) (x j) = regularized (dressed l) D (x j) +
      avg (exp (-(2*l))) (weight l) (x j) := by
    unfold regularized;rw [← dress hl];ring
  simp_rw [heq,sum_add_distrib]
  rw [← abs_neg]
  convert hi using 2
  ring

lemma regularized_tendsto {D G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {b : ℝ} (hl : 0 < l)
    (h : ∀ᶠ k in atTop, CircleMap (D k) δ C ∧ D k 0 = 0 ∧
      (∀ y ∈ band, G k y ∈ band ∧ D k (G k y) = y) ∧ D k b = b ∧ a k ∈ band)
    (ha : Tendsto a atTop (𝓝 b)) (hb : b ∈ band) (hb' : b ≠ 0) :
    Tendsto (fun k => regularized (dressed l) (D k) (G k (a k))) atTop (𝓝 (weight l b)) := by
  have hg : Tendsto (fun k => G k (a k)) atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hδ := h.exists.choose_spec.1.pos
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun k => ‖a k - b‖/δ) atTop (𝓝 0) from by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ha).div_const δ))
    filter_upwards [h] with k h
    rw [le_div_iff₀ hδ,mul_comm]
    have he := h.2.2.1 _ h.2.2.2.2
    simpa only [he.2,h.2.2.2.1,norm_eq_abs] using h.1.growth hb he.1
  have hm := h.mono fun k h => (h.2.2.1 _ h.2.2.2.2).1
  apply ((weight_reg_analytic hl hb hb').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg,hm⟩)).congr'
  filter_upwards [h,hm,hg.eventually_ne hb'] with k h hm hn
  exact (regularized_eq h.1 h.2.1 hm hn).symm

theorem perron_limit (hl : 0 < l) (hc : 2 < c) (hc' : cosh l = -anisotropy c)
    (N : ℕ → ℕ) (hE : ∀ k, Even (N k)) (hN : Tendsto N atTop atTop) (r : ℕ) :
    Tendsto (fun k => log (Lambda c (N k) r) - N k*avg (exp (-l)) (weight l) 0) atTop
      (𝓝 (-(r:ℝ)*(2 * weight l π))) := by
  obtain ⟨δ,C,K,h⟩ := evaluation hl hc hc' r
  obtain ⟨k₀,h⟩ := eventually_atTop.mp (hN.eventually h)
  choose! D G hd using fun k (hk : k₀ ≤ k) => h k hk (hE k)
  let n k := N k/2-r
  let m k := N k - n k
  have hm : Tendsto (fun k => (m k:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr (fun b => ?_))
    filter_upwards [hN.eventually (eventually_ge_atTop (2*b))] with k hk
    dsimp [n,m];omega
  have hπ := (tendsto_const_nhds (x:=π)).div_atTop hm
  have hholes : Tendsto (fun k => holes (m k) (n k) r (G k) (regularized (dressed l) (D k)))
      atTop (𝓝 (r * (2*weight l π))) := by
    have hh (j : ℕ) (hj : j ∈ Finset.range r) :
        Tendsto (fun k => regularized (dressed l) (D k) (G k (grid (m k) j)) +
          regularized (dressed l) (D k) (G k (grid (m k) (r+n k+j)))) atTop (𝓝 (2*weight l π)) := by
      have hj' := mem_range.mp hj
      have ha : Tendsto (fun k => grid (m k) j) atTop (𝓝 (-π)) := by
        simpa only [grid,mul_zero,zero_sub] using (hπ.const_mul (2*(j:ℝ)+1)).sub_const π
      have hb : Tendsto (fun k => grid (m k) (r+n k+j)) atTop (𝓝 π) := by
        have he : Tendsto (fun k => π + (2*(j:ℝ)+1-2*r)*(π/(m k:ℝ))) atTop (𝓝 π) := by
          simpa only [mul_zero,add_zero] using (hπ.const_mul (2*(j:ℝ)+1-2*r)).const_add π
        refine he.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hF : Fit (N k) (n k) r := (hd _ hk).2.2.2.1
        have hp : 0 < (m k:ℝ) := hF.mpos
        have heq : (m k:ℝ) = n k + 2*(r:ℝ) := by exact_mod_cast hF.diff
        unfold grid;push_cast;field_simp;rw [heq];ring
      rw [two_mul]
      have hleft : -π ∈ band := ⟨le_rfl,by linarith [pi_pos]⟩
      have hright : π ∈ band := ⟨hleft.2,le_rfl⟩
      have h1 := regularized_tendsto (D:=D) (G:=G) (δ:=δ) (C:=C) hl (by
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hd := hd _ hk
        have hF : Fit (N k) (n k) r := hd.2.2.2.1
        exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.1.left,Ioo_subset_Icc_self (grid_mem (by unfold m;rw [hF.diff];omega))⟩) ha hleft (by linarith [pi_pos])
      rw [weight_neg_pi] at h1
      refine h1.add (regularized_tendsto (D:=D) (G:=G) (δ:=δ) (C:=C) hl ?_ hb hright pi_pos.ne')
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hd := hd _ hk
      have hF : Fit (N k) (n k) r := hd.2.2.2.1
      exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.1.right,Ioo_subset_Icc_self (grid_mem (by unfold m;rw [hF.diff];omega))⟩
    simpa [holes] using tendsto_finsetSum (Finset.range r) hh
  have herr : Tendsto (fun k => log (Lambda c (N k) r) - N k*avg (exp (-l)) (weight l) 0 +
      holes (m k) (n k) r (G k) (regularized (dressed l) (D k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=K)).div_atTop hm)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [norm_eq_abs];exact (hd _ hk).2.2.2.2
  simpa only [add_sub_cancel_right,zero_sub,neg_mul] using herr.sub hholes
