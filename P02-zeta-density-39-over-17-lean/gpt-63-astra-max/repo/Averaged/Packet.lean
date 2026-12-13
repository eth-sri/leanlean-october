module
public import Averaged.Budget
public import MathCollab.Density.Stronger.Atkinson.AtkinsonNativeLocalMean
@[expose] public section
noncomputable section
open Filter Hyperreal Finset MathCollab.Density.Stronger MathCollab.Density.Stronger.Atkinson
namespace Averaged

/-! Recover the sum of actual local second moments, including the main term.
A packet of many abnormally large moments cannot have large total mass. -/
variable {X : Scale} {D g q r b : ℝ} {G : ℕ → ℝ} {W : Fam ℝ}

def mass (G : ℕ → ℝ) := fun i (t : ℝ) => ∫ u in t-G i..t+G i, zetaMomentCriticalNorm u^2

def phases (X : Scale) (G : ℕ → ℝ) := fun i (t : ℝ) =>
  atkinsonUndampedDyadicPhaseBound t (cutoff X G i)

lemma main_source (pr : Profile D g) (hG : Sz X (ofSeq G) g) (ht : ∀ x, x ∈ᵤ W → Box X x) :
    ∃ C : ℝ, 0 < C ∧ total (mass G) W ≤
      (C:ℝ*)*ofSeq G*⟪i ↦ Real.log (2*X.t i)⟫ * num W +
      (C:ℝ*)*ofSeq G*X.p (-(1/4))*total (phases X G) W := by
  obtain ⟨C,hC,T₀,ht₀,H⟩ := localMeanSourceToPrefix_of_stationary localMeanStationaryInput_native
    (1/10) (1/100) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  have h : ∀ᶠ i in 𝓤, ∀ t ∈ W i, mass G i t ≤ C*G i*Real.log (2*X.t i)+
      C*G i*X.t i ^ (-(1/4:ℝ))*phases X G i t := by
    apply forall_mem
    intro t h
    have hu := (ht t h).size
    have h1 := (hu.real (1/10)).lt hG (by linarith [pr.g0])
    have h2 := hG.lt (hu.real (1/2-1/10)) (by linarith [pr.g1])
    have h3 := (hu.real (1/4+1/100)).lt hG (by linarith [pr.g0])
    filter_upwards [ht t h,X.top.eventually_ge_atTop T₀,hG.evt,ofSeq_lt_ofSeq.mp h1,
      ofSeq_lt_ofSeq.mp h2,ofSeq_lt_ofSeq.mp h3] with i hr hx hg h1 h2 h3
    obtain ⟨hl,hu⟩ := hr
    have hxp : 0 < X.t i := by linarith
    refine (H _ _ (hx.trans hl) h1.le h2.le h3.le).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (hxp.trans_le hl) hu) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hxp hl (by norm_num))
      (by positivity)) (atkinsonUndampedDyadicPhaseBound_mono _
        (atkinsonSourceCutoff_log_mono_height (by linarith) hu hg)) (atkinsonUndampedDyadicPhaseBound_nonneg ..)
          (by positivity)
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [h] with i hi
  apply (sum_le_sum hi).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm ((W i).card:ℝ), ← mul_sum]

lemma packet (pr : Profile D g) (hG : Sz X (ofSeq G) g)
    (ht : ∀ x, x ∈ᵤ W → Box X x) (hs : Spaced X W g)
    (hL : ∀ x, x ∈ᵤ W → ∀ z, z ∈ᵤ W → Up X (ofSeq x-ofSeq z) (1-g+D))
    (hg : g < b) (hl : ∀ x, x ∈ᵤ W → Low X (ofSeq (seq (mass G) x)) b ∧ 0 ≤ ofSeq (seq (mass G) x)) :
    Up X (total (mass G) W) (1-2*g) := by
  refine total_cases fun x hx => ?_
  have hw := hs.count (show g ≤ 1 by linarith [pr.g1]) fun y hy z hz =>
    (ht y hy).size.up.sub (ht z hz).size.up
  obtain ⟨r,_,_,hr⟩ := Ord.exists_between (num_low hx) hw
  let s := total (mass G) W
  let A := total (phases X G) W
  have hB := budget pr (cutoff_bound hG (by linarith [pr.g1])) ht hs hr.up hL
  have hA : Up X (A^2) ((1-2*g)/2+r+max (1-2*g) (r+g)) := hB.pos (sq_nonneg _) <|
    ofSeq_le_ofSeq.mpr (.of_forall fun i => sum_atkinsonUndampedDyadicPhaseBound_sq_le_budget _ _)
  have hnn : 0 ≤ s := by
    have h := forall_mem (s := W) (p := fun i x => 0 ≤ mass G i x) (fun x hx =>
      (ofSeq_le_ofSeq (f := fun _ => 0)).mp (hl x hx).2)
    exact (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (h.mono fun _ h => sum_nonneg h)
  by_contra h
  obtain ⟨c,hc,hlo⟩ := not_up h
  have hsm := total_lo (mass G) hr.lo hl
  obtain ⟨C,hC,hm⟩ := main_source pr hG ht
  let d := max c (r+b)
  have hd : Low X s d := (max_choice c (r+b)).elim (fun h => hlo.mono h.le) (fun h => hsm.mono h.le)
  have hfirst := (((hG.up.const_mul C).mul (log2 X)).mul hr.up).const_mul 2
  have hlt := hfirst.lt hd (by unfold d;linarith [le_max_right c (r+b)])
  rw [abs_of_nonneg hnn] at hlt
  have hur : Up X (s^2) (2*(g-1/4)+((1-2*g)/2+r+max (1-2*g) (r+g))) := by
    have h2 := (((hG.up.const_mul C).mul (X.order (-(1/4))).up).const_mul 2).pow 2
    refine ((h2.mul hA).mono (by norm_num)).pos (sq_nonneg _) ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ hnn
    change s ≤ _ + _ * A at hm
    have h0 : (↑(2:ℝ):ℝ*) = 2 := by norm_cast
    rw [h0] at hlt ⊢
    linarith [le_abs_self ((2:ℝ*)*((C:ℝ*)*ofSeq G*⟪i ↦ Real.log (2*X.t i)⟫*num W))]
  have hle := (hd.pow 2).le hur
  norm_num at hle
  have h1 : c ≤ d := le_max_left ..
  have h2 : r+b ≤ d := le_max_right ..
  rcases max_choice (1-2*g) (r+g) with h|h <;> linarith

lemma packet_total (pr : Profile D g) (hG : Sz X (ofSeq G) g)
    (ht : ∀ x, x ∈ᵤ W → Box X x) (hs : Spaced X W g)
    (hg : g < b) (hl : ∀ x, x ∈ᵤ W → Low X (ofSeq (seq (mass G) x)) b ∧ 0 ≤ ofSeq (seq (mass G) x)) :
    Up X (total (mass G) W) (1-D-g) := by
  have h := cells_count (X := X) (l := 1-g+D) (a := g-D) (s := W) time (by linarith [pr.g0,pr.d1])
    fun x hx y hy => ((ht x hx).size.up.sub (ht y hy).size.up).mono (by linarith)
  refine (total_fibres (w := mass G) _ h (b := 1-2*g) ?_).mono (by linarith)
  intro U hU he
  exact packet pr hG (fun _ hx => ht _ (mem_of hx hU)) (hs.sub hU)
    (fun x hx z hz => same_cell (he x hx z hz)) hg (fun _ hx => hl _ (mem_of hx hU))

end Averaged
