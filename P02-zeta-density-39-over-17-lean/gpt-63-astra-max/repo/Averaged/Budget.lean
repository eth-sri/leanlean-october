module
public import Averaged.Rows

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open MathCollab.Density.Stronger.Atkinson
variable {X : Scale} {g m r a D : ℝ} {M R : ℕ → ℕ} {G : ℕ → ℝ} {W : Fam ℝ}

lemma choose_nat (hp : 0 < N M) (hu : Up X (N M) a) :
    ∃ m ∈ Set.Icc (0:ℝ) a, Sz X (N M) m := by
  have hl : (1:ℝ*) ≤ N M := (ofSeq_le_ofSeq (f := fun _ => 1)).mpr <|
    (N_pos.mp hp).mono fun _ h => by exact_mod_cast h
  obtain ⟨b,hb,hb',ho⟩ := Ord.exists_between ((Ord.one X).lo.trans
    (le_trans abs_one.le (hl.trans (le_abs_self _)))) hu
  exact ⟨b,⟨hb,hb'⟩,ho,hp⟩

lemma Sz.real {f : ℕ → ℝ} (h : Sz X (ofSeq f) a) (e : ℝ) :
    Sz X ⟪i ↦ f i ^ e⟫ (a*e) := by
  rcases le_total 0 e with he|he
  · exact h.rpow he
  have hinv := ((Sz.one X).div (h.rpow (neg_nonneg.mpr he))).eq (show 0-a*(-e)=a*e by ring)
  rw [one_div] at hinv
  convert hinv using 1
  change _ = ⟪i ↦ (f i ^ (-e))⁻¹⟫
  exact seq_eq.mpr (h.evt.mono fun i hi => by rw [Real.rpow_neg hi.le,inv_inv])

lemma energy (hm : Sz X (N M) m) (hm' : m ≤ 1) :
    Up X ⟪i ↦ atkinsonBlockCoefficientEnergy (M i) (M i)⟫ m := by
  intro e he
  obtain ⟨b,hb,hl⟩ := exists_between (sub_pos.mpr he)
  obtain ⟨C,hC,h⟩ := exists_atkinsonBlockCoefficientEnergy_le hb
  refine (((hm.real (1+b)).up.const_mul C).pos ?_ ?_) (by nlinarith)
  · exact (ofSeq_le_ofSeq (f := fun _ => 0)).mpr <| .of_forall fun i => sum_nonneg (fun _ _ => sq_nonneg _)
  · exact ofSeq_le_ofSeq.mpr ((N_pos.mp hm.pos).mono fun i hi => h _ _ hi le_rfl)

def cutoff (X : Scale) (G : ℕ → ℝ) := fun i => atkinsonSourceCutoff (2*X.t i) (G i) (Real.log (2*X.t i))

lemma log2 (X : Scale) : Up X ⟪i ↦ Real.log (2*X.t i)⟫ 0 := by
  have hu : Up X ⟪i ↦ 2*X.t i⟫ 1 := X.base.up.const_mul 2
  exact hu.log ((ofSeq_le_ofSeq (f := fun _ => 1)).mpr (X.large.mono fun _ h => by linarith))

lemma cutoff_bound (hG : Sz X (ofSeq G) g) (hg : g ≤ 1/2) :
    Up X (N (cutoff X G)) (1-2*g) := by
  have hu := ((X.base.up.const_mul 2).const_mul 36).mul (((log2 X).div hG.lo).pow 2)
  refine ((hu.plus (Ord.one X).up).mono (max_le (by norm_num) (by linarith))).pos (N_nn _) ?_
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [X.large] with i hi
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 36*(2*X.t i)*(Real.log (2*X.t i)/G i)^2)).le

lemma clog_bound (hR : Up X (N R) a) (ha : a < 1) :
    Up X (N fun i => Nat.clog 2 (R i)) 0 := by
  refine ((log2 X).const_mul (1/Real.log 2+1)).pos (N_nn _) ?_
  have h := hR.lt X.base.lo ha
  rw [abs_of_pos X.height.pos,abs_of_nonneg (N_nn R)] at h
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [X.large,ofSeq_le_ofSeq.mp h.le,X.top.eventually_ge_atTop (Real.exp 1)] with i hi hn hx
  exact atkinson_clog_le_height_log hi.le ((Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)) hn

lemma budget (pr : Profile D g) (hR : Up X (N R) (1-2*g)) (ht : ∀ x, x ∈ᵤ W → Box X x)
    (hsep : Spaced X W g) (hr : Up X (num W) r)
    (hL : ∀ x, x ∈ᵤ W → ∀ z, z ∈ᵤ W → Up X (ofSeq x-ofSeq z) (1-g+D)) :
    Up X ⟪i ↦ atkinsonDyadicGramBudget (R i) (W i)⟫ ((1-2*g)/2+r+max (1-2*g) (r+g)) := by
  let I := fun i => range (Nat.clog 2 (R i))
  have hc := clog_bound hR (by linarith [pr.g0])
  have hn : Up X (num I) 0 := by simpa [num,I,N] using hc
  let A := fun i (j : ℕ) => let d := 2^j; (((d:ℕ):ℝ)^(-(1/4:ℝ))) ^ (2:ℕ)*atkinsonBlockCoefficientEnergy d d*
    ∑ x ∈ W i, ∑ z ∈ W i, peak d x z
  change Up X (N _ * total A I) _
  rw [←zero_add ((1-2*g)/2+_+_), ←zero_add ((1-2*g)/2+_+_)]
  refine hc.mul (sum_est A hn ?_)
  intro j hj
  let M := fun i => (2:ℕ)^j i
  have hu : Up X (N M) (1-2*g) := hR.pos (N_nn _) <| N_order.mpr <|
    hj.mono fun _ h => (truncatedDyadic_start_lt (mem_range.mp h)).le
  obtain ⟨m,⟨_,hm'⟩,hm⟩ := choose_nat (N_pos.mpr (.of_forall fun _ => pow_pos (by decide : 0 < 2) _)) hu
  have hg := sum_est (fun i x => ∑ z ∈ W i, peak (M i) x z) hr
    (fun z hz => row pr hm hm' ht hsep hr hz (fun x hx => hL x hx z hz))
  exact (((((hm.real (-(1/4))).up.pow 2).mul (energy hm (by linarith [pr.g0]))).mul hg).mono
    (by norm_num;linarith))

end Averaged
