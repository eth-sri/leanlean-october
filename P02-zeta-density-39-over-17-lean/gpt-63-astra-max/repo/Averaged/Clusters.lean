module
public import Averaged.Packet
public import ExtendedHB.Detector.Counts
public import ActualCriticalTailReduction

/-!
# Thresholds for the weighted means

The kernel has bounded total mass at a separated set of translates. Thus an
entire cluster of `m` large first moments costs `m V²` in the local second
moment. No smoothing-to-pointwise loss is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset MathCollab.Density MathCollab.Density.Stronger
open Montgomery.RationalMoment.RightDetector
namespace Averaged

variable {G V z : ℝ} {W : Finset ℝ}

lemma cluster (hG : 1 ≤ G/2) (hV : 1 ≤ V) (hw : oneSeparated W)
    (ht : ∀ u ∈ W, |u| ≤ 2*(G/2)^4 ∧ 14*Real.pi*V ≤ weightedCriticalMean 128 u)
    (hd : ∀ u ∈ W, |u-z| ≤ G/2) :
    (W.card:ℝ)*V^2 ≤ separationMass * (∫ u in z-G..z+G, zetaMomentCriticalNorm u^2) := by
  let J := Set.Icc (z-G) (z+G)
  have hv : 0 < V := by linarith
  have hl (u : ℝ) (hu : u ∈ W) : V ≤ ∫ t in J, momentDecay 128 (t-u)*criticalExcess V t := by
    obtain ⟨h,h'⟩ := ht u hu
    have hh : ∀ t ∉ J, G/2 ≤ |t-u| := by
      intro t h
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hd u hu)
      rcases not_and_or.mp h with h|h <;> linarith [le_abs_self (t-u),neg_le_abs (t-u)]
    have he := weightedCriticalMean_le_threshold_excess hG h hh hv.le
    have hb := Real.rpow_le_one_of_one_le_of_nonpos hG (by norm_num : (-122:ℝ) ≤ 0)
    nlinarith only [he,h',mul_le_mul_of_nonneg_right hb Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hV Real.pi_pos.le, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hv.le,hv]
  have hi : IntegrableOn (criticalExcess V) J :=
    (criticalExcess_continuous V).continuousOn.integrableOn_compact isCompact_Icc
  have h := (sum_le_sum hl).trans (separated_momentDecay_integral_le hi (criticalExcess_nonneg V)
    (by norm_num : 2 ≤ 128) hw)
  rw [sum_const,nsmul_eq_mul] at h
  rw [sq,←mul_assoc,intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc]
  refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
  rw [mul_assoc,← MeasureTheory.integral_mul_const]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi.mul_const _)
    ((continuous_zetaMomentCriticalNorm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc ?_) separationMass_nonneg
  intro t _
  unfold criticalExcess
  rw [max_def]
  split <;> nlinarith [sq_nonneg (zetaMomentCriticalNorm t-V)]

lemma centers (hG : 1 ≤ G/2) (hV : 1 ≤ V) (hw : oneSeparated W)
    (ht : ∀ u ∈ W, |u| ≤ 2*(G/2)^4 ∧ 14*Real.pi*V ≤ weightedCriticalMean 128 u) :
    ∃ U ⊆ W, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G/2 ≤ |x-y|) ∧
      (∀ z ∈ U, V^2 ≤ separationMass * (∫ u in z-G..z+G, zetaMomentCriticalNorm u^2)) ∧
      (W.card:ℝ)*V^2 ≤ separationMass * ∑ z ∈ U, ∫ u in z-G..z+G, zetaMomentCriticalNorm u^2 := by
  classical
  let S := W.powerset.filter fun U => ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G/2 ≤ |x-y|
  obtain ⟨U,hu,hm⟩ := S.exists_max_image Finset.card ⟨∅,by simp [S]⟩
  obtain ⟨hU,h⟩ := mem_filter.mp hu
  replace hU := mem_powerset.mp hU
  let B := fun z => W.filter fun u => |u-z| ≤ G/2
  have hcover : W ⊆ U.biUnion B := by
    intro x hx
    by_contra hn
    have hfar (y) (hy : y ∈ U) : G/2 < |x-y| := lt_of_not_ge fun h =>
      hn (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩)
    have hx' : x ∉ U := by intro h; have := hfar x h; rw [sub_self,abs_zero] at this;linarith
    apply (Nat.not_succ_le_self U.card)
    rw [Nat.succ_eq_add_one,←card_insert_of_notMem hx']
    apply hm
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hU),?_⟩
    intro a ha b hb hne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (hne rfl).elim
    · exact (hfar b hb').le
    · rw [abs_sub_comm];exact (hfar a ha').le
    · exact h _ ha' _ hb' hne
  have he (z) : ((B z).card:ℝ)*V^2 ≤ separationMass * (∫ u in z-G..z+G, zetaMomentCriticalNorm u^2) :=
    cluster hG hV (fun _ hx _ hy => hw _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1)
      (fun _ hx => ht _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨U,hU,h,?_,?_⟩
  · intro z hz
    have hb : 1 ≤ ((B z).card:ℝ) := by
      exact_mod_cast card_pos.mpr (show (B z).Nonempty from ⟨z,mem_filter.mpr ⟨hU hz,by rw [sub_self,abs_zero];linarith⟩⟩)
    exact (le_mul_of_one_le_left (sq_nonneg _) hb).trans (he _)
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum fun z _ => he z)
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hcover).trans card_biUnion_le) (sq_nonneg _)


open Filter Hyperreal

lemma eventually_scale {P : ℝ → Prop} (h : ∀ X : Scale, ∀ᶠ i in 𝓤, P (X.t i)) : ∀ᶠ t in atTop, P t := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose t ht hh using fun i : ℕ => hn i
  have he := h ⟨t,(tendsto_atTop_mono ht tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop⟩
  exact he.exists.elim fun i hi => hh i hi

variable {g q p D : ℝ}

set_option maxHeartbeats 1000000 in
theorem mean_profile (pr : Profile D g) (hq : g < 2*q) (hp : 1-D-2*g < p) : MeanBound q p := by
  apply eventually_scale
  intro X
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  push Not at hn
  obtain ⟨W,hw⟩ := pick hn
  let G := fun i => X.t i ^ g
  have hG : Sz X (ofSeq G) g := Sz.scale X g
  have hg : Sz X ⟪i ↦ G i/2⟫ g := ((hG.div (Sz.std X (by norm_num : (0:ℝ)<2))).eq (by ring))
  obtain ⟨v,hv,hv'⟩ := exists_between (show g/2 < q by linarith)
  let V := fun i => X.t i ^ v
  have hV : Sz X (ofSeq V) v := Sz.scale X v
  have h1 : ∀ᶠ i in 𝓤, 1 ≤ G i/2 := (ofSeq_le_ofSeq (f := fun _ => 1)).mp <|
    ((Sz.one X).lt hg (by linarith [pr.g0])).le
  have h2 : ∀ᶠ i in 𝓤, X.t i ≤ (G i/2)^4 := ofSeq_le_ofSeq.mp <|
    (X.height.lt (hg.pow 4) (by norm_num;linarith [pr.g0])).le
  have h3 : ∀ᶠ i in 𝓤, 1 ≤ V i := (ofSeq_le_ofSeq (f := fun _ => 1)).mp <|
    ((Sz.one X).lt hV (by linarith [pr.g0])).le
  have h4 : ∀ᶠ i in 𝓤, 14*Real.pi*V i ≤ X.t i ^ q := ofSeq_le_ofSeq.mp <|
    (((Sz.std X (by positivity : 0 < 14*Real.pi)).mul hV).lt (Sz.scale X q) (by linarith)).le
  have hh : ∀ᶠ i in 𝓤, ∃ U ⊆ W i, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G i/2 ≤ |x-y|) ∧
      (∀ z ∈ U, V i^2 ≤ separationMass * mass G i z) ∧
      ((W i).card:ℝ)*V i^2 ≤ separationMass * ∑ z ∈ U, mass G i z := by
    filter_upwards [hw,h1,h2,h3,h4,X.large] with i h h1 h2 h3 h4 hx
    refine centers h1 h3 h.2.1 (fun t ht => ⟨?_,h4.trans (h.2.2.1 _ ht)⟩)
    obtain ⟨a,b⟩ := h.1 t ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨U,hU⟩ := pick hh
  have ht (x) (hx : x ∈ᵤ U) : Box X x := by
    filter_upwards [hw,hU,hx] with i h hu hi
    obtain ⟨a,b⟩ := h.1 _ (hu.1 hi)
    exact ⟨a,by linarith⟩
  have hs : Spaced X U g := by
    intro x hx y hy hn
    refine hg.lo.trans ?_
    rw [abs_of_pos hg.pos]
    change _ ≤ |⟪i ↦ x i-y i⟫|
    rw [seq_abs]
    apply ofSeq_le_ofSeq.mpr
    filter_upwards [hU,hx,hy,hn] with i hu hx hy hn
    exact hu.2.1 _ hx _ hy hn
  have hb := packet_total pr hG ht hs (b := 2*v) (by linarith) (by
    intro x hx
    have he : ofSeq V ^ 2 ≤ (separationMass:ℝ*) * ofSeq (seq (mass G) x) := ofSeq_le_ofSeq.mpr <|
      (hU.and hx).mono fun i h => h.1.2.2.1 _ h.2
    have h0 := pos_of_mul_pos_right ((pow_pos hV.pos _).trans_le he) (coe_nonneg.mpr separationMass_nonneg)
    refine ⟨?_,h0.le⟩
    have hn := (pos_of_mul_pos_left ((pow_pos hV.pos _).trans_le he) h0.le).ne'
    have hv' := ((hV.pow 2).lo.trans (le_trans (abs_of_pos (pow_pos hV.pos 2)).le
      (he.trans (le_abs_self _)))).div (X.const separationMass) hn
    rw [mul_div_cancel_left₀ _ hn] at hv'
    exact hv'.mono (by norm_num))
  have hl : Low X (num W) p := (X.order p).lo.trans <| by
    rw [abs_of_pos (X.pos _),abs_of_nonneg (num_nn _)]
    exact ofSeq_le_ofSeq.mpr (hw.mono fun _ h => h.2.2.2.le)
  have h := (hl.mul (hV.pow 2).lo).cmp (hb.const_mul separationMass) <| by
    rw [abs_of_nonneg (mul_nonneg (num_nn W) (sq_nonneg _))]
    exact (ofSeq_le_ofSeq.mpr (hU.mono fun _ h => h.2.2.2)).trans (le_abs_self _)
  norm_num at h
  linarith

end Averaged
