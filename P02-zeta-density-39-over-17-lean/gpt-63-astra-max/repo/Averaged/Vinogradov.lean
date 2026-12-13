module
public import Averaged.Collision
public import GafniTao.WooleyNative

@[expose] public section
noncomputable section
open Filter Finset GafniTao
namespace Averaged
/-! The Vinogradov moment estimate with the actual number of coincidences
of the coefficient cells. We will use the full second moment of the
multiplicity, not its maximum. -/

open scoped ENNReal

abbrev crit (d : ℕ) := heathBrownCriticalMoment (d+1)
lemma crit_pos {d : ℕ} (hd : 2 ≤ d) : 0 < crit d := by
  unfold crit heathBrownCriticalMoment
  rw [Nat.add_sub_cancel]; apply Nat.div_pos (by nlinarith) (by decide)
lemma crit_eq (d : ℕ) : 2*crit d = (d+1)*d := by
  unfold crit heathBrownCriticalMoment
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (d+1))), Nat.add_sub_cancel]

def Ctr (d Q : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ‖heathBrownWeylSum (d+1) Q (heathBrownCoefficientCenter (d+1) f t)‖

private lemma center_real {d H Q L : ℕ} (hd : 2 ≤ d) (hH : 2 ≤ H) (hQ : 1 ≤ Q)
    (hq : Q ≤ H) (f : ℝ → ℝ) :
    let s := crit d
    let V := (2:ℝ)^d * ((H:ℝ)^s)⁻¹
    V * ∑ i ∈ heathBrownInteriorIndices L H, Ctr d Q f i ≤
      (1 + 2*Real.pi*(↑(d+1:ℕ))^2) *
      ((fordVinogradovMomentNat s d H:ℝ)^(1/(2*s:ℝ)) *
        (((heathBrownPairCount L (d+1) H f).card:ℝ)*V)^(1/(2*s:ℝ)) *
        ((L:ℝ)*V)^(1-1/(s:ℝ))) := by
  let s := crit d
  let V := (2:ℝ)^d * ((H:ℝ)^s)⁻¹
  have hp : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hv : 0 ≤ V := by unfold V; positivity
  have hs := crit_pos hd
  have hsr : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from hs)
  have hnn : 0 ≤ 1-1/(s:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hsr |>.trans (by norm_num))
  have h := heathBrown_centerWeyl_sum_preVMVT (N := L) (k := d+1) hH hQ hq hs f
  unfold heathBrownIntegratedMajorant at h
  rw [Nat.add_sub_cancel] at h
  have hu := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (norm_nonneg _)] at hu
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hu
  repeat' rw [ENNReal.toReal_ofReal (by positivity)] at hu
  refine hu.trans ?_
  have ht : (↑(L-H:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L H
  have hc : (2:ℝ)*Real.pi*((↑(d+1:ℕ))^2/H)*Q ≤ 2*Real.pi*(↑(d+1:ℕ))^2 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp]; gcongr
  dsimp [V] at *
  gcongr

open Hyperreal

variable {X : Scale} {h a b : ℝ} {x : ℕ → ℝ}
lemma Up.rpow (hx : Up X (ofSeq x) a) (hp : 0 ≤ ofSeq x) (hb : 0 ≤ b) :
    Up X ⟪i ↦ x i ^ b⟫ (a*b) := by
  rcases hb.eq_or_lt with he|he
  · subst b
    simpa using! (Ord.one X).up
  intro r hr
  have hu := hx ((lt_div_iff₀ he).mpr hr)
  rw [abs_of_nonneg hp] at hu
  rw [seq_abs]
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [ofSeq_le_ofSeq.mp hu, (ofSeq_le_ofSeq (f := fun _ => 0)).mp hp, X.large] with i hi hp ht
  rw [abs_of_nonneg (Real.rpow_nonneg hp _)]
  exact (Real.rpow_le_rpow hp hi he.le).trans_eq (by rw [← Real.rpow_mul (by linarith : 0 ≤ X.t i),div_mul_cancel₀ _ he.ne'])

abbrev N (f : ℕ → ℕ) := ⟪i ↦ (f i:ℝ)⟫
lemma N_nn (f : ℕ → ℕ) : 0 ≤ N f :=
  (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => Nat.cast_nonneg _)
lemma Sz.large {H : ℕ → ℕ} (hh : Sz X (N H) h) (hp : 0 < h) (k : ℕ) :
    ∀ᶠ i in 𝓤, k ≤ H i := by
  have hu := (X.const k).lt hh.lo hp
  rw [abs_of_pos hh.pos,abs_of_nonneg (coe_nonneg.mpr (Nat.cast_nonneg _))] at hu
  exact ((ofSeq_le_ofSeq (f := fun _ => (k:ℝ))).mp hu.le).mono fun i h => by exact_mod_cast h

lemma N_pos {f : ℕ → ℕ} : 0 < N f ↔ ∀ᶠ i in 𝓤, 0 < f i := by
  rw [N, show (0:ℝ*) = ⟪i ↦ 0⟫ from rfl,ofSeq_lt_ofSeq]; simp
lemma Sz.inv {z : ℝ*} (hz : Sz X z a) : Sz X z⁻¹ (-a) := by simpa using (Sz.one X).div hz

variable {H Q L : ℕ → ℕ} {d : ℕ}
lemma vmvt (hd : 2 ≤ d) (hp : 0 < h) (hh : Sz X (N H) h) :
    Up X (N fun i => fordVinogradovMomentNat (crit d) d (H i)) (crit d*h) := by
  intro r hr
  obtain ⟨e,he,he'⟩ := exists_between (show 0 < (r-crit d*h)/h by exact div_pos (by linarith) hp)
  obtain ⟨C,_,hc⟩ := heathBrownVMVTMainConjecture_native.critical (k := d+1) (by omega) he
  unfold FordVinogradovMomentBound at hc
  rw [heathBrownCriticalMoment_lambda (by omega),Nat.add_sub_cancel] at hc
  have hu := (hh.up.rpow hh.pos.le (show 0 ≤ (crit d:ℝ)+e by positivity)).const_mul C
  refine (hu.pos (N_nn _) ?_) ?_
  · exact ofSeq_le_ofSeq.mpr ((hh.large hp 1).mono fun _ hi => hc _ hi)
  · nlinarith [(lt_div_iff₀ hp).mp he']

lemma Ctr_le (d Q : ℕ) (f : ℝ → ℝ) (t : ℝ) : Ctr d Q f t ≤ Q := by
  rw [Ctr,norm_heathBrownWeylSum_center_eq_TaylorPolynomialSum (by omega),heathBrownTaylorPolynomialSum]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_heathBrownPhase]

lemma Ctr_total_le (d Q H L : ℕ) (hq : Q ≤ H) (f : ℝ → ℝ) :
    ∑ i ∈ Icc 1 L, Ctr d Q f i ≤ ∑ i ∈ heathBrownInteriorIndices L H, Ctr d Q f i + (H:ℝ)^2 := by
  let S := Icc 1 L \ heathBrownInteriorIndices L H
  have hb : heathBrownInteriorIndices L H ⊆ Icc 1 L := Icc_subset_Icc le_rfl (Nat.sub_le ..)
  have h : S.card ≤ H := by
    unfold S; rw [card_sdiff_of_subset hb]; simp [heathBrownInteriorIndices]; omega
  rw [← sum_sdiff hb, add_comm]
  gcongr
  refine (sum_le_card_nsmul S _ _ fun i _ => Ctr_le d Q f i).trans ?_
  rw [nsmul_eq_mul,sq]; gcongr

private lemma center_interior {f : ℕ → ℝ → ℝ} {r c : ℝ}
    (hd : 2 ≤ d) (hp : 0 < h) (hh : Sz X (N H) h)
    (hq : ∀ᶠ i in 𝓤, Q i ∈ Icc 1 (H i)) (hl : Up X (N L) r)
    (hc : Up X (num fun i => heathBrownPairCount (L i) (d+1) (H i) (f i)) c) :
    Up X ⟪i ↦ ∑ t ∈ heathBrownInteriorIndices (L i) (H i), Ctr d (Q i) (f i) t⟫
      (r+h+(c-2*r)/(2*crit d)) := by
  let s := crit d
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from crit_pos hd)
  have hs0 : 0 < (s:ℝ) := by linarith
  have hn : 0 ≤ 1-1/(s:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hs |>.trans (by norm_num))
  let V (i : ℕ) := (2:ℝ)^d * ((H i:ℝ)^s)⁻¹
  have hv : Sz X (ofSeq V) (-s*h) :=
    ((Sz.std X (by positivity : 0 < (2:ℝ)^d)).mul (hh.pow s).inv).eq (by ring)
  have hu := ((((vmvt hd hp hh).rpow (N_nn _) (by positivity : 0 ≤ 1/(2*s:ℝ))).mul
    ((hc.mul hv.up).rpow (mul_nonneg (num_nn _) hv.pos.le) (by positivity : 0 ≤ 1/(2*s:ℝ)))).mul
    ((hl.mul hv.up).rpow (mul_nonneg (N_nn _) hv.pos.le) hn)).const_mul
    (1 + 2*Real.pi*(↑(d+1:ℕ))^2)
  rw [show ⟪i ↦ ∑ t ∈ heathBrownInteriorIndices (L i) (H i), Ctr d (Q i) (f i) t⟫ =
    (ofSeq V * ⟪i ↦ ∑ t ∈ heathBrownInteriorIndices (L i) (H i), Ctr d (Q i) (f i) t⟫)/ofSeq V
    from (mul_div_cancel_left₀ _ hv.ne).symm]
  refine (hu.pos (mul_nonneg hv.pos.le ?_) ?_).div_mono hv.lo ?_
  · apply (ofSeq_le_ofSeq (f := fun _ => 0)).mpr
    exact .of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _
  · apply ofSeq_le_ofSeq.mpr
    filter_upwards [hh.large hp 2,hq] with i hi hi'
    exact center_real hd hi (mem_Icc.mp hi').1 (mem_Icc.mp hi').2 (f i)
  · dsimp [s] at *; apply le_of_eq; field_simp; ring

lemma center_up {f : ℕ → ℝ → ℝ} {r c a : ℝ}
    (hd : 2 ≤ d) (hp : 0 < h) (hh : Sz X (N H) h)
    (hq : ∀ᶠ i in 𝓤, Q i ∈ Icc 1 (H i)) (hl : Up X (N L) r)
    (hc : Up X (num fun i => heathBrownPairCount (L i) (d+1) (H i) (f i)) c)
    (ha : r+h+(c-2*r)/(2*crit d) ≤ a) (hb : 2*h ≤ a) :
    Up X ⟪i ↦ ∑ t ∈ Icc 1 (L i), Ctr d (Q i) (f i) t⟫ a := by
  have hu := (center_interior hd hp hh hq hl hc).mono ha
  refine (hu.add ((hh.up.pow 2).mono (by simpa using hb))).pos ?_ ?_
  · exact (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun i => sum_nonneg fun _ _ => norm_nonneg _)
  · exact ofSeq_le_ofSeq.mpr (hq.mono fun _ hi => Ctr_total_le _ _ _ _ (mem_Icc.mp hi).2 _)

end Averaged
