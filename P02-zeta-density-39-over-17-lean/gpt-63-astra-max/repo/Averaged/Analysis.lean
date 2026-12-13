module
public import Averaged.Reciprocal
public import GuthMaynard.VanDerCorput
public import MathCollab.Density.Stronger.Atkinson.AtkinsonIndexCurvature

@[expose] public section
noncomputable section
open Filter Hyperreal Finset Real
namespace Averaged
variable {X : Scale} {a b c : ℝ} {x y z : ℝ*}

lemma Sz.between (hx : Sz X x a) (hz : Sz X z a) (h : x ≤ y) (h' : y ≤ z) : Sz X y a := by
  have hp := hx.pos.trans_le h
  refine ⟨⟨hz.up.pos hp.le h',hx.lo.trans ?_⟩,hp⟩
  rwa [abs_of_pos hx.pos,abs_of_pos hp]
lemma Sz.sum (hx : Sz X x a) (hy : Sz X y a) : Sz X (x+y) a := by
  have hp := add_pos hx.pos hy.pos
  refine ⟨⟨hx.up.add hy.up,hx.lo.trans ?_⟩,hp⟩
  rw [abs_of_pos hx.pos,abs_of_pos hp]; exact le_add_of_nonneg_right hy.pos.le
lemma Sz.close (hx : Sz X x a) (he : Up X (y-x) b) (h : b < a) : Sz X y a := by
  have hh := he.lt hx.lo h
  rw [abs_of_pos hx.pos] at hh
  exact ⟨he.sub_iff h hx.toOrd,by linarith [(abs_lt.mp hh).1]⟩
lemma Sz.evt {f : ℕ → ℝ} (h : Sz X (ofSeq f) a) : ∀ᶠ i in 𝓤, 0 < f i :=
  (ofSeq_lt_ofSeq (f := fun _ => 0)).mp h.pos
lemma Up.small (hx : Up X x a) (h : a < 0) {c : ℝ} (hc : 0 < c) : |x| < (c:ℝ*) := by
  simpa only [abs_of_pos (coe_pos.mpr hc)] using hx.lt (Sz.std X hc).lo h
lemma Up.evt {f : ℕ → ℝ} (hx : Up X (ofSeq f) a) (h : a < 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in 𝓤, |f i| < c := by
  have he := hx.small h hc; rw [seq_abs] at he; exact ofSeq_lt_ofSeq.mp he
lemma Sz.lt (hx : Sz X x a) (hy : Sz X y b) (h : a < b) : x < y := by
  simpa only [abs_of_pos hx.pos,abs_of_pos hy.pos] using hx.up.lt hy.lo h
lemma Sz.rpow {f : ℕ → ℝ} (hx : Sz X (ofSeq f) a) (hb : 0 ≤ b) :
    Sz X ⟪i ↦ f i ^ b⟫ (a*b) := by
  refine ⟨⟨hx.up.rpow hx.pos.le hb,?_⟩, (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr
    (hx.evt.mono fun i hi => Real.rpow_pos_of_pos hi _)⟩
  rcases hb.eq_or_lt with he|he
  · subst b; simpa using! (Ord.one X).lo
  intro r hr
  have hu := hx.lo ((div_lt_iff₀ he).mpr hr)
  rw [abs_of_pos hx.pos] at hu
  rw [seq_abs]; apply ofSeq_le_ofSeq.mpr
  filter_upwards [ofSeq_le_ofSeq.mp hu,hx.evt,X.large] with i hi hp ht
  rw [abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  convert Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ X.t i) _) hi he.le using 1
  rw [← Real.rpow_mul (by linarith : 0 ≤ X.t i),div_mul_cancel₀ _ he.ne']
lemma Sz.sqrt {f : ℕ → ℝ} (hx : Sz X (ofSeq f) a) : Sz X ⟪i ↦ √(f i)⟫ (a/2) := by
  simpa only [Real.sqrt_eq_rpow,←mul_div_assoc,mul_one] using hx.rpow (by norm_num : 0 ≤ (1:ℝ)/2)

lemma sqrt_diff {f g : ℕ → ℝ} (hf : Sz X (ofSeq f) a) (hg : Sz X (ofSeq g) a) :
    ⟪i ↦ √(f i)⟫ - ⟪i ↦ √(g i)⟫ = (ofSeq f-ofSeq g)/(⟪i ↦ √(f i)⟫ + ⟪i ↦ √(g i)⟫) := by
  rw [eq_div_iff (hf.sqrt.sum hg.sqrt).ne,mul_comm,← sq_sub_sq]
  apply seq_eq.mpr
  filter_upwards [hf.evt,hg.evt] with i hi hj
  exact congrArg₂ (· - ·) (Real.sq_sqrt hi.le) (Real.sq_sqrt hj.le)
lemma Up.sqrt {f g : ℕ → ℝ} (hd : Up X (ofSeq f-ofSeq g) b)
    (hf : Sz X (ofSeq f) a) (hg : Sz X (ofSeq g) a) :
    Up X (⟪i ↦ √(f i)⟫ - ⟪i ↦ √(g i)⟫) (b-a/2) := by
  rw [sqrt_diff hf hg]; exact hd.div (hf.sqrt.sum hg.sqrt).lo

lemma Sz.nat_add {p : ℕ → ℕ} (hp : Sz X (N p) a) (ha : 0 < a) : Sz X (N fun i => p i + 1) a := by
  refine hp.close (b := 0) ?_ ha
  rw [show N (fun i => p i+1) = N p + 1 from seq_eq.mpr (.of_forall fun _ => Nat.cast_succ _),add_sub_cancel_left]
  exact (Ord.one X).up

lemma N_cast (p : ℕ → ℕ) : N p = Z (fun i => p i) := by simp [N,Z]
lemma N_eq {p q : ℕ → ℕ} : N p = N q ↔ ∀ᶠ i in 𝓤, p i = q i := by rw [N,N,seq_eq];simp
lemma N_add (p q : ℕ → ℕ) : N (fun i => p i + q i) = N p + N q :=
  seq_eq.mpr (.of_forall fun _ => Nat.cast_add ..)
lemma N_order {p q : ℕ → ℕ} : N p ≤ N q ↔ ∀ᶠ i in 𝓤, p i ≤ q i := by rw [N,N,ofSeq_le_ofSeq];simp

open RiemannZeta.GuthMaynard ComplexConjugate

lemma wave_eq (t : ℝ) : wave t = unitaryPhase (2*π*t) := by
  unfold wave GafniTao.heathBrownPhase unitaryPhase; rw [mul_comm]
@[simp] lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 := GafniTao.norm_heathBrownPhase _
lemma wave_neg (t : ℝ) : wave (-t) = conj (wave t) := by
  unfold wave GafniTao.heathBrownPhase
  rw [←Complex.exp_conj]; simp [map_ofNat]
lemma wave_add (t u : ℝ) : wave (t+u) = wave t * wave u := by
  simp only [wave_eq, mul_add, unitaryPhase_add]
lemma wave_sub (t u : ℝ) : wave (t-u) = wave t * conj (wave u) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]
lemma wave_int (t : ℝ) (p : ℤ) : wave (t-p) = wave t := by
  rw [wave_eq,mul_sub,mul_comm _ (p:ℝ),unitaryPhase_sub_int_mul_two_pi,wave_eq]


def size (f : ℕ → ℂ) := ⟪i ↦ ‖f i‖⟫
lemma size_nn (f : ℕ → ℂ) : 0 ≤ size f :=
  (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => norm_nonneg _)
lemma size_sub (f g : ℕ → ℂ) : size (fun i => f i-g i) = size (fun i => g i-f i) :=
  seq_eq.mpr (.of_forall fun _ => norm_sub_rev ..)
lemma size_mul (f g : ℕ → ℂ) : size (fun i => f i*g i) = size f * size g :=
  seq_eq.mpr (.of_forall fun _ => norm_mul ..)
lemma size_wave (f : ℕ → ℝ) : size (fun i => wave (f i)) = 1 :=
  (seq_eq (g := fun _ => 1)).mpr (.of_forall fun _ => norm_wave _)
lemma Up.wave {f g : ℕ → ℝ} (h : Up X (ofSeq f - ofSeq g) a) :
    Up X (size fun i => Averaged.wave (f i)-Averaged.wave (g i)) a := by
  refine (h.abs.const_mul (2*π)).pos (size_nn _) ?_
  change _ ≤ _ * |⟪i ↦ f i-g i⟫|
  rw [seq_abs]; exact ofSeq_le_ofSeq.mpr (.of_forall fun _ => GafniTao.norm_heathBrownPhase_sub_le ..)

variable {f g z : ℕ → ℂ} {α : Type} {s : Fam α}
lemma Up.cadd (hf : Up X (size f) a) (hg : Up X (size g) a) :
    Up X (size fun i => f i+g i) a :=
  (hf.add hg).pos (size_nn _) (ofSeq_le_ofSeq.mpr (.of_forall fun _ => norm_add_le ..))
lemma Up.csub (hf : Up X (size f) a) (hg : Up X (size g) a) :
    Up X (size fun i => f i-g i) a :=
  (hf.add hg).pos (size_nn _) (ofSeq_le_ofSeq.mpr (.of_forall fun _ => norm_sub_le ..))
lemma Up.cclose (hf : Up X (size f) a) (hg : Up X (size fun i => g i-f i) a) :
    Up X (size g) a := by simpa using hg.cadd hf
lemma Up.cmul (hf : Up X (size f) a) (hg : Up X (size g) b) :
    Up X (size fun i => f i*g i) (a+b) := by rw [size_mul]; exact hf.mul hg
lemma Up.congr_size (hf : Up X (size f) a) (h : ∀ᶠ i in 𝓤, ‖g i‖ = ‖f i‖) : Up X (size g) a := by
  rwa [show size g = size f from seq_eq.mpr h]
lemma Up.congr_c (hf : Up X (size f) a) (h : ∀ᶠ i in 𝓤, g i = f i) : Up X (size g) a :=
  hf.congr_size (h.mono fun _ h => congrArg norm h)
lemma Up.cdiv {r : ℕ → ℝ} (hf : Up X (size f) a) (hr : Low X (ofSeq r) b) :
    Up X (size fun i => f i/r i) (a-b) := by
  have hh : size (fun i => f i/r i) = size f / |ofSeq r| := by
    rw [seq_abs]; exact seq_eq.mpr (.of_forall fun i => by simp)
  rw [hh]; exact hf.div (fun _ h => by rw [abs_abs]; exact hr h)
lemma size_zero (X : Scale) (a : ℝ) : Up X (size fun _ => 0) a := by
  rw [show size (fun _ => 0) = 0 by simp [size];rfl]; exact Up.zero0 X a
lemma wave0 (X : Scale) (f : ℕ → ℝ) : Up X (size fun i => wave (f i)) 0 := by
  rw [size_wave]; exact (Ord.one X).up
lemma csum [Nonempty α] (f : ℕ → α → ℂ) (hs : Up X (num s) a)
    (hf : ∀ x, x ∈ᵤ s → Up X (size (seq f x)) b) :
    Up X (size fun i => ∑ y ∈ s i, f i y) (a+b) :=
  (sum_est (fun i y => ‖f i y‖) hs hf).pos (size_nn _) (ofSeq_le_ofSeq.mpr (.of_forall fun _ => norm_sum_le ..))
lemma csum0 [Nonempty α] (f : ℕ → α → ℂ) (hs : Up X (num s) a)
    (hf : ∀ x, x ∈ᵤ s → Up X (size (seq f x)) 0) :
    Up X (size fun i => ∑ y ∈ s i, f i y) a := by simpa using csum f hs hf
lemma csum_wave [Nonempty α] (f : ℕ → α → ℝ) (hs : Up X (num s) a) :
    Up X (size fun i => ∑ y ∈ s i, wave (f i y)) a :=
  csum0 _ hs fun _ _ => wave0 X _

lemma csplit (f : ℕ → α → ℂ) (p : ℕ → α → Prop) [∀ i, DecidablePred (p i)]
    (h : Up X (size fun i => ∑ y ∈ (s i).filter (p i), f i y) a)
    (h' : Up X (size fun i => ∑ y ∈ (s i).filter (fun z => ¬p i z), f i y) a) :
    Up X (size fun i => ∑ y ∈ s i, f i y) a :=
  (h.cadd h').congr_c (.of_forall fun _ => (sum_filter_add_sum_filter_not ..).symm)

lemma Up.smaller (hx : Up X x a) (hy : Sz X y b) (h : a < b) : |x| < y := by
  simpa only [abs_of_pos hy.pos] using hx.lt hy.lo h

end Averaged
