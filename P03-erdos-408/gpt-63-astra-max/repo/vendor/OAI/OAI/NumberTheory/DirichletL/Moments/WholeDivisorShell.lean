module

public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization
public import Mathlib.Data.Int.Interval
public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDyadicCount
open scoped Classical
open Set CenteredMomentSectorLocalization

def indices (a b : ℝ) : Finset ℤ :=
  Finset.Icc ⌈Real.logb 2 a⌉ ⌊Real.logb 2 (4*b)⌋

lemma logb_dyadicScale (n : ℤ) : Real.logb 2 (dyadicScale n)=(n:ℝ) := by
  rw [dyadicScale,←Real.rpow_intCast,Real.logb_rpow (by norm_num : (0:ℝ)<2) <| by norm_num]

section
variable (a b : ℝ) (ha : 0<a)
include ha

lemma mem_indices_iff_scale (hb : 0<b) (n : ℤ) :
    n∈indices a b ↔ a≤dyadicScale n ∧ dyadicScale n≤4*b := by
  rw [indices,Finset.mem_Icc,Int.ceil_le,Int.le_floor, ←logb_dyadicScale n]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨Real.logb_le_logb (by norm_num) ha (dyadicScale_pos n) |>.mp h1,
      Real.logb_le_logb (by norm_num) (dyadicScale_pos n) (by positivity) |>.mp h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨Real.logb_le_logb_of_le (by norm_num) ha h1,
      Real.logb_le_logb_of_le (by norm_num) (dyadicScale_pos n) h2⟩

lemma mem_indices_iff_whole_support (hab : a≤b) (n : ℤ) :
    n∈indices a b ↔ ∃q∈Icc a b,q∈tsupport (dyadicWeight n) := by
  rw [mem_indices_iff_scale a b ha (ha.trans_le hab) n]
  constructor
  · rintro ⟨hlo,hhi⟩
    refine ⟨max a <| dyadicScale n/4,⟨le_max_left _ _,max_le hab <| by linarith⟩,?_⟩
    rw [dyadicWeight_tsupport_eq]
    grind
  · rintro ⟨q,hq,hq'⟩
    have hh := dyadicWeight_tsupport n hq'
    grind

end

lemma support_indices (a b q : ℝ) (ha : 0<a) (hq : q∈Icc a b)
    (n : ℤ) (hne : dyadicWeight n q≠0) : n∈indices a b :=
  mem_indices_iff_whole_support a b ha (hq.1.trans hq.2) n |>.mpr
    ⟨q,hq,subset_tsupport _ hne⟩

lemma logb_four_mul (b : ℝ) (hb : 0<b) :
    Real.logb 2 (4*b)=2+Real.logb 2 b := by
  rw [Real.logb_mul (by norm_num) hb.ne']
  congr 1
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.logb_pow]
  norm_num [Real.logb_self_eq_one]

theorem indices_card_bound (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (indices a b |>.card:ℝ)≤3+Real.logb 2 (b/a) := by
  have hb := ha.trans_le hab
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ha hab
  have hu := Int.ceil_lt_add_one <| Real.logb 2 a
  have hl := Int.sub_one_lt_floor <| Real.logb 2 <| 4*b
  have he := logb_four_mul b hb
  have hcard := Int.card_Icc_of_le _ _ <| by
    have hh : (⌈Real.logb 2 a⌉:ℝ)≤(⌊Real.logb 2 (4*b)⌋:ℝ)+1 := by linarith
    exact_mod_cast hh
  rw [show (indices a b |>.card:ℝ)=(⌊Real.logb 2 (4*b)⌋:ℝ)+1-(⌈Real.logb 2 a⌉:ℝ) by
    exact_mod_cast hcard,Real.logb_div hb.ne' ha.ne']
  linarith [Int.floor_le (Real.logb 2 <| 4*b),Int.le_ceil (Real.logb 2 a)]

lemma dyadic_partition_on_interval (a b q : ℝ) (ha : 0<a) (hq : q∈Icc a b) :
    (∑n∈indices a b,dyadicWeight n q)=1 := by
  rw [←dyadicWeight_partition q <| ha.trans_le hq.1]
  symm
  apply tsum_eq_sum
  intro n hn
  by_contra hne
  exact hn <| support_indices a b q ha hq n hne

lemma retained_integral_mem (R q : ℝ) (hq : 1≤q) (n : ℤ)
    (hr : Retained R n) (hne : dyadicWeight n q≠0) :
    n∈indices 1 (max 1 R) := by
  rw [mem_indices_iff_scale 1 (max 1 R) (by norm_num) (by positivity) n]
  exact ⟨hq.trans (dyadicWeight_support n hne).2.le,
    retained_scale_le R n hr |>.trans <| by linarith [le_max_right (1:ℝ) R]⟩

theorem indices_card_log_bound (C R Z a b : ℝ) (hC : 1≤C) (hR : 0≤R)
    (hZ : 1≤Z) (ha : 0<a) (hab : a≤b) (hratio : b/a≤C*Z^R) :
    (indices a b |>.card:ℝ)≤
      (3+Real.logb 2 C+R/Real.log 2)*(1+Real.log Z) := by
  have hb := ha.trans_le hab
  have hZp := zero_lt_one.trans_le hZ
  have hCp := zero_lt_one.trans_le hC
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (div_pos hb ha) hratio
  rw [Real.logb_mul hCp.ne' (Real.rpow_pos_of_pos hZp R).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hZp] at hlog
  apply indices_card_bound a b ha hab |>.trans
  have hc0 := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hC
  have hz0 := Real.log_nonneg hZ
  have hr0 := div_nonneg hR (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hp := mul_nonneg (show 0≤3+Real.logb 2 C by linarith) hz0
  rw [show R*Real.logb 2 Z=R/Real.log 2*Real.log Z by unfold Real.logb;ring] at hlog
  nlinarith

theorem four_indices_subpower (C R ε : ℝ) (hC : 1≤C) (hR : 0≤R) (hε : 0<ε) :
    ∃D : ℝ,0<D ∧ ∀ᶠZ : ℝ in Filter.atTop,
      ∀a b : Fin 4→ℝ,(∀j,0<a j) → (∀j,a j≤b j) →
      (∀j,b j/a j≤C*Z^R) →
      (Fintype.card (∀j:Fin 4,↥(indices (a j) <| b j)):ℝ)≤D*Z^ε := by
  let K := 3+Real.logb 2 C+R/Real.log 2
  have hK : 0<K := by
    have hc := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hC
    have hr := div_nonneg hR (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    dsimp [K]
    linarith
  have hlog := isLittleO_log_rpow_rpow_atTop (4:ℝ) hε |>.bound (by norm_num : (0:ℝ)<1)
  refine ⟨16*K^4,by positivity,?_⟩
  filter_upwards [hlog,Filter.eventually_ge_atTop (Real.exp 1),Filter.eventually_ge_atTop (1:ℝ)] with Z hlog hZexp hZ
  intro a b ha hab hratio
  have hZp := zero_lt_one.trans_le hZ
  have hz : 1≤Real.log Z := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos (1:ℝ)) hZexp)
  have hp : Real.log Z^4≤Z^ε := by
    apply le_abs_self _ |>.trans
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,
      abs_of_nonneg <| Real.rpow_nonneg hZp.le _,one_mul] using hlog
  have hcard : (Fintype.card (∀j:Fin 4,↥(indices (a j) <| b j)):ℝ)≤(K*(1+Real.log Z))^4 := by
    rw [Fintype.card_pi]
    push_cast
    calc
      _ ≤ ∏j:Fin 4,K*(1+Real.log Z) := by
        apply Finset.prod_le_prod₀ <| by intros;positivity
        intro j hj
        simpa only [Fintype.card_coe] using indices_card_log_bound C R Z (a j) (b j) hC hR hZ (ha j) (hab j) <| hratio j
      _ = _ := by simp
  calc
    _ ≤ (K*(2*Real.log Z))^4 := le_trans hcard <| by gcongr;linarith
    _ ≤ _ := le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left hp <| by positivity

end OAI.SevenEighths.CenteredMomentDyadicCount

namespace OAI.SevenEighths.CenteredMomentWholeDivisorShell
open scoped Classical
open Filter UniqueFactorizationMonoid CenteredMomentDyadicCount CenteredMomentSectorLocalization

lemma moebius_norm_le_one (D : EisIdeal) : ‖(moebius D:ℂ)‖≤1 := by
  by_cases hD : Squarefree D
  · simp [*]
  · simp [*]

lemma squarefree_of_moebius_ne_zero (D : EisIdeal) (hD : (moebius D:ℂ)≠0) : Squarefree D := by
  by_contra hn
  exact hD <| by rw [moebius_of_not_squarefree hn,Int.cast_zero]

section
variable (Ds : EisIdeals)

def live : EisIdeals := Ds.filter fun D=>(moebius D:ℂ)≠0

section
variable (D : EisIdeal)

lemma mem_live :
    D∈live Ds ↔ D∈Ds ∧ (moebius D:ℂ)≠0 := Finset.mem_filter

lemma live_squarefree (hD : D∈live Ds) : Squarefree D :=
  squarefree_of_moebius_ne_zero D (mem_live Ds D |>.mp hD).2

lemma live_norm_one (hD : D∈live Ds) : 1≤𝒩 D := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (live_squarefree Ds D hD).ne_zero

end

theorem sum_norm_moebius_live (f : EisIdeal→ℝ) :
    (∑D∈Ds,‖(moebius D:ℂ)‖*f D)=∑D∈live Ds,‖(moebius D:ℂ)‖*f D := by
  symm
  apply Finset.sum_subset <| Finset.filter_subset _ _
  intro D hD hn
  rw [show (moebius D:ℂ)=0 by
    by_contra hne
    exact hn <| mem_live Ds D |>.mpr ⟨hD,hne⟩,norm_zero,zero_mul]

end

def normKey (D : EisIdeal) : ℤ := ⌊Real.logb 2 𝒩 D⌋

section
variable (Ds : EisIdeals)

def shell (n : ℤ) : EisIdeals := live Ds |>.filter fun D=>normKey D=n
def selectedShells : Finset ℤ := live Ds |>.image normKey

end

lemma normKey_eq_iff (D : EisIdeal) (hD : D≠0) (n : ℤ) :
    normKey D=n ↔ dyadicScale n≤𝒩 D ∧ 𝒩 D<2*dyadicScale n := by
  have hn : 0<𝒩 D := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD
  have hl := Real.logb_le_logb (by norm_num : (1:ℝ)<2) (dyadicScale_pos n) hn
  have hu := Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) hn <| dyadicScale_pos <| n+1
  simp only [logb_dyadicScale,Int.cast_add,Int.cast_one] at hl hu
  rw [normKey,Int.floor_eq_iff,←hl,←dyadicScale_add,←hu]

section
variable (Ds : EisIdeals)

lemma mem_shell_iff (n : ℤ) (D : EisIdeal) :
    D∈shell Ds n ↔ D∈Ds ∧ (moebius D:ℂ)≠0 ∧
      dyadicScale n≤𝒩 D ∧ 𝒩 D<2*dyadicScale n := by
  rw [shell,Finset.mem_filter]
  constructor
  · rintro ⟨hd,hk⟩
    exact ⟨mem_live Ds D |>.mp hd |>.1,mem_live Ds D |>.mp hd |>.2,
      normKey_eq_iff D (live_squarefree Ds D hd).ne_zero n |>.mp hk⟩
  · rintro ⟨hd,hm,hlo,hhi⟩
    exact ⟨mem_live Ds D |>.mpr ⟨hd,hm⟩,
      normKey_eq_iff D (squarefree_of_moebius_ne_zero D hm).ne_zero n |>.mpr ⟨hlo,hhi⟩⟩

theorem sum_norm_moebius_shells (f : EisIdeal→ℝ) :
    (∑D∈Ds,‖(moebius D:ℂ)‖*f D)=
      ∑n∈selectedShells Ds,∑D∈shell Ds n,‖(moebius D:ℂ)‖*f D := by
  rw [sum_norm_moebius_live]
  exact Finset.sum_fiberwise_of_maps_to (fun D hD=>Finset.mem_image.mpr ⟨D,hD,rfl⟩) _ |>.symm

lemma selected_scale_bounds (Y : ℝ)
    (hY : ∀D∈Ds,(moebius D:ℂ)≠0 → 𝒩 D≤Y)
    (n : ℤ) (hn : n∈selectedShells Ds) :
    1≤dyadicScale n ∧ dyadicScale n≤Y := by
  obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hn
  have hd:=live_squarefree Ds D hD
  have hnorm:=live_norm_one Ds D hD
  have hkey : 0≤normKey D := Int.floor_nonneg.mpr
    <| Real.logb_nonneg (by norm_num : (1:ℝ)<2) hnorm
  have hscale : 1≤dyadicScale (normKey D) := by
    simpa only [dyadicScale,zpow_zero] using
      zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) hkey
  exact ⟨hscale,normKey_eq_iff D hd.ne_zero _ |>.mp rfl |>.1.trans
    <| hY D (mem_live Ds D |>.mp hD).1 (mem_live Ds D |>.mp hD).2⟩

lemma selected_subset_indices (Y : ℝ) (hY : 1≤Y)
    (hbound : ∀D∈Ds,(moebius D:ℂ)≠0 → 𝒩 D≤Y) :
    selectedShells Ds⊆indices 1 Y := by
  intro n hn
  have hh:=selected_scale_bounds Ds Y hbound n hn
  exact mem_indices_iff_scale 1 Y (by norm_num) (zero_lt_one.trans_le hY) n |>.mpr
    ⟨hh.1,hh.2.trans <| by linarith⟩

end

theorem selected_card_log (B Z : ℝ) (hB : 0≤B) (hZ : 1≤Z)
    (Ds : EisIdeals)
    (hbound : ∀D∈Ds,(moebius D:ℂ)≠0 → 𝒩 D≤Z^B) :
    (selectedShells Ds |>.card:ℝ)≤(3+B/Real.log 2)*(1+Real.log Z) := by
  have hY := Real.one_le_rpow hZ hB
  have hc : (selectedShells Ds |>.card:ℝ)≤(indices 1 <| Z^B).card := by
    exact_mod_cast Finset.card_le_card <| selected_subset_indices Ds (Z^B) hY hbound
  have hi:=indices_card_log_bound 1 B Z 1 (Z^B) le_rfl hB hZ (by norm_num) hY
    <| by simp
  exact hc.trans <| by simpa using hi

theorem selected_card_subpower (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Ds:EisIdeals,
      (∀D∈Ds,(moebius D:ℂ)≠0 → 𝒩 D≤Z^B) →
      (selectedShells Ds |>.card:ℝ)≤C*Z^δ := by
  let C:=2*(3+B/Real.log 2)
  have hC : 0<C := by
    have hh:=div_nonneg hB (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    dsimp [C];linarith
  have ht:=isLittleO_log_rpow_rpow_atTop (1:ℝ) hδ |>.bound (by norm_num : (0:ℝ)<1)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop (Real.exp 1)] with Z ht hZ
  have hz := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1) |>.trans_le hZ
  have hl : 1≤Real.log Z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hZ
  have hp : Real.log Z≤Z^δ := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤Real.log Z),
      abs_of_nonneg <| Real.rpow_nonneg (zero_lt_one.trans hz).le _,one_mul] using ht
  refine ⟨hz,?_⟩
  intro Ds hb
  apply selected_card_log B Z hB hz.le Ds hb |>.trans
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hp (by positivity)]

lemma shell_member_data (Ds : EisIdeals) (n : ℤ) (D : EisIdeal)
    (hD : D∈shell Ds n) :
    D∈Ds ∧ (moebius D:ℂ)≠0 ∧ Squarefree D ∧ D≠0 ∧
      dyadicScale n≤𝒩 D ∧ 𝒩 D<2*dyadicScale n := by
  have hh:=mem_shell_iff Ds n D |>.mp hD
  have hs:=squarefree_of_moebius_ne_zero D hh.2.1
  exact ⟨hh.1,hh.2.1,hs,hs.ne_zero,hh.2.2⟩

end OAI.SevenEighths.CenteredMomentWholeDivisorShell
