module

public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Moments.ActiveSource
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialData

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonHarmonicMass
open scoped Classical
open IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentRankinRadical
open CenteredMomentRankinLabels CenteredMomentDivisorAllocation CenteredMomentWholeDivisorShell
open CenteredMomentDyadicCount CenteredMomentSectorLocalization

abbrev Label := (EisIdeal × EisIdeal) × EisIdeals

def Valid (s : EisIdeal) (v : Label) : Prop :=
  v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 ∧ primeSupport v.1.1 = primeSupport v.1.2 ∧
  s ∣ v.1.1 ∧ s ∣ v.1.2 ∧ v.2 ⊆ primeSupport (commonRadical v.1.1 v.1.2)

def weight (v : Label) : ℝ := 1 / Real.sqrt (𝒩 v.1.1*v.1.2.absNorm)

lemma commonRadical_norm_le (I J : EisIdeal) (hI : I≠0) (hJ : J≠0) :
    𝒩 (commonRadical I J) ≤ min 𝒩 I J.absNorm := by
  have hd : commonRadical I J ∣ I ∧ commonRadical I J ∣ J := by
    constructor <;> apply squarefree_dvd_iff _ _ (commonRadical_squarefree I J) |>.mpr
    · intro P hP
      rw [commonRadical_support] at hP
      exact dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp hP).1
    · intro P hP
      rw [commonRadical_support] at hP
      exact dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp hP).2
  apply le_min
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI)
      <| map_dvd Ideal.absNorm hd.1
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ)
      <| map_dvd Ideal.absNorm hd.2

lemma min_le_sqrt_mul (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    min x y ≤ Real.sqrt (x*y) := by
  apply Real.le_sqrt (le_min hx hy) (mul_nonneg hx hy) |>.mpr
  rcases le_total x y with h|h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

lemma shell_scalar (e Y x y : ℝ) (he : 0<e) (hx : 0<x) (hy : 0<y)
    (hY : min x y ≤ Y) :
    (2*min x y)^(1+e)/Real.sqrt (x*y) ≤ 2^(1+e)*Y^e := by
  have hm := lt_min hx hy
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hm.le,
    Real.rpow_add hm,Real.rpow_one]
  have hp := Real.rpow_le_rpow hm.le hY he.le
  have hs := min_le_sqrt_mul x y hx.le hy.le
  apply div_le_iff₀ (Real.sqrt_pos.2 <| mul_pos hx hy) |>.mpr
  calc
    _ ≤ 2^(1+e)*(Real.sqrt (x*y)*Y^e) := by gcongr
    _ = _ := by ring

theorem shell_bound (e : ℝ) (he : 0<e) :
    ∃C : ℝ,0<C ∧ ∀(s : EisIdeal),Squarefree s → s≠0 →
      ∀(S : Finset Label),(∀v∈S,Valid s v) → ∀Y T₁ T₂ : ℝ,
      0<T₁ → 0<T₂ → min T₁ T₂≤Y →
      (∀v∈S,𝒩 v.1.1≤Y ∧ 𝒩 v.1.2≤Y) →
      (∀v∈S,T₁≤𝒩 v.1.1 ∧ 𝒩 v.1.1<2*T₁ ∧
        T₂≤𝒩 v.1.2 ∧ 𝒩 v.1.2<2*T₂) →
      (∑v∈S,weight v)≤C*Y^(3*e)/𝒩 s := by
  obtain ⟨C,hC,hcount⟩ := partitioned_common_pair_count e e he he
  refine ⟨C*2^(1+e),by positivity,?_⟩
  intro s hs hs0 S hS Y T₁ T₂ hT₁ hT₂ hTY hN hshell
  have hY := lt_min hT₁ hT₂ |>.trans_le hTY
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  have hsq := Real.sqrt_pos.2 <| mul_pos hT₁ hT₂
  have hc := hcount s hs hs0 S (fun v hv=>⟨hS v hv |>.1,hS v hv |>.2.1⟩)
    (fun v hv=>hS v hv |>.2.2.1) (fun v hv=>⟨hS v hv |>.2.2.2.1,hS v hv |>.2.2.2.2.1⟩)
    (fun v hv=>hS v hv |>.2.2.2.2.2) Y Y (2*min T₁ T₂) hY hY (by positivity) hN <| by
      intro v hv
      apply commonRadical_norm_le _ _ (hS v hv).1 (hS v hv).2.1 |>.trans
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
      exact min_le_min (hshell v hv).2.1.le (hshell v hv).2.2.2.le
  calc
    _ ≤ ∑_v∈S,1/Real.sqrt (T₁*T₂) := by
      apply Finset.sum_le_sum
      intro v hv
      apply one_div_le_one_div_of_le hsq
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (hshell v hv).1 (hshell v hv).2.2.1 hT₂.le <| hT₁.le.trans (hshell v hv).1
    _ = _ := by simp [div_eq_mul_inv]
    _ ≤ C*Y^e*Y^e/𝒩 s*((2*min T₁ T₂)^(1+e)/Real.sqrt (T₁*T₂)) :=
      le_of_le_of_eq (div_le_div_of_nonneg_right hc hsq.le) <| by ring
    _ ≤ C*2^(1+e)*Y^(3*e)/𝒩 s :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (shell_scalar e Y T₁ T₂ he hT₁ hT₂ hTY) <| by positivity) <| by
      rw [show 3*e=e+e+e by ring,Real.rpow_add hY,Real.rpow_add hY]
      ring

def key (v : Label) : ℤ×ℤ := (normKey v.1.1,normKey v.1.2)
def keys (S : Finset Label) : Finset (ℤ×ℤ) := S.image key
def shell (S : Finset Label) (n : ℤ×ℤ) : Finset Label := S.filter fun v=>key v=n

lemma norm_scale_bounds (I : EisIdeal) (hI : I≠0) (Y : ℝ) (hY : 𝒩 I≤Y) :
    1≤dyadicScale (normKey I) ∧ dyadicScale (normKey I)≤Y := by
  have hn : 1≤𝒩 I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hk := Int.floor_nonneg.mpr
    <| Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn
  refine ⟨?_,normKey_eq_iff I hI _ |>.mp rfl |>.1.trans hY⟩
  exact zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) hk

lemma shell_norm_bounds (S : Finset Label) (n : ℤ×ℤ) (v : Label)
    (hv : v∈shell S n) (hC : v.1.1≠0) (hD : v.1.2≠0) :
    dyadicScale n.1≤𝒩 v.1.1 ∧ 𝒩 v.1.1<2*dyadicScale n.1 ∧
    dyadicScale n.2≤𝒩 v.1.2 ∧ 𝒩 v.1.2<2*dyadicScale n.2 := by
  have he := Finset.mem_filter.mp hv |>.2
  have h₁ := normKey_eq_iff v.1.1 hC n.1 |>.mp <| congrArg Prod.fst he
  exact ⟨h₁.1,h₁.2,(normKey_eq_iff v.1.2 hD n.2 |>.mp <| congrArg Prod.snd he)⟩

theorem sum_shells (S : Finset Label) (f : Label→ℝ) :
    (∑v∈S,f v)=∑n∈keys S,∑v∈shell S n,f v := Finset.sum_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _ |>.symm

lemma keys_card_log (B Z : ℝ) (hB : 0≤B) (hZ : 1≤Z) (S : Finset Label)
    (h0 : ∀v∈S,v.1.1≠0 ∧ v.1.2≠0)
    (hN : ∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) :
    (keys S |>.card:ℝ)≤(3+B/Real.log 2)^2*(1+Real.log Z)^2 := by
  have hsub : keys S ⊆ (indices 1 <| Z^B)×ˢ(indices 1 <| Z^B) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    have hc := norm_scale_bounds v.1.1 (h0 v hv).1 (Z^B) (hN v hv).1
    have hd := norm_scale_bounds v.1.2 (h0 v hv).2 (Z^B) (hN v hv).2
    apply Finset.mem_product.mpr
    constructor
    · exact mem_indices_iff_scale 1 (Z^B) (by norm_num) (by positivity) _ |>.mpr
        ⟨hc.1,hc.2.trans <| by linarith⟩
    · exact mem_indices_iff_scale 1 (Z^B) (by norm_num) (by positivity) _ |>.mpr
        ⟨hd.1,hd.2.trans <| by linarith⟩
  have hc : (keys S |>.card:ℝ)≤(indices 1 (Z^B) |>.card:ℝ)^2 := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_product] at hh
    exact_mod_cast (by simpa only [pow_two] using hh)
  have hi := indices_card_log_bound 1 B Z 1 (Z^B) le_rfl hB hZ (by norm_num) (Real.one_le_rpow hZ hB) <| by simp
  simp only [Real.logb_one,add_zero] at hi
  nlinarith

theorem polynomial_cap_log_bound (B e : ℝ) (hB : 0≤B) (he : 0<e) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,1≤Z → ∀s : EisIdeal,Squarefree s → s≠0 →
      ∀S : Finset Label,(∀v∈S,Valid s v) →
      (∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) →
      (∑v∈S,weight v)≤C*Z^(3*B*e)*(1+Real.log Z)^2/𝒩 s := by
  obtain ⟨C,hC,hbound⟩ := shell_bound e he
  let K := 3+B/Real.log 2
  refine ⟨C*K^2,by positivity,?_⟩
  intro Z hZ s hs hs0 S hS hN
  have hz := zero_lt_one.trans_le hZ
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  have hb (n : ℤ×ℤ) (hn : n∈keys S) :
      (∑v∈shell S n,weight v)≤C*(Z^B)^(3*e)/𝒩 s := by
    obtain ⟨v,hv,hkey⟩ := Finset.mem_image.mp hn
    have hc := norm_scale_bounds v.1.1 (hS v hv).1 (Z^B) (hN v hv).1
    exact hbound s hs hs0 (shell S n) (fun w hw=>hS w (Finset.mem_filter.mp hw).1)
      (Z^B) (dyadicScale n.1) (dyadicScale n.2) (dyadicScale_pos _) (dyadicScale_pos _) (by
        have heq : normKey v.1.1=n.1 := congrArg Prod.fst hkey
        exact min_le_left _ _ |>.trans <| heq ▸ hc.2)
      (fun w hw=>hN w (Finset.mem_filter.mp hw).1)
      fun w hw=>shell_norm_bounds S n w hw (hS w (Finset.mem_filter.mp hw).1).1
        (hS w (Finset.mem_filter.mp hw).1).2.1
  have hk := keys_card_log B Z hB hZ S (fun v hv=>⟨hS v hv |>.1,hS v hv |>.2.1⟩) hN
  rw [sum_shells]
  calc
    _ ≤ (keys S |>.card:ℝ)*(C*(Z^B)^(3*e)/𝒩 s) :=
      le_of_le_of_eq (Finset.sum_le_sum hb) <| by simp
    _ ≤ C*K^2*Z^(3*B*e)*(1+Real.log Z)^2/𝒩 s :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hk <| by positivity) <| by
      rw [←Real.rpow_mul hz.le,show B*(3*e)=3*B*e by ring]
      ring

lemma log_square_subpower (d : ℝ) (hd : 0<d) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,1≤Z → (1+Real.log Z)^2≤C*Z^d := by
  let a := d/2
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨(1+1/a)^2,by positivity,?_⟩
  intro Z hZ
  have hz := zero_lt_one.trans_le hZ
  have hp := Real.one_le_rpow hZ ha.le
  have hl := Real.log_le_rpow_div hz.le ha
  calc
    _ ≤ ((1+1/a)*Z^a)^2 := by
      apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ]) <| by
        calc
          _ ≤ Z^a+Z^a/a := add_le_add hp hl
          _ = _ := by ring
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hz.le]
      congr 2
      ring

theorem common_harmonic_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,2≤Z → ∀s : EisIdeal,Squarefree s → s≠0 →
      ∀S : Finset Label,(∀v∈S,Valid s v) →
      (∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) →
      (∑v∈S,1/Real.sqrt (𝒩 v.1.1*v.1.2.absNorm))≤C*Z^δ/𝒩 s := by
  let e := δ/(6*(B+1))
  have he : 0<e := by dsimp [e]; positivity
  have hbudget : 3*B*e+δ/2≤δ := by
    have hh : e*(6*(B+1))=δ := div_mul_cancel₀ δ <| by positivity
    nlinarith
  obtain ⟨C,hC,hbound⟩ := polynomial_cap_log_bound B e hB he
  obtain ⟨D,hD,hlog⟩ := log_square_subpower (δ/2) <| by positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro Z hZ s hs hs0 S hS hN
  have hz : 0<Z := by linarith
  have hZ1 : 1≤Z := by linarith
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  calc
    _ ≤ C*Z^(3*B*e)*(D*Z^(δ/2))/𝒩 s :=
      le_trans (hbound Z hZ1 s hs hs0 S hS hN) <| by gcongr; exact hlog Z hZ1
    _ = C*D*Z^(3*B*e+δ/2)/𝒩 s := by rw [Real.rpow_add hz]; ring
    _ ≤ _ := by
      gcongr

end OAI.SevenEighths.CenteredMomentCommonHarmonicMass

namespace OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass
open scoped Classical
open CenteredMomentRankinRadical CenteredMomentRankinLabels CenteredMomentWholeDivisorShell
open CenteredMomentDyadicCount CenteredMomentSectorLocalization
open CenteredMomentCommonHarmonicMass (Label Valid commonRadical_norm_le norm_scale_bounds log_square_subpower)

def weight (v : Label) : ℝ := 1/𝒩 (commonRadical v.1.1 v.1.2)
def key (v : Label) : ℤ := normKey <| commonRadical v.1.1 v.1.2
def keys (S : Finset Label) : Finset ℤ := S.image key
def shell (S : Finset Label) (n : ℤ) : Finset Label := S.filter fun v=>key v=n

lemma radical_ne_zero (v : Label) : commonRadical v.1.1 v.1.2≠0 :=
  Squarefree.ne_zero <| commonRadical_squarefree _ _

lemma shell_scalar (e Y T : ℝ) (he : 0<e) (hT : 0<T) (hTY : T≤Y) :
    (2*T)^(1+e)/T≤2^(1+e)*Y^e := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hT.le,
    Real.rpow_add hT,Real.rpow_one]
  calc
    _ = 2^(1+e)*T^e := by field_simp
    _ ≤ _ := by gcongr

theorem shell_bound (e : ℝ) (he : 0<e) :
    ∃C : ℝ,0<C ∧ ∀s : EisIdeal,Squarefree s → s≠0 →
      ∀S : Finset Label,(∀v∈S,Valid s v) → ∀Y T : ℝ,0<T → T≤Y →
      (∀v∈S,𝒩 v.1.1≤Y ∧ 𝒩 v.1.2≤Y) →
      (∀v∈S,T≤𝒩 (commonRadical v.1.1 v.1.2) ∧
        𝒩 (commonRadical v.1.1 v.1.2)<2*T) →
      (∑v∈S,weight v)≤C*Y^(3*e)/𝒩 s := by
  obtain ⟨C,hC,hcount⟩ := partitioned_common_pair_count e e he he
  refine ⟨C*2^(1+e),by positivity,?_⟩
  intro s hs hs0 S hS Y T hT hTY hN hshell
  have hY := hT.trans_le hTY
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  have hc := hcount s hs hs0 S (fun v hv=>⟨hS v hv |>.1,hS v hv |>.2.1⟩)
    (fun v hv=>hS v hv |>.2.2.1) (fun v hv=>⟨hS v hv |>.2.2.2.1,hS v hv |>.2.2.2.2.1⟩)
    (fun v hv=>hS v hv |>.2.2.2.2.2) Y Y (2*T) hY hY (by positivity) hN
    fun v hv=>hshell v hv |>.2.le
  calc
    _ ≤ ∑_v∈S,1/T := by
      apply Finset.sum_le_sum
      intro v hv
      exact one_div_le_one_div_of_le hT (hshell v hv).1
    _ = _ := by simp [div_eq_mul_inv]
    _ ≤ _ :=
      div_le_div_of_nonneg_right hc hT.le
    _ ≤ C*Y^e*Y^e/𝒩 s*(2^(1+e)*Y^e) :=
      le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left (shell_scalar e Y T he hT hTY) <| by positivity
    _ = _ := by
      rw [show 3*e=e+e+e by ring,Real.rpow_add hY,Real.rpow_add hY]
      ring

lemma shell_norm_bounds (S : Finset Label) (n : ℤ) (v : Label) (hv : v∈shell S n) :
    dyadicScale n≤𝒩 (commonRadical v.1.1 v.1.2) ∧
    𝒩 (commonRadical v.1.1 v.1.2)<2*dyadicScale n := normKey_eq_iff _ (radical_ne_zero v) n |>.mp (Finset.mem_filter.mp hv).2

theorem sum_shells (S : Finset Label) (f : Label→ℝ) :
    (∑v∈S,f v)=∑n∈keys S,∑v∈shell S n,f v := Finset.sum_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _ |>.symm

lemma keys_card_log (B Z : ℝ) (hB : 0≤B) (hZ : 1≤Z) (S : Finset Label)
    (h0 : ∀v∈S,v.1.1≠0 ∧ v.1.2≠0)
    (hN : ∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) :
    (keys S |>.card:ℝ)≤(3+B/Real.log 2)*(1+Real.log Z) := by
  have hsub : keys S ⊆ indices 1 (Z^B) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    have hc := norm_scale_bounds _ (radical_ne_zero v) (Z^B) <| commonRadical_norm_le _ _ (h0 v hv).1 (h0 v hv).2 |>.trans
      <| min_le_left _ _ |>.trans (hN v hv).1
    exact mem_indices_iff_scale 1 (Z^B) (by norm_num) (by positivity) _ |>.mpr
      ⟨hc.1,hc.2.trans <| by linarith⟩
  have hc : (keys S |>.card:ℝ)≤(indices 1 (Z^B) |>.card:ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hi := indices_card_log_bound 1 B Z 1 (Z^B) le_rfl hB hZ (by norm_num) (Real.one_le_rpow hZ hB) <| by simp
  simp only [Real.logb_one,add_zero] at hi
  exact hc.trans hi

theorem polynomial_cap_log_bound (B e : ℝ) (hB : 0≤B) (he : 0<e) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,1≤Z → ∀s : EisIdeal,Squarefree s → s≠0 →
      ∀S : Finset Label,(∀v∈S,Valid s v) →
      (∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) →
      (∑v∈S,weight v)≤C*Z^(3*B*e)*(1+Real.log Z)/𝒩 s := by
  obtain ⟨C,hC,hbound⟩ := shell_bound e he
  let K := 3+B/Real.log 2
  refine ⟨C*K,by positivity,?_⟩
  intro Z hZ s hs hs0 S hS hN
  have hz := zero_lt_one.trans_le hZ
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  have hb (n : ℤ) (hn : n∈keys S) :
      (∑v∈shell S n,weight v)≤C*(Z^B)^(3*e)/𝒩 s := by
    obtain ⟨v,hv,hkey⟩ := Finset.mem_image.mp hn
    have hc := norm_scale_bounds _ (radical_ne_zero v) (Z^B) <| commonRadical_norm_le _ _ (hS v hv).1 (hS v hv).2.1 |>.trans
      <| min_le_left _ _ |>.trans (hN v hv).1
    exact hbound s hs hs0 (shell S n) (fun w hw=>hS w (Finset.mem_filter.mp hw).1)
      (Z^B) (dyadicScale n) (dyadicScale_pos _) (by
        exact hkey ▸ hc.2)
      (fun w hw=>hN w (Finset.mem_filter.mp hw).1)
      <| shell_norm_bounds S n
  have hk := keys_card_log B Z hB hZ S (fun v hv=>⟨hS v hv |>.1,hS v hv |>.2.1⟩) hN
  rw [sum_shells]
  calc
    _ ≤ (keys S |>.card:ℝ)*(C*(Z^B)^(3*e)/𝒩 s) :=
      le_of_le_of_eq (Finset.sum_le_sum hb) <| by simp
    _ ≤ C*K*Z^(3*B*e)*(1+Real.log Z)/𝒩 s :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hk <| by positivity) <| by
      rw [←Real.rpow_mul hz.le,show B*(3*e)=3*B*e by ring]
      ring

theorem common_radical_harmonic_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,2≤Z → ∀s : EisIdeal,Squarefree s → s≠0 →
      ∀S : Finset Label,(∀v∈S,Valid s v) →
      (∀v∈S,𝒩 v.1.1≤Z^B ∧ 𝒩 v.1.2≤Z^B) →
      (∑v∈S,1/𝒩 (commonRadical v.1.1 v.1.2))≤C*Z^δ/𝒩 s := by
  let e := δ/(6*(B+1))
  have he : 0<e := by dsimp [e]; positivity
  have hbudget : 3*B*e+δ/2≤δ := by
    have hh : e*(6*(B+1))=δ := div_mul_cancel₀ δ <| by positivity
    nlinarith
  obtain ⟨C,hC,hbound⟩ := polynomial_cap_log_bound B e hB he
  obtain ⟨D,hD,hlog⟩ := log_square_subpower (δ/2) <| by positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro Z hZ s hs hs0 S hS hN
  have hz : 0<Z := by linarith
  have hZ1 : 1≤Z := by linarith
  have hsn : 0<𝒩 s := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs0
  have hl : 1+Real.log Z≤D*Z^(δ/2) := by
    have hn := Real.log_nonneg hZ1
    exact (show 1+Real.log Z≤(1+Real.log Z)^2 by nlinarith).trans <| hlog Z hZ1
  calc
    _ ≤ C*Z^(3*B*e)*(D*Z^(δ/2))/𝒩 s :=
      le_trans (hbound Z hZ1 s hs hs0 S hS hN) <| by gcongr
    _ = C*D*Z^(3*B*e+δ/2)/𝒩 s := by rw [Real.rpow_add hz]; ring
    _ ≤ _ := by
      gcongr

end OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass

namespace OAI.SevenEighths.CenteredMomentSecondActiveCount
open scoped Classical
open CenteredMomentSourceRow CenteredMomentActiveSource CenteredMomentFirstSectors
open CenteredMomentCompleteCommon CenteredMomentRankinRadical

variable (S : EisIdeals) (β : EisIdeal→ℂ)

section
variable (Y : ℝ)

def commonShell : Finset (EisIdeal×EisIdeal) :=
  commonLabels (supportedColumns <| activeSource S β) (supportedColumns <| activeSource S β) |>.filter
    fun p=>𝒩 (commonRadical p.1 p.2)≤Y

def partitionLabels :
    Finset ((EisIdeal×EisIdeal)×EisIdeals) :=
  commonShell S β Y |>.biUnion fun p=>IdealMobiusDivisorSum.primeSupport (commonRadical p.1 p.2) |>.powerset.image
    fun U=>(p,U)

theorem mem_partitionLabels (p : (EisIdeal×EisIdeal)×EisIdeals) :
    p∈partitionLabels S β Y ↔ p.1∈commonShell S β Y ∧
      p.2⊆IdealMobiusDivisorSum.primeSupport (commonRadical p.1.1 p.1.2) := by
  simp only [partitionLabels,Finset.mem_biUnion,Finset.mem_image,Finset.mem_powerset]
  constructor
  · rintro ⟨q,hq,U,hU,rfl⟩
    exact ⟨hq,hU⟩
  · rintro ⟨hp,hU⟩
    exact ⟨p.1,hp,p.2,hU,rfl⟩

end

theorem active_common_data (s : EisIdeal)
    (hs : Squarefree s) (hmask : ∀I∈S,β I≠0 → s∣I) (Y : ℝ)
    (p : EisIdeal×EisIdeal) (hp : p∈commonShell S β Y) :
    p.1≠0 ∧ p.2≠0 ∧ CompletedGauss.primeSupport p.1=CompletedGauss.primeSupport p.2 ∧
      s∣p.1 ∧ s∣p.2 := by
  have hm := Finset.mem_filter.mp hp |>.1
  obtain ⟨I,hi,J,hj,hIs,hJs,hβi,hβj,hC,hD⟩ := commonLabel_witnesses S β p.1 p.2 hm
  have hsR := old_mask_dvd_commonRadical s I J hs hIs.1 hJs.1 (hmask I hi hβi) <| hmask J hj hβj
  refine ⟨hC ▸ commonPart_ne_zero I J,hD ▸ commonPart_ne_zero J I,?_,?_,?_⟩
  · rw [←hC,←hD]
    exact commonParts_equal_support I J
  · rw [←hC]
    exact hsR.trans <| commonRadical_dvd_commonPart I J
  · rw [←hD]
    have hr : commonRadical I J=commonRadical J I := by unfold commonRadical;rw [Finset.inter_comm]
    rw [hr] at hsR
    exact hsR.trans <| commonRadical_dvd_commonPart J I

end OAI.SevenEighths.CenteredMomentSecondActiveCount

namespace OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic
open scoped Classical
open CenteredMomentCommonRadialData CenteredMomentSourceProfileMass CenteredMomentSourceMass
open CenteredMomentSupportedZeroEnergy CenteredMomentSourceZeroEnergy
open CenteredMomentSecondActiveCount CenteredMomentActiveSource
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

variable (s:Input ι)

def coefficient (R seed:EisIdeal) : EisIdeal→ℂ:=
  finiteColumnCoefficient (Fintype.piFinset s.pools)
    <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed

def sourceRadius :ℝ:=(∏i,s.hi i)*s.b₁*s.b₂*(s.X₁*s.X₂)*(∏i,s.P i)

section
variable (R seed I:EisIdeal)

omit [DecidableEq ι] in
 theorem original_column_mask (h:coefficient s R seed I≠0):
    seed∣I:=by
  obtain ⟨v,hv,hv0,he⟩:=finiteColumnCoefficient_witness (Fintype.piFinset s.pools)
    (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) I h
  rw [←he]
  by_contra hn
  apply hv0
  simp only [profileCoefficient,hn,ite_false,mul_zero]

omit [DecidableEq ι] in
 theorem original_column_norm
    (hz₁:s.W₁ 0=0) (hz₂:s.W₂ 0=0) (h:coefficient s R seed I≠0):
    I≠0 ∧ 𝒩 I≤sourceRadius s:=by
  obtain ⟨v,hv,hv0,he⟩:=finiteColumnCoefficient_witness (Fintype.piFinset s.pools)
    (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) I h
  have hz (i:ι):s.W i 0=0:=by
    by_contra hn
    have hh:=s.support i hn |>.1
    linarith [s.lo_pos i]
  have hh:=profileCoefficient_product_bound R s.ν s.W s.P s.hi s.W₁ s.W₂ s.b₁ s.b₂
    s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed s.P_pos s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos
    one_ne_zero one_ne_zero rfl s.same_product hz hz₁ hz₂
    (fun i x hx=>s.support i hx |>.2) (fun x hx=>s.support₁ hx) (fun x hx=>s.support₂ hx) v hv0
  rw [he] at hh
  simpa only [sourceRadius,map_one,Nat.cast_one,mul_one,div_one] using hh

end

omit [DecidableEq ι] in
 theorem actual_common_gates (R seed:EisIdeal) (hs:Squarefree seed)
    (hz₁:s.W₁ 0=0) (hz₂:s.W₂ 0=0) (C D:EisIdeal)
    (hlabel:(C,D)∈CenteredMomentFirstSectors.commonLabels
      (CenteredMomentSourceRow.supportedColumns <| activeSource (finiteColumns <| Fintype.piFinset s.pools) <| coefficient s R seed)
      (CenteredMomentSourceRow.supportedColumns <| activeSource (finiteColumns <| Fintype.piFinset s.pools) <| coefficient s R seed)):
    C≠0 ∧ D≠0 ∧ CompletedGauss.primeSupport C=CompletedGauss.primeSupport D ∧
      seed∣C ∧ seed∣D ∧ 𝒩 C≤sourceRadius s ∧ 𝒩 D≤sourceRadius s:=by
  let S:=finiteColumns <| Fintype.piFinset s.pools
  let β:=coefficient s R seed
  have hm (I:EisIdeal) (_:I∈S) (hI:β I≠0) :=original_column_mask s R seed I hI
  have hh:=active_common_data S β seed hs hm _ (C,D) <| Finset.mem_filter.mpr ⟨hlabel,le_rfl⟩
  have hn:=commonLabel_norm_bounds S β (sourceRadius s)
    (fun I _ hI=>original_column_norm s R seed I hz₁ hz₂ hI |>.2) C D hlabel
  grind

end OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic
