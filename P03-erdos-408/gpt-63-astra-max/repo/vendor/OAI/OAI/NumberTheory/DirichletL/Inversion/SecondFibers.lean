module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialFibers
open ActualEisensteinCubic
open CompletedGauss (primaryGenerator primaryGenerator_mul)
open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open scoped Classical

@[ext] structure InitialTuple (J : ℕ) where
  common : Ideal O
  divisor : Ideal O
  residual : Ideal O
  frequency : O
  assigned : Fin J → SmoothMobiusCorrection.PrimeIdeal

structure Valid {J : ℕ} (x : InitialTuple J) (t f : Ideal O) (k : O) : Prop where
  common_eq : t * x.divisor = x.common
  label_eq : x.divisor * x.residual = f
  divisor_good : primaryGenerator x.divisor ≠ 0
  row_eq : primaryGenerator x.divisor * x.frequency = k
  assigned_dvd : ∀ i, (x.assigned i).val ∣ t * f

section
variable {J : ℕ}

section
variable {x : InitialTuple J} {t f : Ideal O} {k : O} (hx : Valid x t f k)
include hx

lemma divisor_dvd : x.divisor ∣ f := ⟨x.residual, hx.label_eq.symm⟩

lemma divisor_ne_zero (hf : f ≠ 0) : x.divisor ≠ 0 := by
  intro hz
  have he := hx.label_eq
  rw [hz, zero_mul] at he
  exact hf he.symm

end

theorem valid_key_injective (t f : Ideal O) (k : O) (hf : f ≠ 0)
    {x y : InitialTuple J} (hx : Valid x t f k) (hy : Valid y t f k)
    (hd : x.divisor = y.divisor) (ha : x.assigned = y.assigned) : x = y := by
  have hd0 := divisor_ne_zero hx hf
  have hc : x.common = y.common := by rw [← hx.common_eq, ← hy.common_eq, hd]
  have hs : x.residual = y.residual := by
    apply mul_left_cancel₀ hd0
    exact hx.label_eq.trans <| by simpa only [hd] using hy.label_eq.symm
  have hr : x.frequency = y.frequency := by
    apply mul_left_cancel₀ hx.divisor_good
    exact hx.row_eq.trans <| by simpa only [hd] using hy.row_eq.symm
  exact InitialTuple.ext hc hd hs hr ha

end

section
variable (I J : Ideal O) (hI : I ≠ 0) (hJ : J ≠ 0)
include hI hJ

lemma divisors_mul_image :
    idealDivisors (I*J) =
      ((idealDivisors I) ×ˢ (idealDivisors J)).image (fun p => p.1*p.2) := by
  ext D
  rw [mem_idealDivisors <| mul_ne_zero hI hJ, Finset.mem_image]
  constructor
  · intro hD
    obtain ⟨A, B, hA, hB, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hD
    exact ⟨(A,B), Finset.mem_product.mpr
      ⟨mem_idealDivisors hI |>.mpr hA, mem_idealDivisors hJ |>.mpr hB⟩, hab.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact mul_dvd_mul (mem_idealDivisors hI |>.mp (Finset.mem_product.mp hp).1)
      <| mem_idealDivisors hJ |>.mp (Finset.mem_product.mp hp).2

lemma divisor_card_mul_le :
    (idealDivisors <| I*J).card ≤ (idealDivisors I).card * (idealDivisors J).card := by
  rw [divisors_mul_image I J hI hJ, ← Finset.card_product]
  exact Finset.card_image_le

end

section
variable {J : ℕ} (T : Finset <| InitialTuple J) (t f : Ideal O) (k : O) (ht : t ≠ 0) (hf : f ≠ 0)
  (hT : ∀ x ∈ T, Valid x t f k)
include ht hf hT

theorem valid_tuple_card_le :
    T.card ≤ (idealDivisors f).card * (idealDivisors <| t*f).card^J := by
  let D := idealDivisors f
  let E := idealDivisors <| t*f
  let encode (x : T) : D × (Fin J → E) :=
    (⟨x.val.divisor, mem_idealDivisors hf |>.mpr <| divisor_dvd <| hT x.val x.property⟩,
      fun i => ⟨x.val.assigned i |>.val,
        mem_idealDivisors (mul_ne_zero ht hf) |>.mpr <| hT x.val x.property |>.assigned_dvd i⟩)
  have hi : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    apply valid_key_injective t f k hf (hT x.val x.property) <| hT y.val y.property
    · exact congrArg Subtype.val <| congrArg Prod.fst hxy
    · funext i
      apply Subtype.ext
      exact congrArg (fun z => z.val) <| congrFun (congrArg Prod.snd hxy) i
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, D, E] using Fintype.card_le_of_injective encode hi

theorem valid_tuple_card_le_separated :
    T.card ≤ (idealDivisors f).card^(J+1) * (idealDivisors t).card^J := by
  apply valid_tuple_card_le T t f k ht hf hT |>.trans
  exact le_of_le_of_eq (Nat.mul_le_mul_left _ <| Nat.pow_le_pow_left (divisor_card_mul_le t f ht hf) J) <| by ring

end

lemma divisor_card_pos (I : Ideal O) (hI : I ≠ 0) : 1 ≤ (idealDivisors I).card := by
  apply Finset.one_le_card.mpr
  exact ⟨1, mem_idealDivisors hI |>.mpr <| one_dvd I⟩

end OAI.SevenEighths.InverseInitialFibers

namespace OAI.SevenEighths.InverseSecondFibers
open ActualEisensteinCubic
open CompletedGauss (primaryGenerator primaryGenerator_mul)
open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open InverseInitialFibers (divisor_card_mul_le divisor_card_pos)
open scoped Classical

@[ext] structure OuterTriple where
  q0 : Ideal O
  quotient : Ideal O
  residual : Ideal O

@[ext] structure SecondTuple (Jo Jn : ℕ) where
  outer : OuterTriple
  core : Fin 8 → Ideal O
  commonResidual : Ideal O
  cubeResidual : Ideal O
  secondCube : Ideal O
  extractedCommon : Ideal O
  frequency : O
  oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal
  newAssigned : Fin Jn → SmoothMobiusCorrection.PrimeIdeal

structure Valid {Jo Jn : ℕ} (x : SecondTuple Jo Jn)
    (γ : OuterTriple) (f : Ideal O) (k : O) : Prop where
  outer_eq : x.outer = γ
  label : x.core 0 * x.core 1 * x.core 2 * x.commonResidual = f
  j_split : x.core 3 * x.cubeResidual = x.core 0
  b_split : x.core 4 * x.secondCube = γ.q0^2 * x.cubeResidual^2 * x.core 3
  a1 : x.core 5 ∣ (x.core 4 * x.secondCube).radical
  a2 : x.core 6 ∣ (x.core 4 * x.secondCube).radical
  d : x.core 7 ∣ x.core 1 * (x.core 4 * x.secondCube).radical
  extracted_eq : x.core 2 * γ.residual = x.extractedCommon
  generator_d : primaryGenerator (x.core 7) ≠ 0
  generator_d2 : primaryGenerator (x.core 2) ≠ 0
  row_eq : primaryGenerator (x.core 7) * primaryGenerator (x.core 2) * x.frequency = k
  old_dvd : ∀ i, (x.oldAssigned i).val ∣ γ.q0 * f * γ.quotient
  new_dvd : ∀ i, (x.newAssigned i).val ∣ f * γ.residual

section
variable {Jo Jn : ℕ}

section
variable {x : SecondTuple Jo Jn} {γ : OuterTriple} {f : Ideal O} {k : O} (hx : Valid x γ f k)
include hx

lemma core_dvd_label (i : Fin 4) :
    x.core ⟨i.val, by omega⟩ ∣ f := by
  have hJ : x.core 0 ∣ f := by
    rw [← hx.label]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  fin_cases i
  · exact hJ
  · rw [← hx.label]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [← hx.label]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact (show x.core 3 ∣ x.core 0 from ⟨x.cubeResidual, hx.j_split.symm⟩).trans hJ

lemma common_label_dvd :
    x.core 1 * x.core 0 ∣ f := by
  refine ⟨x.core 2 * x.commonResidual, ?_⟩
  rw [← hx.label]
  ring

lemma cube_product_dvd_square :
    x.core 4 * x.secondCube ∣ (γ.q0 * x.core 0)^2 := by
  refine ⟨x.core 3, ?_⟩
  rw [hx.b_split, ← hx.j_split]
  ring

lemma cube_radical_dvd :
    (x.core 4 * x.secondCube).radical ∣ γ.q0 * x.core 0 := by
  apply Ideal.dvd_iff_le.mpr
  have hle := Ideal.radical_mono <| Ideal.dvd_iff_le.mp <| cube_product_dvd_square hx
  rw [Ideal.radical_pow (γ.q0 * x.core 0) (by decide : (2 : ℕ) ≠ 0)] at hle
  exact Ideal.le_radical.trans hle

lemma cube_factor_dvd_target :
    x.core 4 ∣ (γ.q0 * f)^2 :=
  dvd_mul_right _ _ |>.trans <| cube_product_dvd_square hx |>.trans
    <| pow_dvd_pow_of_dvd (mul_dvd_mul_left _ <| core_dvd_label hx 0) 2

lemma core_dvd_outer_label (i : Fin 3) :
    x.core ⟨i.val+5, by omega⟩ ∣ γ.q0 * f := by
  have hrad :=
    cube_radical_dvd hx |>.trans <| mul_dvd_mul_left _ <| core_dvd_label hx 0
  fin_cases i
  · exact hx.a1.trans hrad
  · exact hx.a2.trans hrad
  · apply hx.d.trans
    apply mul_dvd_mul_left (x.core 1) (cube_radical_dvd hx) |>.trans
    convert mul_dvd_mul_left γ.q0 <| common_label_dvd hx using 1
    ring

lemma core_ne_zero (hf : f ≠ 0) (hq : γ.q0 ≠ 0) (i : Fin 8) : x.core i ≠ 0 := by
  have hd : x.core i ∣ (γ.q0*f)^2 := by
    by_cases hi : i.val < 4
    · exact (core_dvd_label hx ⟨i.val, hi⟩).trans
        <| (dvd_mul_left _ _).trans <| dvd_pow_self _ (by decide : 2 ≠ 0)
    · by_cases hi4 : i.val = 4
      · have he : i = 4 := Fin.ext hi4
        simpa only [he] using cube_factor_dvd_target hx
      · have he : (⟨(i.val-5)+5, by omega⟩ : Fin 8) = i := by
          apply Fin.ext
          dsimp
          omega
        exact (he ▸ core_dvd_outer_label hx ⟨i.val-5, by omega⟩).trans
          <| dvd_pow_self _ (by decide : 2 ≠ 0)
  intro hz
  rw [hz, zero_dvd_iff] at hd
  exact (pow_ne_zero 2 <| mul_ne_zero hq hf) hd

end

variable (T : Finset <| SecondTuple Jo Jn) (γ : OuterTriple) (f : Ideal O) (k : O) (hf : f ≠ 0)
  (hq : γ.q0 ≠ 0)
include hf hq

theorem valid_key_injective {x y : SecondTuple Jo Jn}
    (hx : Valid x γ f k) (hy : Valid y γ f k)
    (hc : x.core = y.core) (ho : x.oldAssigned = y.oldAssigned)
    (hn : x.newAssigned = y.newAssigned) : x = y := by
  have hcore (i : Fin 8) := congrFun hc i
  have hv : x.commonResidual = y.commonResidual := by
    apply mul_left_cancel₀ <| mul_ne_zero
      (mul_ne_zero (core_ne_zero hx hf hq 0) <| core_ne_zero hx hf hq 1)
      <| core_ne_zero hx hf hq 2
    exact hx.label.trans <| by simpa only [hcore] using hy.label.symm
  have hj : x.cubeResidual = y.cubeResidual := by
    apply mul_left_cancel₀ <| core_ne_zero hx hf hq 3
    exact hx.j_split.trans <| by simpa only [hcore] using hy.j_split.symm
  have hb : x.secondCube = y.secondCube := by
    apply mul_left_cancel₀ <| core_ne_zero hx hf hq 4
    exact hx.b_split.trans <| by simpa only [hcore, hj] using hy.b_split.symm
  have hg : x.extractedCommon = y.extractedCommon := by
    rw [← hx.extracted_eq, ← hy.extracted_eq, hcore]
  have hr : x.frequency = y.frequency := by
    apply mul_left_cancel₀ <| mul_ne_zero hx.generator_d hx.generator_d2
    exact hx.row_eq.trans <| by simpa only [hcore] using hy.row_eq.symm
  exact SecondTuple.ext (hx.outer_eq.trans hy.outer_eq.symm) hc hv hj hb hg hr ho hn

theorem valid_tuple_card_le (ht : γ.quotient ≠ 0) (hr : γ.residual ≠ 0)
    (hT : ∀ x ∈ T, Valid x γ f k) :
    T.card ≤ (idealDivisors f).card^4 * (idealDivisors <| (γ.q0*f)^2).card *
      (idealDivisors <| γ.q0*f).card^3 *
      (idealDivisors <| γ.q0*f*γ.quotient).card^Jo *
      (idealDivisors <| f*γ.residual).card^Jn := by
  let D := idealDivisors f
  let E := idealDivisors <| (γ.q0*f)^2
  let F := idealDivisors <| γ.q0*f
  let A := idealDivisors <| γ.q0*f*γ.quotient
  let B := idealDivisors <| f*γ.residual
  let Target := (Fin 4 → D) × E × (Fin 3 → F) × (Fin Jo → A) × (Fin Jn → B)
  let encode (x : T) : Target :=
    (fun i => ⟨x.val.core ⟨i.val, by omega⟩,
      mem_idealDivisors hf |>.mpr <| core_dvd_label (hT x.val x.property) i⟩,
    ⟨x.val.core 4, mem_idealDivisors (pow_ne_zero 2 <| mul_ne_zero hq hf) |>.mpr
      <| cube_factor_dvd_target <| hT x.val x.property⟩,
    (fun i => ⟨x.val.core ⟨i.val+5, by omega⟩,
      mem_idealDivisors (mul_ne_zero hq hf) |>.mpr <| core_dvd_outer_label (hT x.val x.property) i⟩),
    (fun i => ⟨x.val.oldAssigned i |>.val,
      mem_idealDivisors (mul_ne_zero (mul_ne_zero hq hf) ht) |>.mpr
        <| hT x.val x.property |>.old_dvd i⟩),
    (fun i => ⟨x.val.newAssigned i |>.val,
      mem_idealDivisors (mul_ne_zero hf hr) |>.mpr <| hT x.val x.property |>.new_dvd i⟩))
  have hi : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    apply valid_key_injective γ f k hf hq (hT x.val x.property) <| hT y.val y.property
    · funext i
      fin_cases i
      · exact congrArg (fun z => z.1 0 |>.val) he
      · exact congrArg (fun z => z.1 1 |>.val) he
      · exact congrArg (fun z => z.1 2 |>.val) he
      · exact congrArg (fun z => z.1 3 |>.val) he
      · exact congrArg (·.2.1.val) he
      · exact congrArg (fun z => z.2.2.1 0 |>.val) he
      · exact congrArg (fun z => z.2.2.1 1 |>.val) he
      · exact congrArg (fun z => z.2.2.1 2 |>.val) he
    · funext i
      apply Subtype.ext
      exact congrArg (fun z => z.2.2.2.1 i |>.val) he
    · funext i
      apply Subtype.ext
      exact congrArg (fun z => z.2.2.2.2 i |>.val) he
  simpa only [Target, D, E, F, A, B, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.mul_assoc] using Fintype.card_le_of_injective encode hi

end

lemma divisor_card_sq_le (I : Ideal O) (hI : I ≠ 0) :
    (idealDivisors <| I^2).card ≤ (idealDivisors I).card^2 := by
  simpa only [pow_two] using divisor_card_mul_le I I hI hI

variable {Jo Jn : ℕ} (T : Finset <| SecondTuple Jo Jn) (γ : OuterTriple) (f : Ideal O) (k : O)
  (hf : f ≠ 0) (hq : γ.q0 ≠ 0) (ht : γ.quotient ≠ 0) (hr : γ.residual ≠ 0)
  (hT : ∀ x ∈ T, Valid x γ f k)
include hf hq ht hr hT

theorem valid_tuple_card_le_separated :
    T.card ≤ (idealDivisors f).card^(9+Jo+Jn) * (idealDivisors γ.q0).card^(5+Jo) *
      (idealDivisors γ.quotient).card^Jo * (idealDivisors γ.residual).card^Jn := by
  let df := idealDivisors f |>.card
  let dq := idealDivisors γ.q0 |>.card
  let dt := idealDivisors γ.quotient |>.card
  let dr := idealDivisors γ.residual |>.card
  have hqf := divisor_card_mul_le _ _ hq hf
  have hsq :=
    divisor_card_sq_le _ (mul_ne_zero hq hf) |>.trans <| Nat.pow_le_pow_left hqf 2
  have hold :=
    divisor_card_mul_le _ _ (mul_ne_zero hq hf) ht |>.trans <| Nat.mul_le_mul_right _ hqf
  have hnew := divisor_card_mul_le _ _ hf hr
  apply valid_tuple_card_le T γ f k hf hq ht hr hT |>.trans
  calc
    _ ≤ df^4 * (dq*df)^2 * (dq*df)^3 * (dq*df*dt)^Jo * (df*dr)^Jn := by
      gcongr
    _ = _ := by
      ring

theorem valid_tuple_card_le_slot_cap (K : ℕ) (ho : Jo ≤ 2*K) (hn : Jn ≤ 2*K) :
    T.card ≤ (idealDivisors f).card^(9+4*K) * (idealDivisors γ.q0).card^(5+2*K) *
      (idealDivisors γ.quotient).card^(2*K) * (idealDivisors γ.residual).card^(2*K) := by
  apply valid_tuple_card_le_separated T γ f k hf hq ht hr hT |>.trans
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (pow_le_pow_right₀ (divisor_card_pos f hf) <| by omega)
    <| pow_le_pow_right₀ (divisor_card_pos γ.q0 hq) <| by omega)
    <| pow_le_pow_right₀ (divisor_card_pos γ.quotient ht) ho)
    <| pow_le_pow_right₀ (divisor_card_pos γ.residual hr) hn

end OAI.SevenEighths.InverseSecondFibers
