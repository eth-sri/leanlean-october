import NormalizerLean.Defs

/-!
# The normalizer of Γ_Δ(N)

The proof is in three steps. We compute the index in Γ₀(N) and characterize h_Δ by
divisibility; prove the generalized Newman bound and the group description; and
apply integral row reduction to count cosets.
-/

open Matrix Matrix.SpecialLinearGroup Real CongruenceSubgroup FixedDetMatrices
namespace NormalizerLean

variable {N : ℕ} [hN : NeZero N] {Δ : Subgroup (ZMod N)ˣ} {g : SLℝ} {R : Set SLℤ}

local notation "Γ₀" => Gamma0R N
local notation "hδ" => hDelta N Δ
local notation "𝒩" => NormG (GammaDeltaR N Δ)
local notation "𝓜" => MDelta N Δ

attribute [local simp] NeZero.ne Nat.pos_of_neZero Fin.forall_fin_two det_fin_two_of adjugate_fin_two sq_sqrt Matrix.mul_apply Fin.sum_univ_two
attribute [local simp ←] Matrix.ext_iff

section
omit hN

/-! ## Congruence subgroups -/

lemma delta_subgroup : (GammaDelta N Δ).subgroupOf (Gamma0 N) = Δ.comap (unitMap N) := by
  ext γ
  change (_ ∧ ∃ u ∈ Δ, u.val = (unitMap N γ).val) ↔ _
  simp [↓Units.val_inj]

lemma gamma_normal : Γ₀ ≤ 𝒩 := by
  refine (Subgroup.map_mono ?_).trans (Subgroup.le_normalizer_map _)
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer, delta_subgroup]
  · infer_instance
  exact fun _ => And.left

/-! ## Coset representatives -/

lemma reps_iff : IsGamma0Reps N R ↔ Subgroup.IsComplement (Gamma0 N) R := by
  simp [Subgroup.isComplement_iff_existsUnique_mul_inv_mem, IsGamma0Reps, ExistsUnique, Subtype.ext_iff,
    and_left_comm, and_assoc]

theorem exists_Gamma0Reps (N) : ∃ R, IsGamma0Reps N R :=
  ⟨_,reps_iff.mpr (default : (Gamma0 N).RightTransversal).2⟩

lemma scaled (r) {a b d} (H : IsHermiteN N a b d) :
    let A := ofZ r * hermMat a b d
    ∃ t : ℝ, t ≠ 0 ∧ (projSL A).1 = t • A := by
  intro A
  use (√A.det)⁻¹
  simp_all [projSL,A,det_mul,-map_apply_coe,hermMat,Nat.pos_iff_ne_zero,IsHermiteN]

/-! ## The Atkin–Lehner group -/

/-- In SL₂ the determinant condition follows from the shape. -/
lemma al {e} (a b c d : ℤ) (he : e ∣ N)
    (h : g.1 = (√e)⁻¹ • !![(e:ℝ)*a,b;N*c,e*d]) :
    ∃ e, e ∣ N ∧ IsAtkinLehner N e g := by
  use e,he,a,b,c,d,?_
  have ht := g.2
  simp [h,field] at ht
  rify
  grind

end

lemma mem_plus : g ∈ Gamma0Plus N ↔ ∃ e, e ∣ N ∧ IsAtkinLehner N e g := by
  refine (congrArg (g ∈ ·) (Subgroup.closure_eq (Subgroup.ofDiv _ ⟨1,?_⟩ ?_))).to_iff
  · exact al 1 0 0 1 (one_dvd _) (by simp)
  intro g
  choose e he a b c d hg
  intro f
  choose e' he' x y z w hf
  choose t q r ht hqr hq hr using
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left e' (Nat.pos_of_dvd_of_pos he (Nat.pos_of_neZero _)))
  subst e e'
  have h := Nat.lcm_dvd he he'
  rw [Nat.lcm_mul_right,hqr.lcm_eq_mul] at h
  choose l hl using h
  subst N
  apply al (t*a*w-l*b*z) (r*b*x-q*a*y)
    (r*c*w-q*d*z) (t*d*x-l*c*y) ((dvd_mul_right ..).trans (dvd_mul_right ..))
  simp [hg.2,hf.2,field,sub_eq_add_neg,add_comm]

/-! ## Arithmetic of the level -/

lemma bounded {r k : ℕ} [NeZero r] (h : k ∣ r) :
    (∏ p ∈ r.primeFactors, p ^ min (k.factorization p) (N.factorization p / 2)) =
      k.gcd (Nat.floorRoot 2 N) := by
  have hk := ne_zero_of_dvd_ne_zero NeZero.out h
  rw [← Nat.prod_factorization_pow_eq_self (Nat.gcd_ne_zero_left hk),
    Finsupp.prod_of_support_subset _ (Nat.primeFactors_mono ((Nat.gcd_dvd_left ..).trans h) NeZero.out) _
      (by simp), Nat.factorization_gcd hk (by simp), Nat.factorization_floorRoot]
  rfl


lemma dvd_h {m} : m ∣ hδ ↔ m ^ 2 ∣ N ∧
    ∀ u ∈ Δ, (u.val.cast : ZMod m) ^ 2 = 1 := by
  rw [hDelta,epsDelta,bounded (Nat.gcd_dvd_left ..),Nat.gcd_comm,Nat.dvd_gcd_iff,← Nat.pow_dvd_iff_dvd_floorRoot]
  apply and_congr_right
  intro hm
  have d := Nat.dvd_of_pow_dvd Nat.two_pos hm
  simp [Nat.dvd_gcd_iff, Finset.dvd_gcd_iff,d]
  congr! 2 with u
  rcases Nat.eq_zero_or_pos u.val.val with h|h
  · have c := (ZMod.val_coe_unit_coprime u).of_dvd_right d

    simp_all
    subst m
    rfl
  simp [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow 2 _ h),sub_eq_zero]

lemma dvd_part {m} : m ∣ hPart N ↔ m ^ 2 ∣ N ∧ m ∣ 24 := by
  rw [Nat.pow_dvd_iff_dvd_floorRoot,and_comm,← Nat.dvd_gcd_iff,← bounded (dvd_refl 24), hPart,← mul_one (3^_)]
  rfl'

lemma dvd24 {m} : m ∣ 24 ↔
    ¬ ((∃ p, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ m) ∨ 9 ∣ m ∨ 16 ∣ m) := by
  constructor
  · have h : ∀ p ∈ Nat.primeFactors 24, p < 5 := by decide +kernel
    grind [→ Nat.dvd_trans]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd 24 m]
  rintro h p (_|k) hp ⟨x,rfl⟩
  · simp
  have : p < 5 := by

    grind [dvd_mul_of_dvd_left (dvd_pow_self p k.succ_ne_zero) x]
  interval_cases p <;> rcases k with _|_|_|k <;> norm_num [pow_succ] at * <;> grind

/-!
## The generalized Newman bound

Write the matrix as `[[x,y],[Nz,w]]`. Conjugate the two shears and lifts of the
units. The key is to bound the denominator of `xy`, not the valuations of all
four entries. Its square divides N and it divides every `d²−1`, so it divides h.
After rescaling, integral products of entries give a cyclic lattice, whose
positive generator is the common scalar of the Atkin–Lehner form.
-/

local notation "Z" => (⊥ : Subring ℝ)

lemma integrals {X Y t : ℝ} (sq : X*Y = N*t^2)
    (test : ∀ a b c d : ℤ, a*d+b*(N*c)=1 → (∃ u ∈ Δ, u.val = d) →
      b*X+c*Y+↑(a-d)*t ∈ Z) : X ∈ Z ∧ Y ∈ Z ∧ hδ * t ∈ Z := by
  have shear (b c) := test (1-b*(N*c)) b c 1 (by ring) ⟨1,Δ.one_mem,by simp⟩
  have T := shear 1 0
  have U := shear 0 1
  have ht := shear 1 1
  simp at T U
  use T,U
  simp [add_mem_cancel_left,add_assoc,mul_mem,T,U,-Int.cast_sub] at test ht
  let m := addOrderOf (t : UnitAddCircle)
  have den (k : ℤ) : ↑m ∣ k ↔ k*t ∈ Z := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
    simp [Subring.mem_bot]
  choose k hk using Subring.mem_bot.mp ht
  rw [← Int.cast_natCast, ← den, Int.natCast_dvd_natCast] at ht ⊢
  rw [dvd_h]
  constructor
  · choose l hl using ht
    rw [hl,pow_two]
    apply mul_dvd_mul_left
    rw [← Int.ofNat_dvd,den]
    choose r hr using (den k).mpr (by grind [mul_mem T U])
    use r
    simp
    rify at *
    grind [NeZero.natCast_ne N ℝ]
  intro u hu
  have n := (ZMod.natCast_eq_zero_iff ..).mpr ht
  choose a b hab using (ZMod.val_coe_unit_coprime u).isCoprime
  have hd := test a b 1 _ (by simpa using hab) u hu (by simp)
  rw [← den,← ZMod.intCast_eq_intCast_iff_dvd_sub] at hd
  simpa [← hd,n,pow_two] using congrArg (Int.cast (R:=ZMod m)) hab

lemma products (x y z w : ℝ) (hg : g ∈ 𝒩) (hm : g.1 = !![x,y;N*z,w]) :
    (x^2 ∈ Z ∧ N*y^2 ∈ Z ∧ hδ*(x*y) ∈ Z) ∧
    (N*z^2 ∈ Z ∧ w^2 ∈ Z ∧ hδ*(w*z) ∈ Z) := by
  constructor <;> apply integrals (by ring)
  all_goals
    intro a b c d h hu
    choose B hB e using (hg _).mp ⟨⟨!![a,-b;N*c,d],by simpa using h⟩,⟨Gamma0_mem.mpr (by simp),hu⟩,rfl⟩
    choose k hk using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hB.1
    erw [Matrix.SpecialLinearGroup.ext_iff,coe_mul,coe_mul,map_apply_coe,map_apply_coe] at e
    simp [hm,hk,-Matrix.cons_mul] at e
  · use -B 0 1
    simp
    grind
  · use k
    simp
    grind [NeZero.natCast_ne N ℝ]

variable (Δ)

instance : NeZero hδ :=
  ⟨ne_zero_of_dvd_ne_zero NeZero.out (Nat.dvd_of_pow_dvd Nat.two_pos (dvd_h.mp dvd_rfl).1)⟩

lemma level (A) [Semiring A] : N = nDelta N Δ * (hδ : A)^2 := by
  rw [← Nat.cast_pow, ← Nat.cast_mul,nDelta, Nat.div_mul_cancel (dvd_h.mp dvd_rfl).1]

instance : NeZero (nDelta N Δ) :=
  ⟨Nat.ne_zero_of_mul_ne_zero_left ((level Δ ℕ).symm.trans_ne NeZero.out)⟩

variable (N)

/-! ## Diagonal conjugation -/

theorem coe_MDelta :
    (𝓜 : Set SLℝ) = {g | IsNewmanFormH N hδ g} := by
  ext g
  rw [SetLike.mem_coe, MDelta, Subgroup.mem_map_equiv, mem_plus]
  constructor
  · choose e he a b c d ht hg
    use a,b,c,d,e,Nat.pos_of_dvd_of_pos he (Nat.pos_of_neZero _),he,?_,1,Or.inl rfl
    · simp at hg
      simp [projSL,field,level Δ ℝ] at hg ⊢
      grind
    unfold nDelta at ht
    grind
  · choose a b c d e hp he _ s hs hg
    rcases hs with rfl|rfl <;>
      [refine al a b c d he ?_;
       refine al (-a) (-b) (-c) (-d) he ?_] <;>
      simp <;> simp [projSL,field,hg,level Δ ℝ]

open AddSubgroup in
theorem normG_GammaDeltaR_le_MDelta : 𝒩 ≤ 𝓜 := by
  intro g hg
  have hm := eta_fin_two g.1
  generalize g.1 0 0=x, g.1 0 1=y, g.1 1 0=v, g.1 1 1=w at hm
  choose z hz using mul_left_surjective₀ (NeZero.natCast_ne N ℝ) v
  subst v
  have F := products x y z w hg hm
  have I := products w (-y) (-z) x (inv_mem hg) (by simp [hm])
  simp at I
  rw [MDelta,Subgroup.mem_map_equiv]
  have hn := level Δ ℝ
  set n := nDelta N Δ
  have hd := g.2
  simp [hm] at hd
  have hn' := natCast_mem Z n
  have xw := sub_mem (mul_mem F.1.1 F.2.2.1) (mul_mem hn' (mul_mem F.1.2.2 F.2.2.2))
  let D v := (Z).toAddSubgroup.comap (AddMonoidHom.mulRight v)
  let H := D x ⊓ D (hδ*y) ⊓ D (hδ*z) ⊓ D w
  let t := if x=0 then hδ*y else x
  choose k E using (le_zmultiples_iff t⁻¹ H).mp (by
    have ht : t ≠ 0 := by grind
    simp [IsConcreteLE.le_iff,H,D,Subring.mem_bot,mem_zmultiples_iff,zsmul_eq_mul,mul_inv_eq_iff_eq_mul₀ ht]
    grind)
  clear_value t
  rw [← zmultiples_abs] at E
  set s := |k • t⁻¹|
  have Hmem : x ∈ H ∧ w ∈ H ∧ n*hδ*y ∈ H ∧ n*hδ*z ∈ H := by
    simp [H,D]
    grind (gen := 1) [sub_mem xw (one_mem Z), → mul_mem hn']
  have S : s ∈ H := E.symm ▸ mem_zmultiples _
  choose i hi using S.1.1.1
  choose b hb using S.1.1.2
  choose c hc using S.1.2
  choose j hj using S.2
  simp at hi hb hc hj
  let e := (i*j-n*b*c).natAbs
  have he : ↑e = s^2 := by
    simp [e,Nat.cast_natAbs]
    grind [abs_sq s]
  simp [E,mem_zmultiples_iff] at Hmem
  choose a ha using Hmem.1
  choose d hd using Hmem.2.1
  choose r hr using Hmem.2.2.1
  choose u hu using Hmem.2.2.2
  subst x w
  have heN : e ∣ n :=
    Int.natCast_dvd_natCast.mp ⟨n*a*d-r*u,by rify; grind⟩
  have hs : 0 < s := by grind [abs_nonneg]
  apply mem_plus.mpr
  apply al a b c d heN
  simp
  simp [projSL,hm,hn,he,sqrt_sq hs.le,hb,hc,field]

theorem Gamma0R_le_MDelta : Γ₀ ≤ 𝓜 :=
  gamma_normal.trans (normG_GammaDeltaR_le_MDelta N Δ)

/-! ## Comparison with the classical bound -/

theorem hDelta_eq_hPart_iff :
    hδ = hPart N ↔
      ¬ ((∃ p, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod p d) ∨
        (3 ^ 4 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod 9 d) ∨
        (2 ^ 8 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod 8 d)) := by

  have hpart := dvd_part.mp (dvd_refl (hPart N))
  have lo : hPart N ∣ hδ := by
    refine dvd_h.mpr ⟨hpart.1, fun u _ => ?_⟩
    choose v hv using ZMod.unitsMap_surjective hpart.2 (ZMod.unitsMap (Nat.dvd_of_pow_dvd Nat.two_pos hpart.1) u)
    have := map_pow (ZMod.unitsMap hpart.2) v 2
    rw [hv, show v^2 = 1 by clear * - v; decide +revert, map_one] at this
    exact congrArg Units.val this.symm
  rw [Nat.dvd_antisymm_iff, and_iff_left lo, dvd_part, and_iff_right (dvd_h.mp dvd_rfl).1, dvd24]
  simp only [dvd_h, IsPmOneMod, ZMod.cast_eq_val]
  congr! 4
  · apply and_congr_right
    intro hp
    have := Fact.mk hp
    simp
  all_goals
    congr! 2
    try rw [← ZMod.cast_natCast (R:=ZMod 8) (dvd_mul_right 8 2)]
    generalize @Nat.cast _ (ZMod.commRing _).toNatCast _ = x
    revert x
    decide

/-! ## Factoring the index -/

theorem card_BG_GammaDeltaR_eq :
    Nat.card (BG (GammaDeltaR N Δ)) = Δ.index * Subgroup.relIndex Γ₀ 𝒩 := by
  have surj : Function.Surjective (unitMap N) := by
    intro u
    choose a b h using (ZMod.val_coe_unit_coprime u).isCoprime
    refine ⟨⟨⟨!![a,-b;N,u.val.val], by simpa using h⟩, Gamma0_mem.mpr ?_⟩, Units.ext ?_⟩
      <;> simp [Gamma0Map]
  refine (Subgroup.relIndex_mul_relIndex _ Γ₀ _ (Subgroup.map_mono fun _ => And.left) gamma_normal).symm.trans ?_
  erw [Subgroup.relIndex_map_map_of_injective, Subgroup.relIndex, delta_subgroup,
    Subgroup.index_comap_of_surjective _ surj]
  exact map_intCast_injective

/-! ## Right coset representatives and primitive Hermite forms -/

section
variable {N}

variable (hR : IsGamma0Reps N R)
include hR
/-- Equality up to a real scalar and a Γ₀ factor determines both σ and H. -/
theorem sigmaH_unique
    {r r'} (hr : r ∈ R) (hr' : r' ∈ R) {a b d a' b' d'}
    (hH : IsHermiteN N a b d) (hH' : IsHermiteN N a' b' d') {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {γ} (hγ : γ ∈ Γ₀)
    (h : c • (ofZ r * hermMat a b d) = γ.1 * (c' • (ofZ r' * hermMat a' b' d'))) :
    r = r' ∧ a = a' ∧ b = b' ∧ d = d' := by
  choose k hk hγ using hγ
  choose M hM using mul_left_surjective (k*r') r
  subst γ r
  simp only [ofZ,map_mul,coe_mul,Matrix.mul_assoc,← Matrix.mul_smul,
    IsUnit.mul_right_inj,Matrix.isUnit_iff_isUnit_det,det_coe,isUnit_one] at h
  unfold IsHermiteN at hH hH'
  simp [hc,hH.1.ne',hermMat] at h
  have ht := M.2
  simp [det_fin_two,h.2.1,-det_coe] at ht
  have s := Int.eq_of_mul_eq_one ht
  obtain ⟨U,P,Q⟩ : M 0 1 = 0 ∧ a*b' = a'*b ∧ a*d' = a'*d := by
    have hmod : b*d' ≡ d*b' [MOD d*d'] := by
      apply Nat.modEq_of_dvd
      use M 0 1 * M 0 0
      rify at *
      grind
    have := hmod.eq_of_lt_of_lt (by nlinarith) (by nlinarith)
    have hd := ne_zero_of_dvd_ne_zero NeZero.out hH.2.2.1
    rify at *
    grind
  have eq := congrArg₂ Nat.gcd (congrArg₂ Nat.gcd (mul_comm a a') P) Q
  simp [Nat.gcd_mul_left,hH.2.2.2.2,hH'.2.2.2.2] at eq
  subst a'
  simp [hH.1.ne'] at P Q
  subst b' d'
  use (hR (k*r'*M)).unique ⟨hr,by simp⟩ ⟨hr',?_⟩
  simp only [mul_assoc,mul_mem_cancel_left hk]
  simp [s,h.2.1,U]
  ring


/-- Every right coset in M_Δ has a representative proportional to σH. -/
theorem exists_sigmaH {g} (hg : g ∈ 𝓜) :
    ∃ γ ∈ Γ₀, ∃ r ∈ R, ∃ a b d, IsHermiteN N a b d ∧ ∃ c : ℝ, c ≠ 0 ∧
      (γ*g).1 = c • (ofZ r * hermMat a b d) := by
  rw [← SetLike.mem_coe, coe_MDelta] at hg
  choose a b c d e he hen ht s hs E using hg
  let m := Int.ofNat (e*hδ^2)
  have hm : 0 < m := by simp [m,he]
  have hd : m ∣ N := Int.ofNat_dvd.mpr ((mul_dvd_mul_right hen _).trans (level Δ ℕ).symm.dvd)
  let A : FixedDetMatrix (Fin 2) ℤ m := ⟨!![a*e*hδ,b;N*c,d*e*hδ], by
    simp [m,level Δ ℤ]
    unfold nDelta
    grind⟩
  let σ : SLℤ := 1
  have F : g.1 = (s / √e / hδ) • (σ • A).1.map Int.cast := by erw [one_smul]; simp [A,E,field]
  clear_value A σ
  induction A using induction_on hm.ne' generalizing σ with
  | hS _ ih | hT _ ih =>
    erw [smul_smul] at F
    exact ih _ F
  | h0 B h0 ha hb hbd =>
    simp [← B.2,det_fin_two,h0] at hm hd
    rw [smul_coe,eta_fin_two B.1] at F
    lift B.1 0 0 to ℕ using ha.le with a
    lift B.1 0 1 to ℕ using hb with b
    lift B.1 1 1 to ℕ using (pos_of_mul_pos_right hm ha.le).le with d
    norm_cast at ha hbd hd
    generalize et : (a.gcd b).gcd d = t
    choose h z hz using Nat.dvd_gcd_iff.mp et.symm.dvd
    choose h y hy using Nat.dvd_gcd_iff.mp h
    choose x hx using h
    subst a b d
    rw [mul_mul_mul_comm] at hd
    choose r hr _ using hR σ
    refine ⟨_, ⟨_,inv_mem hr.2,rfl⟩,r,hr.1,x,y,z,⟨by grind,by grind,
      dvd_of_mul_left_dvd hd, Nat.lt_of_mul_lt_mul_left hbd,?_⟩,
      s / √e / hδ * t,?_,?_⟩
    · simpa [Nat.gcd_mul_left, left_ne_zero_of_mul ha.ne'] using et
    · simp; grind
    erw [coe_mul,F,Matrix.mul_smul,← map_mul_intCast,← Matrix.mul_assoc,← coe_mul]
    simp [h0,hermMat,field]

/-! ## Counting the cosets -/

set_option quotPrecheck false in
local notation "Pairs " k:max => {x : SLℤ × ℕ × ℕ × ℕ // x.1 ∈ R ∧
    IsHermiteN N x.2.1 x.2.2.1 x.2.2.2 ∧ projSL (ofZ x.1 * hermMat x.2.1 x.2.2.1 x.2.2.2) ∈ k}

/-- Send a pair to the left coset of the inverse representative. -/
noncomputable def pairEquiv
    {K : Subgroup SLℝ} (hK : Γ₀ ≤ K) (hM : K ≤ 𝓜) :
    Pairs K ≃ (K ⧸ Subgroup.subgroupOf Γ₀ K) := by
  refine Equiv.ofBijective (fun x => QuotientGroup.mk (⟨_,x.2.2.2⟩ : K)⁻¹) ?_
  constructor
  · intro x y e
    rw [QuotientGroup.eq,inv_inv] at e

    simp [Subtype.ext_iff,Prod.ext_iff]
    choose t F using scaled x.1.1 x.2.2.1
    choose u G using scaled y.1.1 y.2.2.1
    apply sigmaH_unique hR x.2.1 y.2.1 x.2.2.1 y.2.2.1 F.1 G.1 e
    erw [← F.2,← G.2,← coe_mul,inv_mul_cancel_right]
  · rintro ⟨k⟩
    choose γ hγ r hr a b d H c hc E using exists_sigmaH Δ hR (hM (inv_mem k.2))
    choose t _ p using scaled r H
    choose u hu using mul_right_surjective₀ hc t
    subst t
    rw [mul_smul,← E] at p
    set P := projSL (ofZ r * hermMat a b d)
    have hc := P.2
    simp [p,-coe_mul] at hc
    have hp : P*k.1 ∈ Γ₀ := by
      rcases hc with rfl|rfl <;> simp only [one_smul,neg_one_smul,← coe_neg] at p <;>
        rw [Subtype.ext p]
      · simpa
      have m : -1 ∈ Γ₀ := ⟨-1,by simp,by simp⟩
      simpa using mul_mem m hγ
    use! (r,a,b,d),hr,H,(mul_mem_cancel_right k.2).mp (hK hp)
    apply QuotientGroup.eq.mpr
    rwa [inv_inv]

theorem relIndex_normG_eq_card_sigmaH : Subgroup.relIndex Γ₀ 𝒩 =
      Nat.card (Pairs 𝒩) :=
  Nat.card_congr (pairEquiv Δ hR gamma_normal (normG_GammaDeltaR_le_MDelta N Δ)).symm

end

theorem relIndex_Gamma0R_MDelta_ne_zero :
    Subgroup.relIndex Γ₀ 𝓜 ≠ 0 := by
  choose R hR using exists_Gamma0Reps N
  apply Subgroup.index_ne_zero_iff_finite.mpr
  apply (pairEquiv Δ hR (Gamma0R_le_MDelta N Δ) le_rfl).finite_iff.mp
  have F := Set.finite_Iic N
  apply Set.Finite.to_subtype
  apply ((reps_iff.mp hR).finite_right.prod (F.prod (F.prod F))).subset
  rintro _ ⟨_,_⟩
  grind [IsHermiteN, dvd_of_mul_left_dvd, dvd_of_mul_right_dvd,
    Nat.le_of_dvd (Nat.pos_of_neZero N)]

theorem finite_BG_GammaDeltaR :
    Finite (BG (GammaDeltaR N Δ)) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_BG_GammaDeltaR_eq]
  exact mul_ne_zero Subgroup.index_ne_zero_of_finite (mt (Subgroup.relIndex_eq_zero_of_le_right
    (normG_GammaDeltaR_le_MDelta N Δ)) (relIndex_Gamma0R_MDelta_ne_zero N Δ))
