module

public import NormalizerLean.Defs

@[expose] public section

open Matrix MatrixGroups Matrix.SpecialLinearGroup Real QuotientGroup CongruenceSubgroup

namespace NormalizerLean

noncomputable section

private abbrev SL2R := SL(2, ℝ)
private abbrev SL2Z := SL(2, ℤ)

local macro "m2" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j))

private def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

private def unitSL {N : ℕ} (u : (ZMod N)ˣ) : SL2Z :=
  let v := u.val.val
  mkSL (v.gcdA N) (-v.gcdB N) N v (by
    have hb := v.gcd_eq_gcd_ab N
    simp [v, (ZMod.val_coe_unit_coprime u).gcd_eq_one] at hb; linear_combination -hb)

private lemma GD_subgroupOf {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} :
    (GammaDelta N Δ).subgroupOf (Gamma0 N) = Δ.comap (Gamma0Map N).toHomUnits :=
  Subgroup.ext fun γ => ⟨fun ⟨_, u, hu, hud⟩ =>
    show _ ∈ Δ from (Units.ext hud : u = (Gamma0Map N).toHomUnits γ) ▸ hu,
    fun h => ⟨γ.2, _, h, rfl⟩⟩

private lemma Gamma0R_le_normG_GD {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} :
    Gamma0R N ≤ NormG (GammaDeltaR N Δ) := by
  have hN : ((GammaDelta N Δ).subgroupOf (Gamma0 N)).Normal := GD_subgroupOf ▸ inferInstance
  have hconj (g : Gamma0 N) {Y} : Y ∈ GammaDeltaR N Δ → ofZ g.1 * Y * (ofZ g.1)⁻¹ ∈ GammaDeltaR N Δ :=
    fun ⟨γ, hγ, h⟩ => ⟨_, hN.conj_mem ⟨γ, hγ.1⟩ hγ g, by simp [h]⟩
  rintro _ ⟨g, hg, rfl⟩ Y
  exact ⟨hconj ⟨g, hg⟩, fun h => by simpa [mul_assoc] using hconj ⟨g, hg⟩⁻¹ h⟩

private def alSub (n : ℕ) [NeZero n] : Subgroup SL2R where
  carrier := {g | ∃ Q, Q ∣ n ∧ IsAtkinLehner n Q g}
  one_mem' := ⟨1, one_dvd n, 1, 0, 0, 1, by simp, by m2 <;> simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨Q₁, hQ₁, x₁, y₁, z₁, w₁, hdet₁, hg₁⟩ ⟨Q₂, hQ₂, x₂, y₂, z₂, w₂, hdet₂, hg₂⟩
    set G := Q₁.gcd Q₂
    have hG0 : 0 < G := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hQ₁ (NeZero.pos n))
    obtain ⟨q₁, hq₁⟩ : G ∣ Q₁ := Q₁.gcd_dvd_left Q₂
    obtain ⟨q₂, hq₂⟩ : G ∣ Q₂ := Q₁.gcd_dvd_right Q₂
    set Q := q₁ * q₂
    obtain ⟨L, hLN⟩ : G * Q ∣ n :=
      (Nat.eq_of_mul_eq_mul_left hG0 (by rw [Nat.gcd_mul_lcm, hq₁, hq₂]; ring) : Q₁.lcm Q₂ = G * Q) ▸
        Nat.lcm_dvd hQ₁ hQ₂
    refine ⟨Q, ⟨G * L, by rw [hLN]; ring⟩, G * x₁ * x₂ + L * y₁ * z₂, q₁ * x₁ * y₂ + q₂ * y₁ * w₂,
      q₂ * z₁ * x₂ + q₁ * w₁ * z₂, L * z₁ * y₂ + G * w₁ * w₂, ?_, ?_⟩
    · apply mul_left_cancel₀ (by positivity : (G : ℤ) ^ 2 ≠ 0)
      push_cast [hLN, hq₁, hq₂, Q] at hdet₁ hdet₂ ⊢
      linear_combination congrArg₂ (· * ·) hdet₁ hdet₂
    · m2 <;> simp [hg₁, hg₂, hLN, hq₁, hq₂, Q, sqrt_mul (Nat.cast_nonneg _)] <;>
        field_simp <;> ring_nf <;> simp [sq_sqrt (Nat.cast_nonneg _)] <;> ring
  inv_mem' := by
    rintro g ⟨Q, hQ, x, y, z, w, hdet, hgm⟩
    refine ⟨Q, hQ, w, -y, -z, x, by linear_combination hdet, ?_⟩
    m2 <;> simp [hgm, adjugate_fin_two_of]

private abbrev sH (r : SL2Z) (a b d : ℕ) := (ofZ r).val * hermMat a b d

private abbrev SigmaHSet (N : ℕ) (R : Set SL2Z) (K : Subgroup SL2R) :=
  {x : SL2Z × ℕ × ℕ × ℕ // x.1 ∈ R ∧ IsHermiteN N x.2.1 x.2.2.1 x.2.2.2 ∧
    projSL (sH x.1 x.2.1 x.2.2.1 x.2.2.2) ∈ K}

theorem exists_Gamma0Reps (N : ℕ) : ∃ R : Set SL(2, ℤ), IsGamma0Reps N R := by
  refine ⟨Set.range fun q : SL2Z ⧸ Gamma0 N => (Quotient.out q)⁻¹, fun σ => ?_⟩
  let q0 : _ ⧸ Gamma0 N := mk σ⁻¹
  refine ⟨(Quotient.out q0)⁻¹,
    ⟨⟨_, rfl⟩, by simpa [q0] using QuotientGroup.eq.1 (out_eq' q0).symm⟩, ?_⟩
  rintro r ⟨⟨q, rfl⟩, hq⟩; congr 1
  rw [← out_eq' q]; exact (QuotientGroup.eq.2 (by simpa using hq)).symm

section
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

section
variable {N} {Δ}

private lemma dvd_epsDelta_iff {m : ℕ} :
    m ∣ epsDelta N Δ ↔ m ∣ N ∧ ∀ u ∈ Δ, m ∣ u.val.val ^ 2 - 1 := by
  classical simp [epsDelta, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]

private lemma factorization_hDelta (p : ℕ) :
    (hDelta N Δ).factorization p =
      min ((epsDelta N Δ).factorization p) (N.factorization p / 2) := by
  rw [hDelta, Nat.factorization_prod fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
    Finset.sum_apply', Finset.sum_congr rfl fun q hq => by
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · simp [Finsupp.notMem_support_iff.1 (Nat.support_factorization N ▸ hp)]

private lemma hDelta_pos : 0 < hDelta N Δ :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.pos_of_mem_primeFactors hq) _

end

section
variable {N}

private lemma nDelta_mul : nDelta N Δ * hDelta N Δ ^ 2 = N :=
  Nat.div_mul_cancel ((Nat.factorization_le_iff_dvd (pow_ne_zero 2 hDelta_pos.ne') (NeZero.ne N)).1
    fun p => by simp [factorization_hDelta]; omega)

private instance nDelta_neZero : NeZero (nDelta N Δ) :=
  ⟨fun h => NeZero.ne N (by rw [← nDelta_mul Δ, h, zero_mul])⟩

private lemma mem_MDelta_iff {g} : g ∈ MDelta N Δ ↔ IsNewmanFormH N (hDelta N Δ) g := by
  set h := hDelta N Δ; set n := nDelta N Δ; set D := projSL !![(h : ℝ), 0; 0, 1]
  have hh : 0 < h := hDelta_pos
  have hNr : (N : ℝ) = n * (h : ℝ) ^ 2 := by exact_mod_cast (nDelta_mul Δ).symm
  have hconj : (MulAut.conj D g).val =
      !![g 0 0, h * g 0 1; (h : ℝ)⁻¹ * g 1 0, g 1 1] := by
    rw [MulAut.conj_apply, coe_mul, coe_mul, coe_inv]
    m2 <;> simp [D, projSL, det_fin_two_of, hh, adjugate_fin_two_of, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring_nf <;> rw [sq_sqrt (by positivity)] <;> ring
  trans (MulAut.conj D g ∈ alSub n)
  · rw [MDelta, show Gamma0Plus (nDelta N Δ) = alSub n from Subgroup.closure_eq (alSub _),
      Subgroup.mem_map_equiv]
    simp [D, h]
  constructor
  · rintro ⟨Q, hQ, x, y, z, w', hdet, hwm⟩
    refine ⟨x, y, z, w', Q, Nat.pos_of_dvd_of_pos hQ (NeZero.pos _), hQ,
      by dsimp only [n, nDelta] at hdet; linear_combination hdet, 1, Or.inl rfl, ?_⟩
    ext i j; have hE := congrArg (· i j) (hconj.symm.trans hwm)
    fin_cases i <;> fin_cases j <;> (simp [hNr] at hE ⊢; field_simp at hE ⊢; linarith)
  · rintro ⟨a, b, c, d, e, _, he, hdet, _, rfl | rfl, hgm⟩ <;>
      [refine ⟨e, he, a, b, c, d, ?_, ?_⟩; refine ⟨e, he, -a, -b, -c, -d, ?_, ?_⟩] <;>
      first | (dsimp only [n, nDelta]; linear_combination hdet)
            | (rw [hconj, hgm]; m2 <;> simp [hNr, mul_comm] <;> try field_simp)

end

theorem coe_MDelta : (MDelta N Δ : Set SL(2, ℝ)) = {g | IsNewmanFormH N (hDelta N Δ) g} :=
  Set.ext fun _ => mem_MDelta_iff Δ

theorem normG_GammaDeltaR_le_MDelta : NormG (GammaDeltaR N Δ) ≤ MDelta N Δ := by
  intro g hg; apply (mem_MDelta_iff Δ).2
  have hN := NeZero.ne N
  have hNz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set x := g 0 0; set y := g 0 1; set z := g 1 0; set w := g 1 1
  have hgdet : x * w - y * z = 1 := det_fin_two g.val ▸ g.2
  have memGD (γ) (hc : (N : ℤ) ∣ γ 1 0) {u} (hu : u ∈ Δ) (hud : u.val = (γ 1 1 : ZMod N)) :
      γ ∈ GammaDelta N Δ :=
    ⟨Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hc), u, hu, hud⟩
  have hconj (Z) (hZ : Z ∈ GammaDelta N Δ) :
      ∃ A ∈ Gamma0 N, ∀ i j, (A i j : ℝ) = (g.val * Z.val.map (Int.cast : ℤ → ℝ) * g.val.adjugate) i j := by
    obtain ⟨A, hA, hAm⟩ := (Subgroup.mem_normalizer_iff.1 hg _).1 (Subgroup.mem_map_of_mem _ hZ)
    exact ⟨A, hA.1, fun i j => by simpa using congrArg (·.val i j) hAm⟩
  let mT := mkSL 1 1 0 1 rfl
  let mU := mkSL 1 0 N 1 (by simp)
  have hTm := memGD mT (dvd_zero _) (one_mem _) (by simp [mT, mkSL])
  have hUm := memGD mU dvd_rfl (one_mem _) (by simp [mU, mkSL])
  obtain ⟨AT, -, hAT⟩ := hconj mT hTm
  obtain ⟨AU, -, hAU⟩ := hconj mU hUm
  have hT00 := hAT 0 0; have hT01 := hAT 0 1; have hT10 := hAT 1 0
  have hU00 := hAU 0 0; have hU01 := hAU 0 1
  simp [mT, mU, mkSL, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hT00 hT01 hT10 hU00 hU01
  obtain ⟨t, ht, α, β, γ, δ, hα, hβ, hγ, hδ⟩ : ∃ t, t ≠ 0 ∧ ∃ α β γ δ : ℤ,
      (α : ℝ) = t * x ∧ (β : ℝ) = t * y ∧ (γ : ℝ) = t * z ∧ (δ : ℝ) = t * w := by
    set xz := 1 - AT 0 0; set Nyw := AU 0 0 - 1
    have hxz : (xz : ℝ) = x * z := by push_cast [xz]; linear_combination -hT00 - hgdet
    have hNyw : (Nyw : ℝ) = N * y * w := by push_cast [Nyw]; linear_combination hU00 + hgdet
    by_cases hx0 : x = 0
    · simp [hx0] at hgdet
      refine ⟨N * z, by intro h; simp [hN] at h; simp [h] at hgdet,
        0, -N, -N * AT 1 0, AT 1 0 * Nyw, ?_, ?_, ?_, ?_⟩ <;> simp [hx0, hT10, hNyw]
      · linear_combination (N : ℝ) * hgdet
      · ring
      · linear_combination (N : ℝ) * z * w * hgdet
    · refine ⟨N * x, mul_ne_zero (by positivity) hx0,
        N * AT 0 1, AT 0 1 * Nyw + xz * AU 0 1, N * xz, xz * Nyw - AT 1 0 * AU 0 1 + N, ?_, ?_, ?_, ?_⟩ <;>
        simp [hT01, hNyw, hxz, hU01, hT10]
      · ring
      · linear_combination (N : ℝ) * x * y * hgdet
      · ring
      · linear_combination (N : ℝ) * (y * z - 1) * hgdet
  set h := hDelta N Δ; set n := nDelta N Δ; set e := α * δ - β * γ
  have hh : 0 < h := hDelta_pos; have hn := NeZero.pos n
  have he_t : (e : ℝ) = t ^ 2 := by
    push_cast [e, hα, hβ, hγ, hδ]; linear_combination t ^ 2 * hgdet
  have hepos : 0 < e := by exact_mod_cast he_t.symm ▸ sq_pos_of_ne_zero ht
  have he := hepos.ne'
  have mul_e {A B : ℤ} (h : (A : ℝ) = t ^ 2 * B) : A = e * B := by exact_mod_cast he_t ▸ h
  have conj01_10 (Z) (hZ : Z ∈ GammaDelta N Δ) :
      e ∣ Z 0 1 * α ^ 2 - Z 1 0 * β ^ 2 + (Z 1 1 - Z 0 0) * α * β ∧
      e * N ∣ Z 0 1 * γ ^ 2 - Z 1 0 * δ ^ 2 + (Z 1 1 - Z 0 0) * γ * δ := by
    obtain ⟨A, hA, hAm⟩ := hconj Z hZ
    have h01 := hAm 0 1; have h10 := hAm 1 0
    simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hA)
    exact ⟨⟨A 0 1, mul_e (by push_cast [hα, hβ]; linear_combination -t ^ 2 * h01)⟩,
      ⟨-m, by rw [mul_assoc e, mul_neg, ← hm]; exact mul_e (by push_cast [hγ, hδ]; linear_combination t ^ 2 * h10)⟩⟩
  obtain ⟨F2, F3⟩ := conj01_10 mT hTm
  obtain ⟨F6, F7⟩ := conj01_10 mU hUm
  simp [mT, mU, mkSL] at F2 F3 F6 F7
  set r := α.gcd (h * β)
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by
    simp [r, hh.ne'] at h0; simp [h0, e] at he
  let vz (p) (x : ℤ) := x.natAbs.factorization p
  let B (p) := vz p e + N.factorization p + 1
  let v (p) (x : ℤ) := if x = 0 then B p else min (B p) (vz p x)
  have dvdN {m : ℕ} {x : ℤ} (hm : m ≠ 0) (h : ∀ p, p.Prime → m.factorization p ≤ v p x) :
      m ∣ x.natAbs := by
    by_cases hx : x = 0; · simp [hx]
    exact (Nat.factorization_le_iff_dvd hm (by simp [hx])).1 fun p =>
      if hp : p.Prime then (h p hp).trans (by simp [v, vz, hx])
      else by simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hloc (p) (hp : p.Prime) :
      2 * r.factorization p ≤ vz p e ∧
        vz p e ≤ n.factorization p + 2 * r.factorization p ∧
        vz p e ≤ r.factorization p + v p α ∧
        vz p e ≤ r.factorization p + v p δ ∧
        n.factorization p + h.factorization p + r.factorization p ≤ v p γ := by
    set ν := N.factorization p; set j := (epsDelta N Δ).factorization p
    set nν := n.factorization p; set δ₀ := vz p e
    set k := h.factorization p; set ρ := r.factorization p
    have hpvd {x : ℤ} (hx : x ≠ 0) (m) : (p : ℤ) ^ m ∣ x ↔ m ≤ vz p x := by
      rw [← Nat.cast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hx)]
    have hr : min (δ₀ + ν + 1) ρ = min (v p α) (k + v p β) := by
      by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0
      · simp [hα0, hβ0, e] at he
      all_goals (simp [r, v, B, vz, k, ρ, δ₀, ν, hα0, hβ0, hh.ne', Int.gcd, Int.natAbs_mul,
        Nat.factorization_gcd, Nat.factorization_mul]; try omega)
    have hkj : k = min j (ν / 2) := factorization_hDelta p
    have hnk : nν + 2 * k = ν := by
      simpa [nν, k, ν, n, h, Nat.factorization_mul hn.ne' (pow_ne_zero 2 hh.ne')] using
        congrArg (·.factorization p) (nDelta_mul Δ)
    have u1 : min (v p α + v p δ) (v p β + v p γ) ≤ δ₀ := by
      have hdv (x : ℤ) : (p : ℤ) ^ v p x ∣ x :=
        if hx : x = 0 then hx ▸ dvd_zero _ else (hpvd hx _).2 (by simp [v, hx])
      refine (hpvd he _).1 (dvd_sub ?_ ?_) <;>
        (refine dvd_trans (pow_dvd_pow _ ?_) (pow_add (p : ℤ) _ _ ▸ mul_dvd_mul (hdv _) (hdv _)); omega)
    have lv (c : Fin 2) {K x y : ℤ} (hK : K ≠ 0) (hd : e * (N : ℤ) ^ c.1 ∣ K * x * y) :
        δ₀ + c.1 * ν ≤ vz p K + v p x + v p y := by
      have : c.1 * ν ≤ ν := by have := c.2; nlinarith
      by_cases hx : x = 0; · simp [v, hx, B]; omega
      by_cases hy : y = 0; · simp [v, hy, B]; omega
      have h1 := (Nat.factorization_le_iff_dvd (by simp [he, hN]) (by simp [hK, hx, hy])).2
        (Int.natAbs_dvd_natAbs.2 hd) p
      simp [v, vz, B, δ₀, ν, Int.natAbs_mul, Nat.factorization_mul, he, hN, hK, hx, hy] at h1 this ⊢; omega
    have C2 := lv 0 one_ne_zero (by simpa [sq] using F2)
    have C3 := lv 1 one_ne_zero (by simpa [sq] using F3)
    have C6 := lv 0 hNz (by simpa [sq, mul_assoc] using F6)
    have C7 := lv 1 hNz (by simpa [sq, mul_assoc] using F7)
    simp [vz] at C2 C3 C6 C7
    clear_value k nν δ₀ ρ
    by_cases hj : ν / 2 ≤ j; · clear * - hkj hnk hr u1 C2 C3 C6 C7 hj; omega
    have hpN : p ^ (j + 1) ∣ N := (hp.pow_dvd_iff_le_factorization hN).2 (by omega)
    obtain ⟨u, hu, hnd⟩ : ∃ u ∈ Δ, ¬ p ^ (j + 1) ∣ u.val.val ^ 2 - 1 := by
      by_contra! hc
      have := (hp.pow_dvd_iff_le_factorization (n := epsDelta N Δ) (Nat.gcd_ne_zero_left hN)).1
        (dvd_epsDelta_iff.2 ⟨hpN, hc⟩)
      omega
    set Y := unitSL u; set vu := u.val.val; set s : ℤ := vu - Y 0 0
    have hd2 : ¬ (p : ℤ) ^ (j + 1) ∣ s := fun h => hnd (by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub (Nat.pos_of_ne_zero fun h0 => hnd (by simp [h0]))]
      push_cast
      rw [show (vu : ℤ) ^ 2 - 1 = vu * s + Y 0 1 * N by
        have hYd : Y 0 0 * vu - Y 0 1 * N = 1 := det_fin_two Y.val ▸ Y.2; linear_combination hYd]
      exact dvd_add (h.mul_left _) ((Int.natCast_dvd_natCast.2 hpN).mul_left _))
    have hs0 : s ≠ 0 := fun h0 => hd2 (h0 ▸ dvd_zero _)
    have hvs : vz p s ≤ j := Nat.le_of_not_lt fun hc => hd2 ((hpvd hs0 _).2 hc)
    obtain ⟨H1, H2⟩ := conj01_10 Y (memGD Y dvd_rfl hu (by simp [Y, unitSL, mkSL]))
    rw [show Y 1 0 = N from rfl, show Y 1 1 = vu from rfl] at H1 H2
    have C10 := lv 0 hs0 (by simpa [s] using dvd_sub H1 (dvd_sub (F2.mul_left (Y 0 1)) F6))
    have C11 := lv 1 hs0 (by simpa [s] using dvd_sub H2 (dvd_sub (F3.mul_left (Y 0 1)) F7))
    clear * - hkj hnk hr u1 C2 C3 C6 C7 C10 C11 hvs hj; omega
  obtain ⟨en, hen_eq⟩ : r ^ 2 ∣ e.natAbs := dvdN (by positivity) fun p hp => by
    have := (hloc p hp).1; simp [v, B, he]; omega
  have he0 := Nat.pos_of_mul_pos_left (hen_eq ▸ Int.natAbs_pos.2 he)
  have he_eq : e = (r : ℤ) ^ 2 * en := by rw [← Int.natAbs_of_nonneg hepos.le]; simp [hen_eq]
  have hfe (p) : vz p e = 2 * r.factorization p + en.factorization p := by
    simp [vz, hen_eq, Nat.factorization_mul, hr0.ne', he0.ne']
  have hdiv_r (z) (hz : ∀ p, p.Prime → vz p e ≤ r.factorization p + v p z) :
      ((en * r : ℕ) : ℤ) ∣ z := Int.natCast_dvd.2 (dvdN (by positivity) fun p hp => by
    have := hz p hp; simp [hfe, Nat.factorization_mul he0.ne' hr0.ne'] at this ⊢; omega)
  obtain ⟨a', ha'⟩ := hdiv_r α fun p hp => (hloc p hp).2.2.1
  obtain ⟨d', hd'⟩ := hdiv_r δ fun p hp => (hloc p hp).2.2.2.1
  obtain ⟨c', hc'⟩ : ((n * h * r : ℕ) : ℤ) ∣ γ := Int.natCast_dvd.2 (dvdN (by positivity) fun p hp => by
    simpa [Nat.factorization_mul, hn.ne', hh.ne', hr0.ne'] using (hloc p hp).2.2.2.2)
  obtain ⟨b', hb'⟩ : (r : ℤ) ∣ h * β := Int.gcd_dvd_right _ _
  have hen := dvdN (x := n) he0.ne' fun p hp => by
    have := (hloc p hp).2.1; simp [v, B, vz, hn.ne', hfe] at this ⊢; omega
  refine ⟨a', b', c', d', en, he0, hen, ?_, t⁻¹ * r * sqrt en, ?_, ?_⟩
  · change _ - _ * (n : ℤ) = _
    apply mul_left_cancel₀ (by positivity : (r : ℤ) ^ 2 * h ≠ 0)
    push_cast [e, ha', hd', hc'] at he_eq
    linear_combination (h : ℤ) * he_eq + n * h * r * c' * hb'
  · exact mul_self_eq_one_iff.1 (by
      field_simp; ring_nf; rw [sq_sqrt (by positivity), ← he_t]; push_cast [he_eq]; ring)
  · have hβ' : (h : ℝ) * (t * y) = r * b' := hβ ▸ by exact_mod_cast hb'
    rw [mul_div_cancel_right₀ _ (by positivity), ← nDelta_mul Δ]
    m2 <;> simp [ha', hc', hd', x, y, z, w, n, h] at hα hγ hδ hh hβ' ⊢ <;> (field_simp; linarith)

theorem Gamma0R_le_MDelta : Gamma0R N ≤ MDelta N Δ :=
  Gamma0R_le_normG_GD.trans (normG_GammaDeltaR_le_MDelta N Δ)

theorem hDelta_eq_hPart_iff :
    hDelta N Δ = hPart N ↔
      ¬ ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ^ 2 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod p d) ∨
        (3 ^ 4 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod 9 d) ∨
        (2 ^ 8 ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod 8 d)) := by
  rcases eq_or_ne N 1 with rfl | hN1; · simp [hDelta, hPart]
  have hN := NeZero.ne N
  have hε0 : epsDelta N Δ ≠ 0 := Nat.gcd_ne_zero_left hN
  have dvd_sq (m) (u : (ZMod N)ˣ) : m ∣ u.val.val ^ 2 - 1 ↔ (u.val.val : ZMod m) ^ 2 = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h0 =>
      hN1 (by simpa [h0] using ZMod.val_coe_unit_coprime u))), sub_eq_zero]; push_cast; rfl
  have h24 : N.gcd (2 ^ 3 * 3 ^ 1) ∣ epsDelta N Δ := dvd_epsDelta_iff.2 ⟨N.gcd_dvd_left 24, fun u _ => by
    rw [dvd_sq, ← ZMod.natCast_mod]
    exact (by decide : ∀ k ≤ 24, k ∣ 24 → ∀ x < k, x.Coprime k → (x : ZMod k) ^ 2 = 1)
      _ (Nat.gcd_le_right _ (by decide)) (N.gcd_dvd_right 24) _
      (Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ (by decide)))
      ((Nat.gcd_rec _ _).symm.trans
        ((ZMod.val_coe_unit_coprime u).coprime_dvd_right (N.gcd_dvd_left 24)).symm)⟩
  have hcond {p} (hp : p.Prime) (e m') (he : e = if p = 2 then 4 else if p = 3 then 2 else 1)
      (hsq : ∀ x : ℕ, (x : ZMod (p ^ e)) ^ 2 = 1 ↔ (x : ZMod m') = 1 ∨ (x : ZMod m') = -1) :
      (hDelta N Δ).factorization p ≠ (hPart N).factorization p ↔
        p ^ (2 * e) ∣ N ∧ ∀ d ∈ Δ, IsPmOneMod m' d := by
    have fac23 (a b) : (2 ^ a * 3 ^ b).factorization p = if p = 2 then a else if p = 3 then b else 0 := by
      simp [Nat.factorization_mul, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
        Finsupp.single_apply]; split_ifs <;> omega
    have hle := (Nat.factorization_le_iff_dvd (by simp) hε0).2 h24 p
    rw [Nat.factorization_gcd hN (by norm_num), Finsupp.inf_apply, fac23] at hle
    trans (p ^ (2 * e) ∣ N ∧ p ^ e ∣ epsDelta N Δ)
    · rw [factorization_hDelta, hPart, fac23, hp.pow_dvd_iff_le_factorization hN,
        hp.pow_dvd_iff_le_factorization hε0]
      split_ifs at he hle ⊢ <;> subst_vars <;> omega
    · refine and_congr_right fun hkN => ?_
      rw [dvd_epsDelta_iff, and_iff_right ((Nat.pow_dvd_pow p (by omega)).trans hkN)]
      exact forall₂_congr fun u _ => by rw [dvd_sq, hsq, IsPmOneMod, ZMod.cast_eq_val]
  have h2 := hcond Nat.prime_two 4 8 rfl fun x => by
    simpa using (by decide : ∀ y : ZMod 16,
      let c := ZMod.castHom (by decide) (ZMod 8); y ^ 2 = 1 ↔ c y = 1 ∨ c y = -1) x
  have h3 := hcond Nat.prime_three 2 9 rfl fun x =>
    (by decide : ∀ y : ZMod 9, y ^ 2 = 1 ↔ y = 1 ∨ y = -1) x
  have hp5 {p} (hp : p.Prime) (h5 : 5 ≤ p) :=
    have := Fact.mk hp
    hcond hp 1 p (by split_ifs <;> omega) fun x => by rw [pow_one, sq, mul_self_eq_one_iff]
  rw [← Nat.factorization_inj.eq_iff hDelta_pos.ne' (show hPart N ≠ 0 by unfold hPart; positivity),
    Finsupp.ext_iff, ← not_iff_not, not_not, ← h2, ← h3]; push Not
  constructor
  · rintro ⟨p, hne⟩
    have hp : p.Prime := by_contra fun h => hne (by simp [Nat.factorization_eq_zero_of_not_prime _ h])
    rcases eq_or_ne p 2 with rfl | p2; · exact Or.inr (Or.inr hne)
    rcases eq_or_ne p 3 with rfl | p3; · exact Or.inr (Or.inl hne)
    have h5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd; omega
    exact Or.inl ⟨p, hp, h5, (hp5 hp h5).1 hne⟩
  · rintro (⟨p, hp, h5, h⟩ | h | h)
    exacts [⟨p, (hp5 hp h5).2 h⟩, ⟨3, h⟩, ⟨2, h⟩]

theorem card_BG_GammaDeltaR_eq :
    Nat.card (BG (GammaDeltaR N Δ)) = Δ.index * (Gamma0R N).relIndex (NormG (GammaDeltaR N Δ)) := by
  change (GammaDeltaR N Δ).relIndex (NormG (GammaDeltaR N Δ)) = _
  rw [← Subgroup.relIndex_mul_relIndex (hHK := show GammaDeltaR N Δ ≤ _ from Subgroup.map_mono fun _ => And.left)
    (hKL := Gamma0R_le_normG_GD)]
  congr 1
  rw [GammaDeltaR, toR,
    Subgroup.relIndex_map_map_of_injective _ _ fun _ _ h => by
      ext i j; exact Int.cast_injective (congrArg (·.val i j) h),
    Subgroup.relIndex, GD_subgroupOf, Subgroup.index_comap_of_surjective _ fun u =>
      ⟨⟨unitSL u, Gamma0_mem.2 (by simp [unitSL, mkSL])⟩,
        Units.ext (by simp [unitSL, mkSL, Gamma0Map])⟩]

section
variable {N} {R : Set SL(2, ℤ)} (hR : IsGamma0Reps N R)
include hR

theorem exists_sigmaH {g : SL(2, ℝ)} (hg : g ∈ MDelta N Δ) :
    ∃ γ ∈ Gamma0R N, ∃ r ∈ R, ∃ a b d : ℕ, IsHermiteN N a b d ∧ ∃ c : ℝ, c ≠ 0 ∧
      ((γ * g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        c • ((ofZ r : Matrix (Fin 2) (Fin 2) ℝ) * hermMat a b d) := by
  obtain ⟨a, b, c, d, e, he0, he, hdet, ε, hε, hgm⟩ := (mem_MDelta_iff Δ).1 hg
  set h := hDelta N Δ; have hh : 0 < h := hDelta_pos
  have hNz : (N : ℤ) = (N / h ^ 2 : ℕ) * (h : ℤ) ^ 2 := by exact_mod_cast (nDelta_mul Δ).symm
  set w00 := a * e * h; set w10 : ℤ := N * c; set w11 := d * e * h
  set A := w00.gcd w10
  obtain ⟨p, hp⟩ := w00.gcd_dvd_left w10
  obtain ⟨q, hq⟩ := w00.gcd_dvd_right w10
  set α := w00.gcdA w10; set β := w00.gcdB w10; set δ := p * w11 - q * b
  have hAδ : (A : ℤ) * δ = (h : ℤ) ^ 2 * e := by
    linear_combination (h : ℤ) ^ 2 * hdet - b * c * hNz - w11 * hp + b * hq
  have hAδ0 : (0 : ℤ) < A * δ := hAδ.symm ▸ by positivity
  have hδ := pos_of_mul_pos_right hAδ0 (by positivity)
  have hA : 0 < A := by zify; nlinarith
  have hbez : p * α + q * β = 1 := mul_left_cancel₀ (by positivity : (A : ℤ) ≠ 0) (by
    linear_combination -w00.gcd_eq_gcd_ab w10 - α * hp - β * hq)
  set μ := α * b + β * w11
  have hμ := μ.mul_ediv_add_emod δ
  obtain ⟨B, hB'⟩ := Int.eq_ofNat_of_zero_le (μ.emod_nonneg hδ.ne')
  obtain ⟨D, hδ'⟩ := Int.eq_ofNat_of_zero_le hδ.le
  set σ := mkSL p (p * (μ / δ) - β) q (q * (μ / δ) + α) (by linear_combination hbez)
  have hD : 0 < D := by omega
  have hBD : B < D := by have := μ.emod_lt_of_pos hδ; omega
  have hW : !![(w00 : ℝ), b; w10, w11] = (ofZ σ).val * hermMat A B D := by
    m2 <;> simp [hermMat, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [σ, mkSL] <;>
      norm_cast <;> try rw [← hB', ← hδ']
    · linear_combination hp
    · linear_combination -b * hbez - p * hμ
    · linear_combination hq
    · linear_combination -w11 * hbez - q * hμ
  set t := (A.gcd B).gcd D
  have ht0 := (A.gcd B).gcd_pos_of_pos_right hD
  obtain ⟨A', hA'⟩ : t ∣ A := (Nat.gcd_dvd_left _ _).trans (A.gcd_dvd_left B)
  obtain ⟨B', hB'⟩ : t ∣ B := (Nat.gcd_dvd_left _ _).trans (A.gcd_dvd_right B)
  obtain ⟨D', hD'⟩ : t ∣ D := Nat.gcd_dvd_right _ _
  obtain ⟨m, hm⟩ := he
  obtain ⟨r, ⟨hrR, hσr⟩, -⟩ := hR σ
  set κ := ε / (sqrt e * h)
  refine ⟨ofZ (σ * r⁻¹)⁻¹, Subgroup.mem_map_of_mem _ (inv_mem hσr), r, hrR, A', B', D',
    ⟨by nlinarith, by nlinarith,
      ⟨t ^ 2 * m, by
        zify; push_cast [hδ', hA', hD'] at hAδ; push_cast [hNz, hm]
        linear_combination -(m : ℤ) * hAδ⟩,
      by nlinarith,
      Nat.eq_of_mul_eq_mul_left ht0 (by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hA', ← hB', ← hD', mul_one])⟩,
    κ * t, by rcases hε with rfl | rfl <;> dsimp [κ] <;> positivity, ?_⟩
  rw [coe_mul, show g.val = κ • !![(w00 : ℝ), b; w10, w11] by
      m2 <;> simp [hgm, κ, w00, w10, w11] <;> field_simp,
    hW, show hermMat A B D = (t : ℝ) • hermMat A' B' D' by simp [hermMat, hA', hB', hD']]
  simp only [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← coe_mul, ← map_mul,
    show (σ * r⁻¹)⁻¹ * σ = r by group]

theorem sigmaH_unique {r r' : SL(2, ℤ)} (hr : r ∈ R) (hr' : r' ∈ R) {a b d a' b' d' : ℕ}
    (hH : IsHermiteN N a b d) (hH' : IsHermiteN N a' b' d') {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {γ : SL(2, ℝ)} (hγ : γ ∈ Gamma0R N)
    (h : c • ((ofZ r : Matrix (Fin 2) (Fin 2) ℝ) * hermMat a b d) =
      (γ : Matrix (Fin 2) (Fin 2) ℝ) * (c' • ((ofZ r' : Matrix (Fin 2) (Fin 2) ℝ) * hermMat a' b' d'))) :
    r = r' ∧ a = a' ∧ b = b' ∧ d = d' := by
  have := ‹NeZero N›
  obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
  obtain ⟨ha, -, -, hbd, hprim⟩ := hH
  obtain ⟨-, -, -, hbd', hprim'⟩ := hH'
  wlog h0 : 0 ≤ (r'⁻¹ * (γ₀⁻¹ * r)) 0 0 generalizing c γ₀
  · exact this (neg_ne_zero.2 hc) (-γ₀) (by simp [Gamma0_mem, Gamma0_mem.1 hγ₀])
      (by simpa [neg_mul] using congrArg (-·) h) (by simp [-coe_inv, -coe_mul]; omega)
  set M := r'⁻¹ * (γ₀⁻¹ * r)
  have key : c • ((ofZ M).val * hermMat a b d) = c' • hermMat a' b' d' := by
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← coe_mul, ← map_mul,
      mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, coe_one, Matrix.one_mul] using
      congrArg ((ofZ (r'⁻¹ * γ₀⁻¹)).val * ·) h
  have e (i j) := congrArg (· i j) key
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [hermMat, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hM10 := (e10.resolve_left hc).resolve_right ha.ne'
  obtain ⟨h00, h11⟩ : M 0 0 = 1 ∧ M 1 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (by simpa [-det_coe, det_fin_two, hM10] using M.2) with h | h <;> omega
  simp [hM10, h00, h11] at e00 e01 e11
  have cross {y y' : ℤ} (h2 : c * y = c' * y') : (a : ℤ) * y' = a' * y := by
    rify; apply mul_left_cancel₀ hc'; linear_combination (y : ℝ) * e00 - a * h2
  have Y1 : (a : ℤ) * b' = a' * (b + M 0 1 * d) := cross (by simpa using e01)
  have Y2 : (a : ℤ) * d' = a' * d := cross (by simpa using e11)
  obtain rfl : a = a' := by
    trans (((a * a' : ℤ).gcd (a * b') : ℤ).gcd (a * d'))
    · simp [Int.gcd_mul_left, hprim']
    · rw [mul_comm (a : ℤ) a', Y1, Y2]
      simp only [Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul]
      rw [Int.gcd_assoc, Int.gcd_add_mul_right_left, ← Int.gcd_assoc]
      simp [hprim]
  zify at ha hbd hbd'
  obtain rfl : d = d' := by zify; nlinarith
  have := mul_left_cancel₀ (by omega) Y1
  have hk0 : M 0 1 = 0 := by nlinarith
  obtain rfl : b = b' := by zify; nlinarith
  refine ⟨(hR r).unique ⟨hr, by simp⟩ ⟨hr', ?_⟩, rfl, rfl, rfl⟩
  rw [show r * r'⁻¹ = γ₀ * (r' * M * r'⁻¹) by dsimp [M]; group,
    show M = 1 by m2 <;> simp [h00, h11, hk0, hM10]]
  simpa using hγ₀

private lemma sigmaH_bij {K : Subgroup SL2R} (hK0 : Gamma0R N ≤ K) (hKM : K ≤ MDelta N Δ) :
    Function.Bijective (fun x : SigmaHSet N R K =>
      (mk ⟨(projSL (sH x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2))⁻¹,
        K.inv_mem x.2.2.2⟩ : K ⧸ (Gamma0R N).subgroupOf K)) := by
  have hpos {a b d} (h : IsHermiteN N a b d) : 0 < (a : ℝ) * d := by
    have := h.1; have := h.2.1; positivity
  have hdet_sH (r a b d) : (sH r a b d).det = a * d := by
    rw [sH, det_mul, det_coe]; simp [hermMat, det_fin_two_of]
  have hcoe (r) {a b d} (hH : IsHermiteN N a b d) :
      (projSL (sH r a b d)).val = (sqrt (a * d))⁻¹ • sH r a b d := by
    simp [projSL, hdet_sH, hpos hH]
  constructor
  · rintro ⟨⟨r, a, b, d⟩, hr, hH, _⟩ ⟨⟨r', a', b', d'⟩, hr', hH', _⟩ hxy
    obtain ⟨rfl, rfl, rfl, rfl⟩ := sigmaH_unique hR hr hr' hH hH'
      (inv_ne_zero (sqrt_ne_zero'.2 (hpos hH))) (inv_ne_zero (sqrt_ne_zero'.2 (hpos hH')))
      (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 hxy)
      (by rw [← hcoe r hH, ← hcoe r' hH', ← coe_mul, inv_mul_cancel_right])
    rfl
  · exact Quotient.ind fun ⟨k, hk⟩ => by
      obtain ⟨γ, hγ, r, hr, a, b, d, hH, c, -, heq⟩ := exists_sigmaH Δ hR (hKM (K.inv_mem hk))
      set P := projSL (sH r a b d)
      obtain ⟨γ', hγ', hPe⟩ : ∃ γ' ∈ Gamma0R N, P = γ' * k⁻¹ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show c ^ 2 = ((sqrt (a * d))⁻¹) ^ 2 by
            rw [inv_pow, sq_sqrt (hpos hH).le]; exact eq_inv_of_mul_eq_one_left
              (by simpa only [det_coe, det_smul, Fintype.card_fin, hdet_sH] using congrArg det heq.symm)) with rfl | rfl
        · exact ⟨γ, hγ, Subtype.ext (by rw [hcoe r hH, heq])⟩
        · exact ⟨-γ, by simpa using mul_mem (show -1 ∈ Gamma0R N from ⟨-1, by simp [Gamma0_mem], by simp⟩) hγ,
            Subtype.ext (by rw [neg_mul, coe_neg, hcoe r hH, heq, neg_smul, neg_neg])⟩
      exact ⟨⟨(r, a, b, d), hr, hH, show P ∈ K from hPe ▸ mul_mem (hK0 hγ') (K.inv_mem hk)⟩,
        QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, P, hPe] using hγ')⟩

theorem relIndex_normG_eq_card_sigmaH :
    (Gamma0R N).relIndex (NormG (GammaDeltaR N Δ)) =
      Nat.card {x : SL(2, ℤ) × ℕ × ℕ × ℕ // x.1 ∈ R ∧ IsHermiteN N x.2.1 x.2.2.1 x.2.2.2 ∧
        projSL ((ofZ x.1 : Matrix (Fin 2) (Fin 2) ℝ) * hermMat x.2.1 x.2.2.1 x.2.2.2) ∈
          NormG (GammaDeltaR N Δ)} :=
  (Nat.card_congr (Equiv.ofBijective _ (sigmaH_bij Δ hR
    Gamma0R_le_normG_GD (normG_GammaDeltaR_le_MDelta N Δ)))).symm

end

theorem relIndex_Gamma0R_MDelta_ne_zero : (Gamma0R N).relIndex (MDelta N Δ) ≠ 0 := by
  obtain ⟨R, hR⟩ := exists_Gamma0Reps N
  let F := Fin (N + 1)
  have : Finite (SigmaHSet N R (MDelta N Δ)) := Finite.of_injective (β := (_ ⧸ Gamma0 N) × F × F × F)
    (fun ⟨⟨r, a, b, d⟩, _, ⟨ha, hd, hadN, hbd, _⟩, _⟩ =>
      have h1 := Nat.le_of_dvd (NeZero.pos N) hadN
      (mk r⁻¹, ⟨a, by nlinarith⟩, ⟨b, by nlinarith⟩, ⟨d, by nlinarith⟩))
    fun x y h => by
      have := (hR x.1.1).unique ⟨x.2.1, by simp⟩ ⟨y.2.1, by simpa using QuotientGroup.eq.1 (congrArg Prod.fst h)⟩
      simp_all [F, Subtype.ext_iff, Prod.ext_iff]
  exact Subgroup.index_ne_zero_iff_finite.2 (Finite.of_surjective _
    (sigmaH_bij Δ hR (Gamma0R_le_MDelta N Δ) le_rfl).2)

theorem finite_BG_GammaDeltaR : Finite (BG (GammaDeltaR N Δ)) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_BG_GammaDeltaR_eq]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite fun h0 =>
      relIndex_Gamma0R_MDelta_ne_zero N Δ (by
        rw [← Subgroup.relIndex_mul_relIndex (hHK := Gamma0R_le_normG_GD)
          (hKL := normG_GammaDeltaR_le_MDelta N Δ), h0, zero_mul]))

end

end

end NormalizerLean
