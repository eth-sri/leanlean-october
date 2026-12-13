module
public import Mathlib

@[expose] public section

open PowerSeries Finset Filter Topology Equiv

namespace TriangleGrowth

private abbrev S (m : ℕ) (x : ℝ) := ∑ i ∈ Ico 1 m, x ^ i
private abbrev R p q x := S p x * S q x

/-! ## Dihedral heads, raw normal forms, and group evaluation -/

private abbrev Raw := (Bool × ℕ) × List ℕ

private def VT : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | m₁, m₂, k :: r => 0 < k ∧ k < m₁ ∧ VT m₂ m₁ r

private abbrev V m₁ m₂ (v : Raw) := v.1.2 < m₁ ∧ VT m₂ m₁ v.2
private abbrev NF p q := {v : Raw // V p q v}
private def len (v : Raw) := v.1.1.toNat + v.1.2 + v.2.sum

private def swap : Raw → Raw
  | ((e, 0), []) => ((e, 0), [])
  | ((e, 0), k :: r) => ((e, k), r)
  | ((e, j + 1), r) => ((e, 0), (j + 1) :: r)

private lemma swap_V {m₁ m₂ v} (h : V m₁ m₂ v) (hm : 1 ≤ m₂ := by omega) :
    V m₂ m₁ (swap v) := by
  rcases v with ⟨⟨_, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp [swap, V, VT] at h ⊢ <;> grind

private lemma swap_swap {m₁ m₂ v} (h : V m₁ m₂ v) : swap (swap v) = v := by
  rcases v with ⟨⟨_, _ | _⟩, _ | ⟨_ | _, _⟩⟩ <;> first | rfl | simp [V, VT] at h

private lemma len_swap (v : Raw) : len (swap v) = len v := by
  rcases v with ⟨⟨_, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp [swap, len] <;> omega

private def toD (m : ℕ) (x : Bool × ℕ) : DihedralGroup m :=
  let g : DihedralGroup m := if x.2 % 2 = 0 then .r (x.2 / 2 : ℕ) else .sr (m - 1 - x.2 / 2 : ℕ)
  if x.1 then .sr 0 * g else g

private def ofD (m : ℕ) (g : DihedralGroup m) : Bool × ℕ :=
  let f (k : ZMod m) (b : Bool) :=
    if 2 * k.val < m then (b, 2 * k.val) else (!b, 2 * (m - k.val) - 1)
  match g with | .r k => f k false | .sr k => f k true

private abbrev da m (x : Bool × ℕ) := ofD m (.sr (-1) * toD m x)

section
variable {m : ℕ}

private lemma ofD_toD {x : Bool × ℕ} (hx : x.2 < m) : ofD m (toD m x) = x := by
  rcases x with ⟨_ | _, j⟩ <;>
    (simp [toD]; split_ifs <;>
      (simp only [ofD]; rw [ZMod.val_natCast_of_lt (by omega)]; split_ifs <;> grind))

section
variable [Fact (1 < m)]

private lemma ofD_lt (g : DihedralGroup m) : (ofD m g).2 < m := by
  rcases g with k | k <;> have := k.val_lt <;> simp [ofD] <;> split_ifs <;> omega

private lemma toD_ofD (g : DihedralGroup m) : toD m (ofD m g) = g := by
  rcases g with k | k <;> have := k.val_lt <;> simp [ofD] <;> split_ifs <;>
    simp [toD] <;> split_ifs <;> first | omega | (congr 1; convert ZMod.natCast_zmod_val k; omega)

private lemma val_add_one (k : ZMod m) :
    (k + 1).val = if k.val + 1 = m then 0 else k.val + 1 := by
  have := k.val_lt; rw [ZMod.val_add, ZMod.val_one]
  split_ifs with h <;> [simp [h]; exact Nat.mod_eq_of_lt (by omega)]

private lemma da_len {v : Raw} (hx : v.1.2 < m) :
    len (da m v.1, v.2) ≤ len v + 1 ∧
      (v.1.1 = false → 0 < v.1.2 → len (da m v.1, v.2) + 1 = len v) := by
  simp only [da, len]; generalize hg : toD m v.1 = g
  rw [← ofD_toD hx, hg]
  rcases g with k | k <;> [(rw [← sub_add_cancel k 1]; generalize k - 1 = k); skip] <;>
    (have hv := val_add_one k; have := k.val_lt
     simp only [ofD, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, neg_add_eq_sub, add_sub_cancel_right, sub_neg_eq_add]
     split_ifs at hv ⊢ <;> simp [hv] <;> omega)

end

section
variable {G : Type*} [Group G]

private def evalD (s c : G) : DihedralGroup m → G
  | .r k => (s * c) ^ k.val
  | .sr k => c * (s * c) ^ k.val

private lemma evalD_sr0 {s c : G} (hc : c * c = 1) (g : DihedralGroup m) :
    evalD s c (.sr 0 * g) = c * evalD s c g := by
  rcases g with k | k <;> simp [evalD, ← mul_assoc, hc]

private lemma evalD_srNeg1 {s c : G} (hs : s * s = 1) [Fact (1 < m)]
    (hrel : (s * c) ^ m = 1) (g : DihedralGroup m) :
    evalD s c (.sr (-1) * g) = s * evalD s c g := by
  have hpow (k : ZMod m) : (s * c) ^ (k + 1).val = s * c * (s * c) ^ k.val := by
    rw [val_add_one]; split_ifs with h <;> [rw [pow_zero, ← pow_succ', h, hrel]; rw [pow_succ']]
  rcases g with k | k <;> [(rw [← sub_add_cancel k 1]; generalize k - 1 = k); skip] <;>
    simp [evalD, sub_neg_eq_add, hpow, ← mul_assoc, hs]

private def tailP (c : G) : G → G → ℕ → ℕ → List ℕ → G
  | _, _, _, _, [] => 1
  | a, b, m₁, m₂, k :: r => evalD a c (toD m₁ (false, k)) * tailP c b a m₂ m₁ r

private def piH (a b c : G) m₁ m₂ (v : Raw) :=
  evalD a c (toD m₁ v.1) * tailP c b a m₂ m₁ v.2

private lemma piH_swap {a b c : G} (hc : c * c = 1) {m₁ m₂} (v : Raw) :
    piH b a c m₂ m₁ (swap v) = piH a b c m₁ m₂ v := by
  have h0 x m : evalD x c (toD m (false, 0)) = 1 := by simp [toD, evalD, -DihedralGroup.r_zero]
  have h1 x m j : evalD x c (toD m (true, j)) = c * evalD x c (toD m (false, j)) := evalD_sr0 hc _
  rcases v with ⟨⟨_ | _, _ | j⟩, _ | ⟨k, r⟩⟩ <;> simp [swap, piH, tailP, h0, h1, mul_assoc]

end
end

/-! ## Counting normal forms -/

private def tails (m₁ m₂ : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((range (m₁ - 1)).filter (· ≤ n)).biUnion fun k =>
      (tails m₂ m₁ (n - k)).image ((k + 1) :: ·)

private lemma mem_tails n : ∀ m₁ m₂ r, r ∈ tails m₁ m₂ n ↔ VT m₁ m₂ r ∧ r.sum = n :=
  Nat.strong_induction_on n fun n ih m₁ m₂ r => by
    rcases r with _ | ⟨k, _⟩ <;> cases n with
    | zero => simp [tails, VT]; try omega
    | succ n =>
      simp [tails, VT, ih _ (Nat.sub_lt_succ _ _)]
      try exact ⟨by grind, fun h => ⟨k - 1, by grind⟩⟩

private lemma tails_series m₁ m₂ :
    (PowerSeries.mk fun n => ((tails m₁ m₂ n).card : ℤ)) =
      1 + (PowerSeries.mk fun n => ((tails m₂ m₁ n).card : ℤ)) * ∑ i ∈ Ico 1 m₁, (X : ℤ⟦X⟧) ^ i := by
  ext n
  simp [coeff_one, mul_sum, coeff_mul_X_pow']
  cases n with
  | zero => simp [tails]
  | succ n =>
    rw [tails, card_biUnion, sum_Ico_eq_sum_range]
    · simp [card_image_of_injective _ List.cons_injective, sum_ite, add_comm 1]
    · rintro x _ y _ _; simp [disjoint_left]; grind

private def NFs p q n :=
  ((univ ×ˢ range p).filter fun x : Bool × ℕ => x.1.toNat + x.2 ≤ n).biUnion fun x =>
    (tails q p (n - (x.1.toNat + x.2))).image (x, ·)

private lemma mem_NFs p q n v : v ∈ NFs p q n ↔ V p q v ∧ len v = n := by
  rcases v with ⟨⟨_, _⟩, _⟩; simp [NFs, mem_tails, V, len]; grind

private lemma nf_series' p q (hq : 1 ≤ q := by omega) :
    (PowerSeries.mk fun n => ((NFs p q n).card : ℤ)) *
        (1 - (∑ i ∈ Ico 1 p, (X : ℤ⟦X⟧) ^ i) * (∑ i ∈ Ico 1 q, (X : ℤ⟦X⟧) ^ i)) =
      (1 + X) * (∑ i ∈ range p, (X : ℤ⟦X⟧) ^ i) * (∑ i ∈ range q, (X : ℤ⟦X⟧) ^ i) := by
  let A : ℤ⟦X⟧ := (X + 1) * ∑ j ∈ range p, X ^ j
  have hNF : (PowerSeries.mk fun n => ((NFs p q n).card : ℤ)) =
      (PowerSeries.mk fun n => ((tails q p n).card : ℤ)) * A := by
    ext n; rw [coeff_mk, NFs, card_biUnion]
    · simp [A, add_mul, mul_add, mul_sum, ← pow_succ', coeff_mul_X_pow', sum_filter, sum_product,
        card_image_of_injective _ (Prod.mk_right_injective _), apply_ite Nat.cast, add_comm 1,
        sum_add_distrib]
    · rintro x _ y _ _; simp [disjoint_left]; grind
  rw [hNF, range_eq_Ico q, sum_eq_sum_Ico_succ_bot hq, pow_zero]
  linear_combination A * tails_series q p + A * (∑ i ∈ Ico 1 q, (X : ℤ⟦X⟧) ^ i) * tails_series p q

/-! ## Rate function and normal-form helpers -/

private lemma S_nonneg m {x} (hx : 0 ≤ x) : 0 ≤ S m x :=
  sum_nonneg fun _ _ => pow_nonneg hx _

private lemma R_strictMono {p q} (hp : 2 ≤ p) (hq : 2 ≤ q) : StrictMonoOn (R p q) (Set.Ici 0) :=
  have hS {m} (hm : 2 ≤ m) : StrictMonoOn (S m) (Set.Ici 0) := fun _ hx _ _ hxy =>
    sum_lt_sum (fun _ _ => pow_le_pow_left₀ hx hxy.le _) ⟨1, mem_Ico.2 ⟨le_rfl, hm⟩, by simpa using hxy⟩
  fun _ hx _ hy hxy => mul_lt_mul'' (hS hp hx hy hxy) (hS hq hx hy hxy) (S_nonneg p hx) (S_nonneg q hx)

private lemma lt_of_R_lt {p q} {a b : ℝ} (h : R p q b⁻¹ < R p q a⁻¹)
    (hp : 2 ≤ p := by omega) (hq : 2 ≤ q := by omega)
    (ha : 0 < a := by linarith) (hb : 0 < b := by linarith) : a < b :=
  (inv_lt_inv₀ hb ha).1 (((R_strictMono hp hq).lt_iff_lt (inv_nonneg.2 hb.le) (inv_nonneg.2 ha.le)).1 h)

private lemma rate23_iff {τ} (hτ : 0 < τ := by linarith) : R 2 3 τ⁻¹ = 1 ↔ τ ^ 3 = τ + 1 := by
  have : τ ≠ 0 := hτ.ne'
  simp [R, S, sum_Ico_eq_sum_range, sum_range_succ]; field_simp; grind

private lemma VT_mono : ∀ {m₁ m₂ m₁' m₂'} r, m₁ ≤ m₁' → m₂ ≤ m₂' → VT m₁ m₂ r → VT m₁' m₂' r := fun
  | [], _, _, _ => trivial
  | _ :: r, h1, h2, h => ⟨h.1, h.2.1.trans_le h1, VT_mono r h2 h1 h.2.2⟩

private lemma NFs_mono {p q p' q'} (hp : p ≤ p') (hq : q ≤ q') n :
    NFs p q n ⊆ NFs p' q' n := fun v hv => by
  rw [mem_NFs] at hv ⊢; exact ⟨⟨hv.1.1.trans_le hp, VT_mono v.2 hq hp hv.1.2⟩, hv.2⟩

private lemma card_NFs_swap {p q} n (hp : 1 ≤ p := by omega) (hq : 1 ≤ q := by omega) :
    (NFs p q n).card = (NFs q p n).card :=
  have hm {a b} (hb : 1 ≤ b) v (hv : v ∈ NFs a b n) := (mem_NFs ..).2
    ⟨swap_V ((mem_NFs ..).1 hv).1, (len_swap v).trans ((mem_NFs ..).1 hv).2⟩
  have hi {a b} v (hv : v ∈ NFs a b n) := swap_swap ((mem_NFs ..).1 hv).1
  card_nbij' swap swap (hm hq) (hm hp) hi hi

private lemma nf23_facts :
    (NFs 2 3 0).card = 1 ∧ (NFs 2 3 1).card = 3 ∧ (NFs 2 3 2).card = 5 ∧
      (NFs 2 3 3).card = 7 ∧ (NFs 2 3 4).card = 9 ∧
      ∀ n, (NFs 2 3 (n + 5)).card = (NFs 2 3 (n + 3)).card + (NFs 2 3 (n + 2)).card := by
  have h := nf_series' 2 3
  simp [sum_Ico_eq_sum_range, sum_range_succ] at h; ring_nf at h
  have c n := congrArg (coeff n) h
  simp [coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_X] at c
  grind

private lemma nf23_bounds {ρ} (hρ : 1 < ρ) (hρ3 : ρ ^ 3 = ρ + 1) n :
    2 * ρ ^ (n + 2) ≤ ((NFs 2 3 (n + 2)).card : ℝ) ∧
      ((NFs 2 3 (n + 2)).card : ℝ) ≤ 4 * ρ ^ (n + 2) := by
  obtain ⟨-, -, h2, h3, h4, hrec⟩ := nf23_facts
  exact Nat.strong_induction_on n fun n ih => by
    rcases n with _ | _ | _ | m <;>
      [simp [h2]; simp [h3, hρ3]; (rw [pow_succ]; simp [h4, hρ3]);
       (have ⟨_, _⟩ := ih (m + 1) (by omega); have ⟨_, _⟩ := ih m (by omega)
        simp only [Nat.add_assoc] at *; rw [hrec m, Nat.cast_add]
        have : ρ ^ (m + 5) = ρ ^ (m + 3) + ρ ^ (m + 2) := by linear_combination ρ ^ (m + 2) * hρ3)] <;>
      constructor <;> nlinarith [pow_succ ρ 2]

/-! ## The twenty compared theorems -/

/-- **(2) Non-vacuity**: the Coxeter matrix of type `(p, q, ∞)` exists for all `p, q ≥ 2`. -/
theorem triangle_matrix_exists (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ M : CoxeterMatrix (Fin 3), M 0 1 = 0 ∧ M 0 2 = p ∧ M 1 2 = q :=
  ⟨⟨!![1, 0, p; 0, 1, q; p, q, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i => by fin_cases i <;> rfl,
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all <;> omega⟩, rfl, rfl, rfl⟩

section
variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 3)} (cs : CoxeterSystem M W)

private lemma sphere_eq_card {p q} (h01 : M 0 1 = 0) (h02 : M 0 2 = p) (h12 : M 1 2 = q)
    {n} (hp : 2 ≤ p := by omega) (hq : 2 ≤ q := by omega) :
    Nat.card {w : W // cs.length w = n} = (NFs p q n).card := by
  have : Fact (1 < p) := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  let actD a b [Fact (1 < a)] : DihedralGroup a →* Perm (NF a b) :=
    letI : MulAction (DihedralGroup a) (NF a b) :=
      { smul h v := ⟨(ofD a (h * toD a v.1.1), v.1.2), ofD_lt _, v.2.2⟩
        one_smul v := Subtype.ext (by simp [HSMul.hSMul, SMul.smul, ofD_toD v.2.1])
        mul_smul _ _ _ := Subtype.ext (by simp [HSMul.hSMul, SMul.smul, toD_ofD, mul_assoc]) }
    MulAction.toPermHom _ _
  let sw : NF p q ≃ NF q p := ⟨fun v => ⟨swap v.1, swap_V v.2⟩, fun v => ⟨swap v.1, swap_V v.2⟩,
    fun v => Subtype.ext (swap_swap v.2), fun v => Subtype.ext (swap_swap v.2)⟩
  let d1 := sw.symm.permCongrHom.toMonoidHom.comp (actD q p)
  let g : Fin 3 → Perm (NF p q)
    | 0 => actD p q (.sr (-1))
    | 1 => d1 (.sr (-1))
    | 2 => actD p q (.sr 0)
  have h2v {a b} [Fact (1 < a)] (v : NF a b) :
      (actD a b (.sr 0) v).1 = ((!v.1.1.1, v.1.1.2), v.1.2) := by
    change (ofD a (.sr 0 * toD a v.1.1), _) = _
    have := ofD_toD v.2.1; generalize toD a v.1.1 = g at *
    rcases g with k | k <;> simp [← this, ofD] <;> split_ifs <;> rfl
  have h2sw : g 2 = d1 (.sr 0) := Equiv.ext fun v => Subtype.ext <| by
    change (actD p q (.sr 0) v).1 = swap (actD q p (.sr 0) (sw v)).1
    rw [h2v, h2v]
    rcases v with ⟨⟨⟨_, _ | _⟩, _ | ⟨_ | _, _⟩⟩, hv⟩ <;> first | rfl | simp [V, VT] at hv
  have hrel {m} (f : DihedralGroup m →* Perm (NF p q)) u v :
      (f (.sr u) * f (.sr v)) ^ m = 1 := by simp [← map_mul, ← map_pow, DihedralGroup.r_pow]
  have hlift : M.IsLiftable g := fun
    | 0, 0 | 1, 1 | 2, 2 => by simp [g, ← map_mul]
    | 0, 1 | 1, 0 => by simp [M.symmetric, h01]
    | 0, 2 | 2, 0 => by simp [M.symmetric, h02, g, hrel]
    | 1, 2 | 2, 1 => by rw [h2sw]; simp [M.symmetric, h12, g, hrel]
  let nf0 : NF p q := ⟨((false, 0), []), ⟨by grind, trivial⟩⟩
  let ev w := cs.lift ⟨g, hlift⟩ w nf0
  have ev_mul i w : ev (cs.simple i * w) = g i (ev w) := by simp [ev, cs.lift_apply_simple]
  let piA (v : NF p q) := piH (cs.simple 0) (cs.simple 1) (cs.simple 2) p q v.1
  have piA_nil : piA nf0 = 1 := by simp [piA, piH, tailP, nf0, toD, evalD, -DihedralGroup.r_zero]
  have hg1 v : (g 1 v).1 = swap (da q (swap v.1).1, (swap v.1).2) := rfl
  have piA_act i v : piA (g i v) = cs.simple i * piA v := by
    have hs := cs.simple_mul_simple_self
    fin_cases i <;>
      [skip; (dsimp [piA]; rw [hg1, piH_swap (hs 2), ← piH_swap (hs 2) v.1]); skip] <;>
      simp [piA, piH, g, actD, HSMul.hSMul, SMul.smul, toD_ofD, mul_assoc,
        evalD_srNeg1 (hs 0) (h02 ▸ cs.simple_mul_simple_pow 0 2),
        evalD_srNeg1 (hs 1) (h12 ▸ cs.simple_mul_simple_pow 1 2),
        evalD_sr0 (hs 2)]
  have piA_ev w : piA (ev w) = w := by
    induction w using cs.simple_induction_left with
    | one => simp [ev, piA_nil]
    | mul_simple_left w i ih => rw [ev_mul, piA_act, ih]
  have piA_props v : cs.length (piA v) ≤ len v.1 ∧ ev (piA v) = v := by
    induction hk : len v.1 generalizing v with
    | zero =>
      have hv : v = nf0 := Subtype.ext <| by
        rcases v with ⟨⟨⟨_ | _, _⟩, _ | _⟩, hv⟩ <;> simp [len, nf0, V, VT] at hk hv ⊢ <;> grind
      simp [hv, piA_nil, ev]
    | succ k ih =>
      have ⟨i, hi⟩ : ∃ i, len (g i v).1 + 1 = len v.1 := match v with
        | ⟨((false, 0), []), _⟩ => by simp [len] at hk
        | ⟨((false, 0), a :: r), hv⟩ => ⟨1, by
            rw [hg1, len_swap]; exact ((da_len hv.2.2.1).2 rfl hv.2.1).trans (len_swap _)⟩
        | ⟨((false, j + 1), _), hv⟩ => ⟨0, (da_len hv.1).2 rfl j.succ_pos⟩
        | ⟨((true, _), _), _⟩ => ⟨2, by simp [g, h2v, len]; omega⟩
      have hvv : g i (g i v) = v := Equiv.ext_iff.1 (by simpa using hlift i i) v
      obtain ⟨_, hev⟩ := ih (g i v) (by omega)
      rw [← hvv, piA_act, ev_mul, hev, hvv]
      exact ⟨le_trans (cs.length_mul_le _ _) (by simp; omega), rfl⟩
  have len_eq w : cs.length w = len (ev w).1 := le_antisymm
    (by simpa [piA_ev w] using (piA_props (ev w)).1) <| by
      obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w; rw [hω.eq]; clear hω
      induction ω with
      | nil => simp [ev, nf0, len]
      | cons i ω ih =>
        rw [cs.wordProd_cons, ev_mul]
        refine le_trans ?_ (Nat.succ_le_succ ih); generalize ev (cs.wordProd ω) = u
        match i with
        | 0 => exact (da_len u.2.1).1
        | 1 => rw [hg1, len_swap, ← len_swap u.1]; exact (da_len (swap_V u.2).1).1
        | 2 => simp [g, h2v, len]; cases u.1.1.1 <;> grind
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    ⟨fun ⟨w, hw⟩ => ⟨(ev w).1, (mem_NFs ..).2 ⟨(ev w).2, len_eq w ▸ hw⟩⟩,
     fun v => let hv := (mem_NFs ..).1 v.2; ⟨piA ⟨v.1, hv.1⟩, by simp [len_eq, (piA_props _).2, hv.2]⟩,
     fun w => Subtype.ext (piA_ev w.1),
     fun v => Subtype.ext (by simp [(piA_props _).2])⟩

section
variable {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
include hp hq

section
variable (h01 : M 0 1 = 0) (h02 : M 0 2 = p) (h12 : M 1 2 = q)
include h01 h02 h12

/-- **(1) The growth series of the triangle Coxeter group `(p, q, ∞)`.** -/
theorem growth_series :
    (PowerSeries.mk fun n => (Nat.card {w : W // cs.length w = n} : ℤ)) *
        (1 - (∑ i ∈ Ico 1 p, (X : ℤ⟦X⟧) ^ i) * (∑ i ∈ Ico 1 q, (X : ℤ⟦X⟧) ^ i)) =
      (1 + X) * (∑ i ∈ range p, (X : ℤ⟦X⟧) ^ i) * (∑ i ∈ range q, (X : ℤ⟦X⟧) ^ i) := by
  simp_rw [sphere_eq_card cs h01 h02 h12]; exact nf_series' p q

/-- **(16) Growth rate of every member**: `a(n)^{1/n} → τ`, the root of the rate equation. -/
theorem sphere_root_tendsto_rate (τ : ℝ) (hτ : 1 < τ)
    (hτeq : (∑ i ∈ Ico 1 p, τ⁻¹ ^ i) * (∑ i ∈ Ico 1 q, τ⁻¹ ^ i) = 1) :
    Tendsto (fun n : ℕ => (Nat.card {w : W // cs.length w = n} : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 τ) := by
  simp_rw [sphere_eq_card cs h01 h02 h12]
  let f n := (NFs p q n).card
  let Rec (u : ℕ → ℝ) := ∀ n, p + q ≤ n → u n = ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 q, u (n - (i + j))
  have hτ0 : 0 < τ := by linarith
  have hrec : Rec fun n => (f n : ℝ) := fun n hn => by
    have h := congrArg (coeff n) (nf_series' p q)
    simp [mul_sub, add_mul, sum_mul, mul_sum, ← pow_add, ← pow_succ', coeff_X_pow, coeff_mul_X_pow'] at h
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => ite_eq_left (by grind),
      sum_eq_zero (s := range q) fun _ ha => sum_eq_zero fun _ hb => by grind] at h
    dsimp; rw [sum_comm]; exact_mod_cast sub_eq_zero.1 h
  have hvt k : ∀ {a b}, 2 ≤ a → 2 ≤ b → VT a b (List.replicate k 1) := by
    induction k <;> simp [VT, List.replicate_succ]; grind
  have hsc a : Rec fun n => a * τ ^ n := fun n hn => by
    dsimp; rw [← mul_one (a * τ ^ n), ← hτeq, sum_mul_sum]; simp_rw [mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← pow_add, inv_pow, ← pow_sub₀ τ hτ0.ne' (by grind)]
  have hrec_le {u v} (hu : Rec u) (hv : Rec v) (hb : ∀ n < p + q, u n ≤ v n)
      (h0 : ∀ n, 0 ≤ u n := by intro _; positivity) n :
      u n ^ (n : ℝ)⁻¹ ≤ v n ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow (h0 n) (Nat.strong_induction_on n fun n ih =>
      if hn : n < p + q then hb n hn else by
        rw [hu n (by omega), hv n (by omega)]
        exact sum_le_sum fun i hi => sum_le_sum fun j hj => ih _ (by grind)) (by positivity)
  let S0 := ∑ m ∈ range (p + q), f m
  have hlim {a} (ha : 0 < a) : Tendsto (fun n : ℕ => (a * τ ^ n) ^ (n : ℝ)⁻¹) atTop (𝓝 τ) := by
    simpa using ((tendsto_const_nhds.rpow tendsto_inv_atTop_nhds_zero_nat (.inl ha.ne')).mul_const τ).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.mul_rpow ha.le (by positivity), Real.pow_rpow_inv_natCast hτ0.le (by omega)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim (by positivity))
    (hlim (Nat.cast_add_one_pos S0))
    (hrec_le (hsc (τ ^ (p + q))⁻¹) hrec fun n hn =>
      le_trans (by rw [← div_eq_inv_mul, div_le_one (by positivity)]; exact pow_le_pow_right₀ hτ.le hn.le)
        (by exact_mod_cast card_pos.2 ⟨((false, 0), List.replicate n 1),
          (mem_NFs ..).2 ⟨⟨by grind, hvt n hq hp⟩, by simp [len]⟩⟩))
    (hrec_le hrec (hsc ((S0 : ℝ) + 1)) fun n hn => by
      have : (f n : ℝ) ≤ S0 := mod_cast single_le_sum (by simp) (mem_range.2 hn)
      nlinarith [one_le_pow₀ (n := n) hτ.le])

end

/-- **(14) The plastic number bounds the whole family from below**: for every hyperbolic
`(p, q, ∞)`, `2ρⁿ ≤ a(n)` for `n ≥ 2`. -/
theorem sphere_ge_plastic (hpq : (p, q) ≠ (2, 2))
    (h01 : M 0 1 = 0) (h02 : M 0 2 = p) (h12 : M 1 2 = q)
    (ρ : ℝ) (hρ : 1 < ρ) (hρ3 : ρ ^ 3 = ρ + 1) (n : ℕ) :
    2 * ρ ^ (n + 2) ≤ (Nat.card {w : W // cs.length w = n + 2} : ℝ) := by
  rw [sphere_eq_card cs h01 h02 h12]
  refine le_trans (nf23_bounds hρ hρ3 n).1 (Nat.cast_le.2 ?_)
  rcases lt_or_ge 2 p with hp3 | hp2
  · rw [card_NFs_swap]; exact card_le_card (NFs_mono hp3 hq _)
  · exact card_le_card (NFs_mono (by omega) (by grind) _)

end

section
variable (h01 : M 0 1 = 0)
include h01

/-- **(4) `(2,4,∞)`.** -/
theorem growth_series_24 (h02 : M 0 2 = 2) (h12 : M 1 2 = 4) :
    (PowerSeries.mk fun n => (Nat.card {w : W // cs.length w = n} : ℤ)) *
        (1 - X ^ 2 - X ^ 3 - X ^ 4) = (1 + X) ^ 2 * (1 + X + X ^ 2 + X ^ 3) := by
  have h := growth_series cs le_rfl (by omega) h01 h02 h12
  simp [sum_Ico_eq_sum_range, sum_range_succ] at h; linear_combination h

/-- **(5) `(3,3,∞)`.** -/
theorem growth_series_33 (h02 : M 0 2 = 3) (h12 : M 1 2 = 3) :
    (PowerSeries.mk fun n => (Nat.card {w : W // cs.length w = n} : ℤ)) *
        (1 - X ^ 2 - 2 * X ^ 3 - X ^ 4) = (1 + X) * (1 + X + X ^ 2) ^ 2 := by
  have h := growth_series cs (by omega) (by omega) h01 h02 h12
  simp [sum_Ico_eq_sum_range, sum_range_succ] at h; linear_combination h

section
variable (h02 : M 0 2 = 2) (h12 : M 1 2 = 3)
include h02 h12

/-- **(3) `(2,3,∞)`.** -/
theorem growth_series_23 :
    (PowerSeries.mk fun n => (Nat.card {w : W // cs.length w = n} : ℤ)) * (1 - X ^ 2 - X ^ 3) =
      (1 + X) ^ 2 * (1 + X + X ^ 2) := by
  have h := growth_series cs le_rfl (by omega) h01 h02 h12
  simp [sum_Ico_eq_sum_range, sum_range_succ] at h; linear_combination h

/-- **(6) `(2,3,∞)` sphere sizes**: `1, 3, 5, 7, 9`, then `a(n+5) = a(n+3) + a(n+2)`. -/
theorem sphere23_values :
    Nat.card {w : W // cs.length w = 0} = 1 ∧ Nat.card {w : W // cs.length w = 1} = 3 ∧
      Nat.card {w : W // cs.length w = 2} = 5 ∧ Nat.card {w : W // cs.length w = 3} = 7 ∧
      Nat.card {w : W // cs.length w = 4} = 9 ∧
      ∀ n : ℕ, Nat.card {w : W // cs.length w = n + 5} =
        Nat.card {w : W // cs.length w = n + 3} + Nat.card {w : W // cs.length w = n + 2} := by
  simp_rw [sphere_eq_card cs h01 h02 h12]; exact nf23_facts

/-- **(7)** The recursion of (6) fails one step earlier: `a(4) ≠ a(2) + a(1)`. -/
theorem sphere23_rec_fails_at_4 :
    Nat.card {w : W // cs.length w = 4} ≠
      Nat.card {w : W // cs.length w = 2} + Nat.card {w : W // cs.length w = 1} := by
  grind [sphere23_values cs h01 h02 h12]

/-- **(8) Padovan**: `a(n) = Pad(n + 5)` for `n ≥ 2`. -/
theorem sphere23_padovan (pad : ℕ → ℕ) (hp0 : pad 0 = 1) (hp1 : pad 1 = 1) (hp2 : pad 2 = 1)
    (hpr : ∀ n, pad (n + 3) = pad (n + 1) + pad n) (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {w : W // cs.length w = n} = pad (n + 5) := by
  obtain ⟨-, -, h2, h3, h4, hrec⟩ := sphere23_values cs h01 h02 h12
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => grind
    | m + 5 => rw [hrec]; grind [ih (m + 3), ih (m + 2)]

section
variable (ρ : ℝ) (hρ : 1 < ρ) (hρ3 : ρ ^ 3 = ρ + 1)
include hρ hρ3

/-- **(10) Two-sided growth bound** for `(2,3,∞)`: `2ρⁿ ≤ a(n) ≤ 4ρⁿ`, `n ≥ 2`. -/
theorem sphere23_growth_bounds (n : ℕ) :
    2 * ρ ^ (n + 2) ≤ (Nat.card {w : W // cs.length w = n + 2} : ℝ) ∧
      (Nat.card {w : W // cs.length w = n + 2} : ℝ) ≤ 4 * ρ ^ (n + 2) := by
  rw [sphere_eq_card cs h01 h02 h12]; exact nf23_bounds hρ hρ3 n

/-- **(11) Growth rate** of `(2,3,∞)`: `a(n)^{1/n} → ρ`, the plastic number. -/
theorem sphere23_root_tendsto :
    Tendsto (fun n : ℕ => (Nat.card {w : W // cs.length w = n} : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 ρ) :=
  sphere_root_tendsto_rate cs le_rfl (by omega) h01 h02 h12 ρ hρ (Iff.mpr rate23_iff hρ3)

end
end
end
end

section
variable {W W' : Type*} [Group W] [Group W'] {M M' : CoxeterMatrix (Fin 3)}
  (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')

/-- **(12) Monotonicity** in `(p, q)`: `a_{p,q}(n) ≤ a_{p',q'}(n)` for `p ≤ p'`, `q ≤ q'`. -/
theorem sphere_mono {p q p' q' : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpp : p ≤ p') (hqq : q ≤ q')
    (h01 : M 0 1 = 0) (h02 : M 0 2 = p) (h12 : M 1 2 = q) (h01' : M' 0 1 = 0) (h02' : M' 0 2 = p')
    (h12' : M' 1 2 = q') (n : ℕ) :
    Nat.card {w : W // cs.length w = n} ≤ Nat.card {w : W' // cs'.length w = n} := by
  rw [sphere_eq_card cs h01 h02 h12, sphere_eq_card cs' h01' h02' h12']
  exact card_le_card (NFs_mono hpp hqq n)

/-- **(13) Symmetry**: `a_{p,q}(n) = a_{q,p}(n)`. -/
theorem sphere_symm {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h01 : M 0 1 = 0) (h02 : M 0 2 = p)
    (h12 : M 1 2 = q) (h01' : M' 0 1 = 0) (h02' : M' 0 2 = q) (h12' : M' 1 2 = p) (n : ℕ) :
    Nat.card {w : W // cs.length w = n} = Nat.card {w : W' // cs'.length w = n} := by
  rw [sphere_eq_card cs h01 h02 h12, sphere_eq_card cs' h01' h02' h12']
  exact card_NFs_swap n

end

/-- **(17) The rate is strictly increasing** in `(p, q)`. -/
theorem rate_lt_rate {p q p' q' : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpp : p ≤ p') (hqq : q ≤ q')
    (hne : (p, q) ≠ (p', q')) (τ τ' : ℝ) (hτ : 1 < τ) (hτ' : 1 < τ')
    (hτeq : (∑ i ∈ Ico 1 p, τ⁻¹ ^ i) * (∑ i ∈ Ico 1 q, τ⁻¹ ^ i) = 1)
    (hτeq' : (∑ i ∈ Ico 1 p', τ'⁻¹ ^ i) * (∑ i ∈ Ico 1 q', τ'⁻¹ ^ i) = 1) : τ < τ' := by
  have hx : 0 < τ⁻¹ := inv_pos.2 (by linarith)
  have hlt {a b} (h : a < b) (ha : 1 ≤ a := by omega) : S a τ⁻¹ < S b τ⁻¹ :=
    sum_lt_sum_of_subset (Ico_subset_Ico_right h.le) (mem_Ico.2 ⟨ha, h⟩) (by simp) (by positivity)
      fun _ _ _ => by positivity
  have hle {a b} (h : a ≤ b) (ha : 1 ≤ a := by omega) := h.eq_or_lt.elim (· ▸ le_rfl) fun h => (hlt h).le
  refine lt_of_R_lt (hτeq'.trans_lt ?_)
  have : 0 < S p τ⁻¹ ∧ 0 < S q τ⁻¹ := by constructor <;> nlinarith [S_nonneg p hx.le, S_nonneg q hx.le]
  rcases lt_or_ge p p' with h | h
  · nlinarith [hlt h, hle hqq]
  · nlinarith [hle hpp, hlt (by grind : q < q')]

section
variable {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)

include hp hq in
/-- **(15) The rate equation** has exactly one root `τ > 1` for every hyperbolic `(p, q)`. -/
theorem rate_exists_unique (hpq : (p, q) ≠ (2, 2)) :
    ∃! τ : ℝ, 1 < τ ∧ (∑ i ∈ Ico 1 p, τ⁻¹ ^ i) * (∑ i ∈ Ico 1 q, τ⁻¹ ^ i) = 1 := by
  have h0 : R p q 0 = 0 := by simp [R, S, zero_pow_eq]
  have h1 : 1 < R p q 1 := by
    simp [R, S, ← Nat.cast_mul]; exact_mod_cast Nat.one_lt_mul_iff.2 ⟨by omega, by omega, by grind⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc zero_le_one (by fun_prop)
    ⟨by linarith, h1.le⟩
  have hx0 : 0 < x := hx.1.lt_of_ne' fun h => by simp [h, h0] at hgx
  have hx1 : x < 1 := hx.2.lt_of_ne fun h => by linarith [h ▸ hgx]
  refine ⟨x⁻¹, ⟨(one_lt_inv₀ hx0).2 hx1, by simpa using hgx⟩, fun τ ⟨hτ1, hτ2⟩ => inv_eq_iff_eq_inv.1 <|
    (R_strictMono hp hq).injOn (inv_nonneg.2 (by linarith)) hx0.le (hτ2.trans hgx.symm)⟩

/-- **(9)** The plastic number exists and is unique. -/
theorem plastic_exists_unique : ∃! ρ : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ + 1 := by
  obtain ⟨ρ, ⟨h1, h2⟩, hu⟩ := rate_exists_unique (p := 2) (q := 3) le_rfl (by omega) (by decide)
  exact ⟨ρ, ⟨h1, Iff.mp rate23_iff h2⟩, fun y ⟨hy1, hy2⟩ => hu y ⟨hy1, Iff.mpr rate23_iff hy2⟩⟩

section
variable (τ : ℝ) (hτ : 1 < τ)
  (hτeq : (∑ i ∈ Ico 1 p, τ⁻¹ ^ i) * (∑ i ∈ Ico 1 q, τ⁻¹ ^ i) = 1)
include hp hq hτ hτeq

/-- **(18) The plastic number is the minimal rate**: `ρ ≤ τ`, with equality exactly for
`(p, q) = (2, 3)` and `(3, 2)`. -/
theorem plastic_le_rate (ρ : ℝ) (hρ : 1 < ρ) (hρ3 : ρ ^ 3 = ρ + 1) :
    ρ ≤ τ ∧ (τ = ρ ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
  have hρ23 : R 2 3 ρ⁻¹ = 1 := Iff.mpr rate23_iff hρ3
  by_cases h23 : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
  · have hτρ : τ = ρ := plastic_exists_unique.unique
      ⟨hτ, Iff.mp rate23_iff (by rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind)⟩ ⟨hρ, hρ3⟩
    exact ⟨hτρ.ge, iff_of_true hτρ h23⟩
  · have hlt : ρ < τ := by
      rcases lt_or_ge 2 p with hp3 | hp2
      · exact rate_lt_rate (by omega) le_rfl hp3 hq (by grind) ρ τ hρ hτ (by rw [mul_comm]; exact hρ23) hτeq
      · have hq3 : 3 ≤ q := by
          by_contra; obtain ⟨rfl, rfl⟩ : p = 2 ∧ q = 2 := by omega
          simp [← sq] at hτeq; grind
        exact rate_lt_rate le_rfl (by omega) (by omega) hq3 (by grind) ρ τ hρ hτ hρ23 hτeq
    exact ⟨hlt.le, iff_of_false hlt.ne' h23⟩

/-- **(19)** Every rate is below `2`. -/
theorem rate_lt_two : τ < 2 := by
  have hS {m} (hm : 1 ≤ m := by omega) : S m 2⁻¹ < 1 := by
    have := geom_sum_Ico_mul_neg (2⁻¹ : ℝ) hm
    linarith [show (0 : ℝ) < 2⁻¹ ^ m by positivity]
  exact lt_of_R_lt <|
    ((mul_le_of_le_one_right (S_nonneg p (by positivity)) (le_of_lt hS)).trans_lt hS).trans_eq hτeq.symm

end
end

/-- **(20)** The rates tend to `2` as `p, q → ∞`. -/
theorem rate_tendsto_two (σ : ℝ) (hσ : σ < 2) :
    ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q → ∀ τ : ℝ, 1 < τ →
      (∑ i ∈ Ico 1 p, τ⁻¹ ^ i) * (∑ i ∈ Ico 1 q, τ⁻¹ ^ i) = 1 → σ < τ := by
  rcases le_or_gt σ 1 with h1 | h1
  · exact ⟨0, fun _ _ _ _ _ hτ _ => h1.trans_lt hτ⟩
  have hσ0 : 0 < σ := by linarith
  have hy1 : σ⁻¹ < 1 := (inv_lt_one₀ hσ0).2 h1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by rw [sub_pos]; nlinarith [mul_inv_cancel₀ hσ0.ne'] : 0 < 2 * σ⁻¹ - 1) hy1
  refine ⟨N + 2, fun p q hp hq τ hτ heq => ?_⟩
  have hS {m} (hm : N + 2 ≤ m) : 1 < S m σ⁻¹ := by
    have := geom_sum_Ico_mul_neg σ⁻¹ (by omega : 1 ≤ m)
    have := pow_le_pow_of_le_one (by positivity) hy1.le (by omega : N ≤ m)
    nlinarith [pow_one σ⁻¹]
  exact lt_of_R_lt (heq.trans_lt (by nlinarith [hS hp, hS hq]))

end TriangleGrowth
