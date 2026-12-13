module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib

namespace SemigroupBetti

open Finset MvPolynomial
open scoped Classical

attribute [local grind =] Pi.add_apply Pi.sub_apply Finset.mem_compl

noncomputable section

abbrev V := Fin 4 → ℕ
abbrev F4 := Finset (Fin 4)
abbrev e : Fin 4 → ℕ → V := Pi.single

lemma e_le {i k z} (h : k ≤ z i) : e i k ≤ z := fun _ => by grind

def Multi (z : V) := ∃ a b, a ≠ b ∧ 0 < z a ∧ 0 < z b

structure GenData where
  n : V
  hpos : 0 < n 0
  hmono : StrictMono n

namespace GenData

variable (G : GenData)

def g := Nat.gcd (G.n 1 - G.n 0) (Nat.gcd (G.n 2 - G.n 0) (G.n 3 - G.n 0))
def W := (G.n 3 - G.n 0) / G.g
def nu (z : V) := ∑ i, z i * G.n i

lemma n_pos (i) : 0 < G.n i := G.hpos.trans_le <| G.hmono.monotone i.zero_le

@[simp] lemma nu_add (x y) : G.nu (x + y) = G.nu x + G.nu y := by simp [nu, add_mul, sum_add_distrib]
@[simp] lemma nu_single (i k) : G.nu (e i k) = k * G.n i := by simp [nu, Pi.single_apply]

lemma nu_sub {x y} (h : x ≤ y) : G.nu y = G.nu x + G.nu (y - x) := by
  rw [← G.nu_add, add_tsub_cancel_of_le h]

/-! ### Critical exponents -/

lemma crit_exists (i) : ∃ k y, G.nu y = k * G.n i ∧ ∃ j, j ≠ i ∧ 0 < y j :=
  ⟨G.n (i + 1), e (i + 1) (G.n i), by simp [mul_comm], i + 1, by grind, by simpa using G.n_pos i⟩

def crit (i) := Nat.find (G.crit_exists i)

/-! ### Splits, selected vectors, and interior bounds -/

def IsSplit (d) (K : F4) :=
  #K = 2 ∧ (∃ z, G.nu z = d ∧ ∀ i ∈ K, 0 < z i) ∧
    (∃ y, G.nu y = d ∧ ∀ j ∉ K, 0 < y j) ∧
    ∀ b, G.nu b = d → ∀ i ∈ K, ∀ j ∉ K, b i = 0 ∨ b j = 0

lemma IsSplit.compl {G : GenData} {d K} (h : G.IsSplit d K) : G.IsSplit d Kᶜ :=
  ⟨by simp [card_compl, h.1], by simpa using h.2.2.1, by simpa using h.2.1,
    fun b hb i hi j hj => (h.2.2.2 b hb j (by grind) i (by grind)).symm⟩

def sel (d) (K : F4) := Classical.epsilon fun z => G.nu z = d ∧ ∀ i ∈ K, 0 < z i

lemma sel_nu {d K} (hS : G.IsSplit d K) : G.nu (G.sel d K) = d := (Classical.epsilon_spec hS.2.1).1

lemma sel_pos {d K} (hS : G.IsSplit d K) (i) (hi : i ∈ K := by decide) : 0 < G.sel d K i :=
  (Classical.epsilon_spec hS.2.1).2 i hi

lemma sel_eq_zero {d K} (hS : G.IsSplit d K) (i) (hi : i ∉ K := by decide) :
    G.sel d K i = 0 :=
  let ⟨k, hk⟩ := card_pos.1 (hS.1.symm ▸ Nat.zero_lt_two)
  (hS.2.2.2 _ (G.sel_nu hS) k hk i hi).resolve_left (G.sel_pos hS k hk).ne'

lemma no_replace {d K} (hS : G.IsSplit d K) (u v)
    (hUz : u ≤ G.sel d K) (hUV : G.nu u = G.nu v) (k) (hk : u k < G.sel d K k)
    (j) (hVj : 0 < v j) (hj : j ∉ K := by decide) : False := by
  have := hS.2.2.2 (G.sel d K - u + v)
    (by simp [add_comm, ← hUV, ← G.nu_sub hUz, G.sel_nu hS]) k
    (by by_contra hkK; have := G.sel_eq_zero hS k hkK; omega) j hj
  grind

lemma sel_antichain {K d d'} (hS : G.IsSplit d K) (hS' : G.IsSplit d' K)
    (hne : d ≠ d') (hle : G.sel d K ≤ G.sel d' K) : False :=
  let hz := G.sel_nu hS
  let ⟨_, i, hi⟩ := Pi.lt_def.1 (hle.lt_of_ne fun h => hne (hz.symm.trans (h ▸ G.sel_nu hS')))
  let ⟨j, hj⟩ := card_pos.1 (hS.compl.1.symm ▸ Nat.zero_lt_two)
  G.no_replace hS' _ _ hle (hz.trans (G.sel_nu hS.compl).symm) i hi j (G.sel_pos hS.compl j hj) (by grind)

lemma sel_coord_injOn {K} (k) (hk : k ∈ K := by decide) :
    Set.InjOn (G.sel · K k) {d | G.IsSplit d K} := by
  intro d hd d' hd' h
  by_contra hne
  wlog hle : ∀ i ∈ K, G.sel d K i ≤ G.sel d' K i generalizing d d'
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 hd.1; exact this hd' hd h.symm (Ne.symm hne) (by grind)
  exact G.sel_antichain hd hd' hne fun j =>
    if hj : j ∈ K then hle j hj else by rw [G.sel_eq_zero hd j hj, G.sel_eq_zero hd' j hj]

lemma sel_coord_le {d K} (hS : G.IsSplit d K) (c j1 j2 m x y)
    (hc : c ∈ K) (hnu : m * G.n c = x * G.n j1 + y * G.n j2) (hx : 0 < x) (hy : 0 < y)
    (hneq : j1 ≠ j2 ∧ j1 ≠ c ∧ j2 ≠ c := by decide) :
    G.sel d K c ≤ m - 1 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS.1
  by_contra hge
  let k := if c = a then b else a
  exact G.no_replace hS (e c m) (e j1 x + e j2 y) (e_le (by omega)) (by simp [hnu])
    k (by have := G.sel_pos hS k (by grind); grind) (if j1 = a ∨ j1 = b then j2 else j1)
    (by grind) (by grind)

lemma finite_isSplit (K) : {d | G.IsSplit d K}.Finite := by
  wlog h0 : 0 ∈ K generalizing K
  · exact (this Kᶜ (by grind)).subset fun _ h => h.compl
  exact ((Set.finite_Iic _).subset (by
    rintro _ ⟨d, hd, rfl⟩; exact G.sel_coord_le hd 0 1 2 (G.n 1 + G.n 2) (G.n 0) (G.n 0) h0 (by ring) G.hpos G.hpos)).of_finite_image
      (G.sel_coord_injOn 0 h0)

def fam (K) := (G.finite_isSplit K).toFinset
@[simp] lemma mem_fam {K d} : d ∈ G.fam K ↔ G.IsSplit d K := Set.Finite.mem_toFinset _

lemma card_le_of_coord (K k b) {F}
    (hc : ∀ d ∈ F, G.IsSplit d K → G.sel d K k ≤ b)
    (hF : F ⊆ G.fam K := by rfl) (hk : k ∈ K := by decide) (a := 0)
    (hlo : ∀ d, G.IsSplit d K → a < G.sel d K k := by exact fun _ h => G.sel_pos h _) :
    #F ≤ b - a := by
  have hF' {d} (hd : d ∈ F) := G.mem_fam.1 (hF hd)
  rw [← card_image_of_injOn ((G.sel_coord_injOn k hk).mono fun _ => hF')]
  exact (card_le_card <| image_subset_iff.2 fun d hd =>
    mem_Ioc.2 ⟨hlo d (hF' hd), hc d hd (hF' hd)⟩).trans (by simp)

/-! ### Arithmetic, exceptional case, and main bound -/

lemma bound_le_two_W : 4 + #(G.fam {2, 3}) + #(G.fam {1, 3}) + #(G.fam {1, 2}) ≤ 2 * G.W := by
  have := G.hmono (by decide : (0 : Fin 4) < 1)
  have := G.hmono (by decide : (1 : Fin 4) < 2)
  have := G.hmono (by decide : (2 : Fin 4) < 3)
  let A := (G.n 1 - G.n 0) / G.g; let B := (G.n 2 - G.n 0) / G.g
  have hn1 : G.n 1 = G.n 0 + G.g * A := by simp [A, g, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; omega
  have hn2 : G.n 2 = G.n 0 + G.g * B := by
    simp [B, g, Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))]; omega
  have hn3 : G.n 3 = G.n 0 + G.g * G.W := by
    rw [W, g, Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))]; omega
  have ⟨hA, hAB, hBW⟩ : 0 < A ∧ A < B ∧ B < G.W := ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have h1le {d K} (hS : G.IsSplit d K) (h1 : 1 ∈ K := by decide) :=
    G.sel_coord_le hS 1 0 2 B (B - A) A h1 (by rw [hn1, hn2]; zify [hAB.le]; ring) (Nat.sub_pos_of_lt hAB) hA
  have h2le {d K} (hS : G.IsSplit d K) (h2 : 2 ∈ K := by decide) :=
    G.sel_coord_le hS 2 1 3 (G.W - A) (G.W - B) (B - A) h2
      (by rw [hn1, hn2, hn3]; zify [hAB.le, hBW.le, (hAB.trans hBW).le]; ring) (by omega) (by omega)
  have hE (p q) (hp : 0 < p) (hpa : p * A + q * B = q * G.W) : #(G.fam {1, 2}) ≤ p + q - 1 := by
    set F := G.fam {1, 2}; let P d := G.sel d {1, 2} 1 < p
    have := G.card_le_of_coord {1, 2} 1 _
      (fun _ hd _ => Nat.le_sub_one_of_lt (mem_filter.1 hd).2) (filter_subset P F)
    have := G.card_le_of_coord {1, 2} 2 q
      (fun d hd hS => by
        by_contra hgt; have := (mem_filter.1 hd).2
        exact G.no_replace hS (e 1 p + e 2 q) (e 0 p + e 3 q) (fun _ => by grind)
          (by simp [hn1, hn2, hn3]; linear_combination G.g * hpa) 2 (by grind) 0 (by grind))
      (filter_subset (¬ P ·) F)
    rw [← card_filter_add_card_filter_not P]; dsimp [P] at *; omega
  have := G.card_le_of_coord {2, 3}ᶜ 1 _ (fun _ _ => h1le) fun _ hd => G.mem_fam.2 (G.mem_fam.1 hd).compl
  have := G.card_le_of_coord {2, 3} 2 _ fun _ _ => h2le
  have := G.card_le_of_coord {1, 3} 1 _ fun _ _ => h1le
  have := G.card_le_of_coord {1, 3}ᶜ 2 _ (fun _ _ => h2le) fun _ hd => G.mem_fam.2 (G.mem_fam.1 hd).compl
  by_cases h : A + B = G.W
  · have := hE 1 1 Nat.one_pos (by omega)
    by_contra hc
    have ⟨hA1, hW⟩ : A = 1 ∧ G.W = B + 1 := by omega
    let v2 := e 1 1 + e 3 (B - 1)
    have hV2 : G.nu v2 = B * G.n 2 := by
      simp [v2, hn1, hn2, hn3, hA1, hW]; zify [hA1 ▸ hAB.le]; ring
    obtain ⟨D2, hS23, hzD⟩ : ∃ D, G.IsSplit D {2, 3} ∧ G.sel D {2, 3} 2 = B - 1 := by
      by_contra! h0
      have := G.card_le_of_coord {2, 3} 2 (B - 2) fun d _ hS => by
        have := h2le hS; have := h0 d hS; omega
      omega
    obtain ⟨D, hS13, hu⟩ : ∃ D, G.IsSplit D {1, 3} ∧ G.sel D {1, 3} 1 = 1 := by
      by_contra! h0
      have := G.card_le_of_coord {1, 3} 1 _ (a := 1) (fun _ _ => h1le)
        (hlo := fun d hS => by have := G.sel_pos hS 1; have := h0 d hS; omega)
      omega
    have h0 := G.sel_eq_zero hS13 0; have h2 := G.sel_eq_zero hS13 2
    have := G.card_le_of_coord {1, 3} 3 (G.sel D {1, 3} 3) fun d _ hS =>
      by_contra fun hgt =>
        G.sel_antichain hS13 hS (by rintro rfl; omega) fun j => by
          have := G.sel_pos hS 1; fin_cases j <;> grind
    have : G.sel D {1, 3} 3 ≤ B - 1 := by_contra fun hgt =>
      G.no_replace hS13 v2 (e 2 B) (fun _ => by grind) (by simp [hV2]) 3 (by grind) 2 (by grind)
    have hy := (G.sel_nu hS13.compl).trans <| (G.sel_nu hS13).symm.trans <|
      (congrArg G.nu <| funext fun _ => by grind).trans hV2
    rw [nu, Fin.sum_univ_four, G.sel_eq_zero hS13.compl 1, G.sel_eq_zero hS13.compl 3] at hy
    have := G.sel_pos hS13.compl 2
    exact G.no_replace hS23 (e 2 (B - G.sel D {1, 3}ᶜ 2)) (e 0 (G.sel D {1, 3}ᶜ 0))
      (e_le (by omega)) (by simp only [nu_single, Nat.sub_mul]; omega) 3
      (by simp [G.sel_pos hS23 3]) 0 (by simpa using G.sel_pos hS13.compl 0)
  · have := hE (G.W - B) A (by omega) (by zify [hBW.le]; ring); omega

end GenData

end

@[expose] public section

noncomputable def toricIdeal (K : Type*) [Field K] (n : Fin 4 → ℕ) :
    Ideal (MvPolynomial (Fin 4) K) :=
  RingHom.ker (MvPolynomial.aeval (fun i => (Polynomial.X : Polynomial K) ^ n i)).toRingHom

def MinimallyGenerates (n : Fin 4 → ℕ) : Prop :=
  ∀ i : Fin 4, n i ∉ AddSubmonoid.closure (n '' {j | j ≠ i})

def normalizedWidth (n : Fin 4 → ℕ) : ℕ :=
  (n 3 - n 0) / Nat.gcd (n 1 - n 0) (Nat.gcd (n 2 - n 0) (n 3 - n 0))

theorem beta1_le_two_mul_normalizedWidth (K : Type*) [Field K] (n : Fin 4 → ℕ)
    (hpos : 0 < n 0) (hmono : StrictMono n) (_hgcd : Finset.univ.gcd n = 1)
    (_hmin : MinimallyGenerates n) :
    (toricIdeal K n).spanRank ≤ (2 * normalizedWidth n : ℕ) := by
  suffices ∀ G : GenData, Submodule.spanRank (toricIdeal K G.n) ≤ (2 * G.W : ℕ) from
    this ⟨n, hpos, hmono⟩
  intro G
  let mono (z : V) : MvPolynomial (Fin 4) K := ∏ i, X i ^ z i
  let φ := aeval (R := K) fun i => (Polynomial.X : Polynomial K) ^ G.n i
  let base d := if h : ∃ z, G.nu z = d ∧ Multi z then h.choose else Classical.epsilon (G.nu · = d)
  have hφm (z) : φ (mono z) = Polynomial.X ^ G.nu z := by
    simp [φ, mono, ← pow_mul, prod_pow_eq_pow_sum, mul_comm, GenData.nu]
  let Ls := univ.filter fun M : F4 => #M = 2 ∧ 0 ∉ M
  let S := (univ.image fun i => mono (e i (G.crit i)) - mono (base (G.crit i * G.n i))) ∪
    Ls.biUnion fun L => (G.fam L).image fun d => mono (G.sel d L) - mono (G.sel d Lᶜ)
  set J := Ideal.span (SetLike.coe S)
  have hbin (d) : ∀ z z', G.nu z = d → G.nu z' = d → mono z - mono z' ∈ J :=
    Nat.strong_induction_on d fun d IH z z' hz hz' => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [show z = z' from funext fun i => by
        simp [GenData.nu] at hz hz'; have := G.n_pos i; grind]
    have hsh {i u v} (hu : G.nu u = d) (hv : G.nu v = d) (hui : 0 < u i) (hvi : 0 < v i) :
        mono u - mono v ∈ J := by
      have hu0 := e_le hui; have hv0 := e_le hvi
      have := G.nu_sub hu0; have := G.nu_sub hv0
      rw [← add_tsub_cancel_of_le hu0, ← add_tsub_cancel_of_le hv0]
      simp only [mono, Pi.add_apply, pow_add, prod_mul_distrib, ← mul_sub]
      exact J.mul_mem_left _ (IH _ (by linarith [G.n_pos i, G.nu_single i 1]) _ _ rfl (by omega))
    let Adj i j := ∃ z, G.nu z = d ∧ 0 < z i ∧ 0 < z j
    let R := Relation.ReflTransGen Adj
    have hrel {a b} (hab : R a b) :
        ∀ {u v}, G.nu u = d → G.nu v = d → 0 < u a → 0 < v b → mono u - mono v ∈ J := by
      induction hab with
      | refl => exact hsh
      | tail _ hcb ih =>
        intro u v hu hv hua hvb; obtain ⟨w, hw, hwc, hwb⟩ := hcb
        simpa using add_mem (ih hu hw hua hwc) (hsh hw hv hwb hvb)
    have hex {y} (h : G.nu y = d) : ∃ j, 0 < y j :=
      by_contra fun hc => hd.ne' (h ▸ sum_eq_zero fun j _ => by grind)
    obtain ⟨i0, hi0⟩ := hex hz; obtain ⟨j0, hj0⟩ := hex hz'
    by_cases hr : R i0 j0
    · exact hrel hr hz hz' hi0 hj0
    by_cases hiso : ∃ i, ∀ j, Adj i j → j = i
    · obtain ⟨i, hi_iso⟩ := hiso
      have htobase {x w a b} (hx : G.nu x = d) (hxa : 0 < x a) (hw : G.nu w = d) (hba : b ≠ a)
          (hwb : 0 < w b) : mono x - mono (base d) ∈ J := by
        by_cases ha : ∀ j, Adj a j → j = a
        · have hxform : x = e a (x a) := funext fun j =>
            by_contra fun h => by have := ha j ⟨x, hx, hxa, by grind⟩; grind
          have hdk : d = x a * G.n a := by simpa [hx] using congrArg G.nu hxform
          rcases lt_trichotomy (x a) (G.crit a) with hlt | heq | hgt
          · exact (Nat.find_min (G.crit_exists a) hlt ⟨w, hw.trans hdk, b, hba, hwb⟩).elim
          · rw [hxform, hdk, heq]; exact Ideal.subset_span <| by simp [S]
          · obtain ⟨y, hy, j, hja, hj⟩ := Nat.find_spec (G.crit_exists a)
            exact absurd (ha j ⟨e a (x a - G.crit a) + y, by
              simp [hy, hdk, ← Nat.add_mul]; left; exact Nat.sub_add_cancel hgt.le,
              by grind, by grind⟩) hja
        · push Not at ha; obtain ⟨c, ⟨w, hw, hwa, hwc⟩, hca⟩ := ha
          have h2 : ∃ y, G.nu y = d ∧ Multi y := ⟨w, hw, a, c, hca.symm, hwa, hwc⟩
          obtain ⟨hbnu, c1, c2, hc12, hbc1, hbc2⟩ := (dite_eq_left h2 : base d = h2.choose) ▸ h2.choose_spec
          have hni {p q y} (hy : G.nu y = d) (h1 : 0 < y p) (h2 : 0 < y q) (h : p = i) :=
            hi_iso q ⟨y, hy, h ▸ h1, h2⟩
          have := hni hw hwa hwc; have := hni hw hwc hwa
          have := hni hbnu hbc1 hbc2; have := hni hbnu hbc2 hbc1
          rcases (by grind : a = c1 ∨ a = c2 ∨ c = c1 ∨ c = c2) with rfl | rfl | rfl | rfl <;>
            first
            | exact hsh hx hbnu hxa ‹_›
            | exact hrel (.single ⟨w, hw, hwa, hwc⟩) hx hbnu hxa ‹_›
      have hij : i0 ≠ j0 := by rintro rfl; exact hr .refl
      simpa using sub_mem (htobase hz hi0 hz' hij.symm hj0) (htobase hz' hj0 hz hij hi0)
    · push Not at hiso
      obtain ⟨i1, ⟨u, hu, hui0, hui1⟩, hi10⟩ := hiso i0
      obtain ⟨j1, ⟨v, hv, hvj0, hvj1⟩, hj10⟩ := hiso j0
      let K : F4 := {i0, i1}; let L : F4 := {j0, j1}
      have hKrel : ∀ a ∈ K, R i0 a := by simp [K]; exact ⟨.refl, .single ⟨u, hu, hui0, hui1⟩⟩
      have hLrel : ∀ c ∈ L, R c j0 := by simp [L]; exact ⟨.refl, .single ⟨v, hv, hvj1, hvj0⟩⟩
      have hLc : L = Kᶜ := eq_of_subset_of_card_le
        (fun _ h2 => mem_compl.2 fun h1 => hr <| (hKrel _ h1).trans (hLrel _ h2))
        (by simp [card_compl, K, L, hi10.symm, hj10.symm])
      have hsp : G.IsSplit d K := ⟨card_pair hi10.symm, ⟨u, hu, fun a ha => by grind⟩,
        ⟨v, hv, by simp [← mem_compl, ← hLc, L, hvj0, hvj1]⟩,
        fun b hb a ha c hc => by_contra fun h =>
          hr <| ((hKrel a ha).tail ⟨b, hb, by grind, by grind⟩).trans <|
            hLrel c (hLc ▸ mem_compl.2 hc)⟩
      have hgen {M} (hM : G.IsSplit d M) : mono (G.sel d M) - mono (G.sel d Mᶜ) ∈ J := by
        wlog h0 : 0 ∉ M generalizing M
        · simpa [neg_sub] using neg_mem (this hM.compl (by grind))
        exact Ideal.subset_span <| by simp [S, Ls]; right; exact ⟨M, ⟨hM.1, h0⟩, d, hM, rfl⟩
      simpa using add_mem
        (add_mem (hsh hz (G.sel_nu hsp) hi0 (G.sel_pos hsp i0 (by grind))) (hgen hsp))
        (hsh (G.sel_nu hsp.compl) hz' (G.sel_pos hsp.compl j0 (hLc ▸ by grind)) hj0)
  rw [show toricIdeal K G.n = J by
    refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · intro f hf
      let deg (s : Fin 4 →₀ ℕ) := G.nu s
      rw [show f = ∑ s ∈ f.support, C (f.coeff s) * mono s by
        simpa [mono, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _] using f.as_sum] at hf ⊢
      rw [← sum_fiberwise_of_maps_to (g := deg) (t := f.support.image deg) fun _ => mem_image_of_mem _]
      refine J.sum_mem fun d hd => ?_
      obtain ⟨s₀, -, hds₀⟩ := mem_image.1 hd
      set T := f.support.filter (deg · = d)
      simpa [mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum,
        show ∑ s ∈ T, f.coeff s = 0 by
          simpa [T, sum_filter, deg, φ, hφm, Polynomial.algebraMap_eq,
            Polynomial.coeff_C_mul_X_pow, eq_comm] using
            congrArg (Polynomial.coeff · d) hf] using
        J.sum_mem fun s (hs : s ∈ T) => J.mul_mem_left (C (f.coeff s))
          (hbin d s s₀ (mem_filter.1 hs).2 hds₀)
    · rintro _ hp; simp [S] at hp
      rcases hp with ⟨i, rfl⟩ | ⟨L, -, d, hd, rfl⟩ <;>
        (show φ _ = 0; simp [hφm, sub_eq_zero]; congr 1)
      · symm; dsimp [base]; split_ifs with h1
        exacts [h1.choose_spec.1, Classical.epsilon_spec (p := (G.nu · = _)) ⟨_, G.nu_single i _⟩]
      · exact (G.sel_nu hd).trans (G.sel_nu hd.compl).symm]
  dsimp [J]
  refine (Submodule.spanRank_span_le_card _).trans <| Cardinal.mk_coe_finset.trans_le <| Nat.cast_le.2 ?_
  refine (card_union_le _ _).trans <| (Nat.add_le_add (card_image_le.trans_eq (Fintype.card_fin 4))
    (card_biUnion_le.trans <| sum_le_sum fun _ _ => card_image_le)).trans ?_
  simp (disch := decide) [show Ls = {{2, 3}, {1, 3}, {1, 2}} by decide]
  have := G.bound_le_two_W; omega

theorem beta1_le_two_mul_width (K : Type*) [Field K] (n : Fin 4 → ℕ)
    (hpos : 0 < n 0) (hmono : StrictMono n) (hgcd : Finset.univ.gcd n = 1)
    (hmin : MinimallyGenerates n) :
    (toricIdeal K n).spanRank ≤ (2 * (n 3 - n 0) : ℕ) :=
  (beta1_le_two_mul_normalizedWidth K n hpos hmono hgcd hmin).trans
    (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.div_le_self _ _))

end

end SemigroupBetti
