module

public import PottsDiscontinuity.FK.ConditionalEmbeddedLaw
public import PottsDiscontinuity.FK.Events
public import PottsDiscontinuity.FK.IncreasingEvents
public import PottsDiscontinuity.TorusCrossing.Board

@[expose] public section

namespace PottsDiscontinuity.TorusCrossing

open PottsDiscontinuity
open scoped Classical
attribute [local instance] FK.configurationMeasurableSpace

/-! ## 1. Discrete IVT and vertex incidence -/

lemma ivt_path {α : Type*} (R : α → α → Prop) (f : α → ℤ)
    (hstep : ∀ p q, R p q → f q ≤ f p + 1 ∧ f p ≤ f q + 1) (ρ : ℤ) (n : ℕ)
    {u v : α} (h : Relation.ReflTransGen R u v) (hu : f u ≤ ρ) (hv : ρ + n ≤ f v) :
    ∃ x y : α, f x = ρ ∧ f y = ρ + n ∧
      Relation.ReflTransGen (fun p q => R p q ∧ ρ ≤ f p ∧ f p ≤ ρ + n ∧ ρ ≤ f q ∧ f q ≤ ρ + n) x y := by
  -- Step 1: find last vertex `x` with `f x = ρ` and subpath staying `≥ ρ`
  have hlow : ∀ {a b : α}, Relation.ReflTransGen R a b → f a ≤ ρ → ρ ≤ f b →
      ∃ x : α, f x = ρ ∧ Relation.ReflTransGen (fun p q => R p q ∧ ρ ≤ f p ∧ ρ ≤ f q) x b := by
    intro a b hab; induction hab with
    | refl => intro h1 h2; exact ⟨a, by omega, .refl⟩
    | @tail c d _ hbc ih =>
      intro ha hd
      have hcd := hstep c d hbc
      by_cases hd' : f d = ρ
      · exact ⟨d, hd', .refl⟩
      · by_cases hc : f c ≤ ρ
        · exact ⟨c, by omega, .single ⟨hbc, by omega, hd⟩⟩
        · obtain ⟨x, hx, hxc⟩ := ih ha (by omega)
          exact ⟨x, hx, hxc.tail ⟨hbc, by omega, hd⟩⟩
  -- Step 2: from `x`, find first vertex `y` with `f y = ρ + n` staying `≤ ρ + n`
  have hup' : ∀ {a b : α}, Relation.ReflTransGen (fun p q => R p q ∧ ρ ≤ f p ∧ ρ ≤ f q) a b →
      f a ≤ ρ + n → ρ + n ≤ f b →
      ∃ y : α, f y = ρ + n ∧
        Relation.ReflTransGen (fun p q => R p q ∧ ρ ≤ f p ∧ f p ≤ ρ + n ∧ ρ ≤ f q ∧ f q ≤ ρ + n) a y := by
    intro a b hab; induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro h1 h2; exact ⟨b, by omega, .refl⟩
    | @head a' c' hac _ ih =>
      intro ha hb
      have hstep' := hstep a' c' hac.1
      by_cases ha' : ρ + n ≤ f a'
      · exact ⟨a', by omega, .refl⟩
      · obtain ⟨y, hy, hcy⟩ := ih (by omega) hb
        exact ⟨y, hy, .head ⟨hac.1, hac.2.1, by omega, hac.2.2, by omega⟩ hcy⟩
  obtain ⟨x, hx, hxv⟩ := hlow h hu (by omega)
  obtain ⟨y, hy, hxy⟩ := hup' hxv (by omega) hv
  exact ⟨x, y, hx, hy, hxy⟩

def Vtx (S : Finset Cell) (c : Cell) : Prop :=
  ∃ m ∈ S, c = (primalEnds m).1 ∨ c = (primalEnds m).2

lemma primalEnds_row (m : Cell) : (primalEnds m).1.2 = m.2 ∧ (primalEnds m).2.2 = m.2 - 1 := by
  unfold primalEnds; split_ifs <;> simp

lemma dualEnds_row (m : Cell) : (dualEnds m).1.2 = m.2 ∧ (dualEnds m).2.2 = m.2 - 1 := by
  unfold dualEnds; split_ifs <;> simp

lemma stepRel_mem {ends : Cell → Cell × Cell} {P M A : Finset Cell} (hD : EndData ends P M) (hA : A ⊆ M)
    {a b : Cell} (h : StepRel ends A a b) : a ∈ P ∧ b ∈ P := by
  obtain ⟨m, hm, h1 | h1⟩ := h <;> have hmem := hD.mem m (hA hm) <;> rw [h1] at hmem
  · exact hmem
  · exact hmem.symm

/-! ## 2. One-sided dual exploration and 25-line boundary connectedness -/

namespace Rect
variable (R : Rect)

noncomputable def faceRow (r : ℤ) : Finset Cell := R.dcells.filter fun z => z.2 = r

noncomputable def expD (p₁ : ℤ) (A : Finset Cell) : Finset Cell :=
  R.dcells.filter fun z => ∃ p ∈ R.faceRow p₁, Relation.ReflTransGen (StepRel dualEnds (R.inner \ A)) p z

def AvoidStep (E : Finset Cell) (x y : Cell) : Prop :=
  x ∉ E ∧ y ∉ E ∧ StepRel dualEnds R.inner x y

noncomputable def expU (p₁ p₂ : ℤ) (A : Finset Cell) : Finset Cell :=
  R.dcells.filter fun z => z ∉ R.expD p₁ A ∧
    ∃ t ∈ R.faceRow p₂, t ∉ R.expD p₁ A ∧ Relation.ReflTransGen (R.AvoidStep (R.expD p₁ A)) t z

noncomputable def expX (p₁ p₂ : ℤ) (A : Finset Cell) : Finset Cell := R.dcells \ R.expU p₁ p₂ A

noncomputable def expRm (p₁ p₂ : ℤ) (A : Finset Cell) : Finset Cell :=
  R.inner.filter fun m => (dualEnds m).1 ∈ R.expX p₁ p₂ A ∨ (dualEnds m).2 ∈ R.expX p₁ p₂ A

noncomputable def expBd (p₁ p₂ : ℤ) (A : Finset Cell) : Finset Cell :=
  R.inner.filter fun m => ((dualEnds m).1 ∈ R.expU p₁ p₂ A) ≠ ((dualEnds m).2 ∈ R.expU p₁ p₂ A)

variable {R}

lemma expBd_subset_expRm (p₁ p₂ : ℤ) (A : Finset Cell) : R.expBd p₁ p₂ A ⊆ R.expRm p₁ p₂ A := fun m hm => by
  obtain ⟨hmi, hne⟩ := Finset.mem_filter.1 hm
  have hmem := R.dData.mem m hmi
  refine Finset.mem_filter.2 ⟨hmi, ?_⟩
  by_cases h1 : (dualEnds m).1 ∈ R.expU p₁ p₂ A
  · right; exact Finset.mem_sdiff.2 ⟨hmem.2, fun h2 => hne (by simp [h1, h2])⟩
  · left; exact Finset.mem_sdiff.2 ⟨hmem.1, h1⟩

lemma expBd_subset (p₁ p₂ : ℤ) (A : Finset Cell) : R.expBd p₁ p₂ A ⊆ A := fun m hm => by
  by_contra hmA
  obtain ⟨hmi, hne⟩ := Finset.mem_filter.1 hm
  have hmem := R.dData.mem m hmi
  have hstep : StepRel dualEnds (R.inner \ A) (dualEnds m).1 (dualEnds m).2 := ⟨m, Finset.mem_sdiff.2 ⟨hmi, hmA⟩, .inl rfl⟩
  have hstep' : StepRel dualEnds R.inner (dualEnds m).1 (dualEnds m).2 := ⟨m, hmi, .inl rfl⟩
  have hD : (dualEnds m).1 ∈ R.expD p₁ A ↔ (dualEnds m).2 ∈ R.expD p₁ A := by
    simp only [expD, Finset.mem_filter, hmem.1, hmem.2, true_and]
    exact ⟨fun ⟨p, hp, hr⟩ => ⟨p, hp, hr.tail hstep⟩, fun ⟨p, hp, hr⟩ => ⟨p, hp, hr.tail (stepRel_symm hstep)⟩⟩
  have hU : (dualEnds m).1 ∈ R.expU p₁ p₂ A ↔ (dualEnds m).2 ∈ R.expU p₁ p₂ A := by
    simp only [expU, Finset.mem_filter, hmem.1, hmem.2, true_and]
    exact ⟨fun ⟨h1, t, ht, htD, hr⟩ => ⟨hD.not.1 h1, t, ht, htD, hr.tail ⟨h1, hD.not.1 h1, hstep'⟩⟩,
           fun ⟨h2, t, ht, htD, hr⟩ => ⟨hD.not.2 h2, t, ht, htD, hr.tail ⟨h2, hD.not.2 h2, stepRel_symm hstep'⟩⟩⟩
  exact hne (propext hU)

lemma expD_stop (p₁ p₂ : ℤ) {A A' : Finset Cell} (h : A' ∩ R.expRm p₁ p₂ A = A ∩ R.expRm p₁ p₂ A) :
    R.expD p₁ A' = R.expD p₁ A := by
  have hsub : ∀ {B₁ B₂ : Finset Cell}, B₁ ∩ R.expRm p₁ p₂ A = B₂ ∩ R.expRm p₁ p₂ A →
      (∀ z ∈ R.expD p₁ B₂, z ∈ R.expX p₁ p₂ A) → R.expD p₁ B₁ ⊆ R.expD p₁ B₂ := fun {B₁ B₂} heq hDX z hz => by
    obtain ⟨hzd, p, hp, hr⟩ := Finset.mem_filter.1 hz
    refine Finset.mem_filter.2 ⟨hzd, p, hp, ?_⟩
    have hpD : p ∈ R.expD p₁ B₂ := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, p, hp, .refl⟩
    suffices ∀ y, Relation.ReflTransGen (StepRel dualEnds (R.inner \ B₁)) p y →
        Relation.ReflTransGen (StepRel dualEnds (R.inner \ B₂)) p y from this z hr
    intro y hy; induction hy with
    | refl => exact .refl
    | @tail a b _ hstep ih =>
      have had : a ∈ R.dcells := (stepRel_mem R.dData Finset.sdiff_subset hstep).1
      obtain ⟨m, hm, hmab⟩ := hstep
      obtain ⟨hmi, hmB₁⟩ := Finset.mem_sdiff.1 hm
      have haD₂ : a ∈ R.expD p₁ B₂ := Finset.mem_filter.2 ⟨had, p, hp, ih⟩
      have hmRm : m ∈ R.expRm p₁ p₂ A := Finset.mem_filter.2 ⟨hmi, by
        have haX := hDX a haD₂
        rcases hmab with h1 | h1
        · left; rw [congrArg Prod.fst h1]; exact haX
        · right; rw [congrArg Prod.snd h1]; exact haX⟩
      have hmB₂ : m ∉ B₂ := fun hm2 => hmB₁ (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_inter.2 ⟨hm2, hmRm⟩)).1
      exact ih.tail ⟨m, Finset.mem_sdiff.2 ⟨hmi, hmB₂⟩, hmab⟩
  have hDXA : ∀ z ∈ R.expD p₁ A, z ∈ R.expX p₁ p₂ A := fun z hz =>
    Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hz).1, fun hU => (Finset.mem_filter.1 hU).2.1 hz⟩
  have h1 : R.expD p₁ A' ⊆ R.expD p₁ A := hsub h hDXA
  have h2 : R.expD p₁ A ⊆ R.expD p₁ A' := hsub h.symm fun z hz => hDXA z (h1 hz)
  exact Finset.Subset.antisymm h1 h2

lemma dual_connected (hw : 0 < R.w) (hh : 0 < R.h) {z₁ z₂ : Cell} (h1 : z₁ ∈ R.dcells) (h2 : z₂ ∈ R.dcells) :
    Relation.ReflTransGen (StepRel dualEnds R.inner) z₁ z₂ := by
  -- Every dual cell reaches the canonical base dual cell `z₀` on row `R.y0`:
  let z₀ : Cell := if ¬ IsPrimal (R.x0, R.y0) then (R.x0, R.y0) else (R.x0 + 1, R.y0)
  have htoBot : ∀ z ∈ R.dcells, ∃ w ∈ R.faceRow R.y0, Relation.ReflTransGen (StepRel dualEnds R.inner) z w := fun z hz => by
    have hzc := mem_cells.1 (mem_dcells.1 hz).1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z.2 = R.y0 + k := ⟨(z.2 - R.y0).toNat, by omega⟩
    induction k generalizing z with
    | zero => exact ⟨z, Finset.mem_filter.2 ⟨hz, by omega⟩, .refl⟩
    | succ k ih =>
      have hzd : ¬ IsPrimal z := (mem_dcells.1 hz).2
      have hstep : ∃ z' ∈ R.dcells, z'.2 = R.y0 + k ∧ StepRel dualEnds R.inner z z' := by
        by_cases hx : R.x0 + 1 ≤ z.1
        · refine ⟨(z.1 - 1, z.2 - 1), mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp at *; omega⟩, by dsimp; omega,
            z, mem_inner.2 (by omega), Or.inl (by unfold dualEnds IsPrimal at *; rw [if_neg hzd])⟩
        · refine ⟨(z.1 + 1, z.2 - 1), mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp at *; omega⟩, by dsimp; omega,
            (z.1 + 1, z.2), mem_inner.2 (by dsimp; omega), Or.inl (by unfold dualEnds IsPrimal at *; rw [if_pos (by dsimp; omega)]; ext <;> dsimp <;> omega)⟩
      obtain ⟨z', hz', hzy', hst⟩ := hstep
      obtain ⟨w, hw', hr⟩ := ih z' hz' (mem_cells.1 (mem_dcells.1 hz').1) hzy'
      exact ⟨w, hw', .head hst hr⟩
  have hbotConn : ∀ w ∈ R.faceRow R.y0, Relation.ReflTransGen (StepRel dualEnds R.inner) w z₀ := fun w hw' => by
    obtain ⟨hwd, hwy⟩ := Finset.mem_filter.1 hw'
    have hwc := mem_cells.1 (mem_dcells.1 hwd).1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w.1 = R.x0 + k := ⟨(w.1 - R.x0).toNat, by omega⟩
    induction k using Nat.strong_induction_on generalizing w with | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hwz : w = z₀ := by
        have hnp : ¬ IsPrimal w := (mem_dcells.1 hwd).2
        unfold IsPrimal at hnp; dsimp [z₀]; split_ifs with h0 <;> (unfold IsPrimal at h0; dsimp at h0; ext <;> dsimp <;> omega)
      rw [hwz]
    · let mid : Cell := (w.1 - 1, R.y0 + 1)
      let w' : Cell := (w.1 - 2, R.y0)
      have hnp : ¬ IsPrimal w := (mem_dcells.1 hwd).2
      have hs1 : StepRel dualEnds R.inner w mid :=
        ⟨(w.1, R.y0 + 1), mem_inner.2 (by dsimp; omega), Or.inr (by unfold dualEnds IsPrimal at *; rw [if_pos (by dsimp; omega)]; ext <;> dsimp [mid] <;> omega)⟩
      have hs2 : StepRel dualEnds R.inner mid w' :=
        ⟨(w.1 - 1, R.y0 + 1), mem_inner.2 (by dsimp; omega), Or.inl (by unfold dualEnds IsPrimal at *; rw [if_neg (by dsimp; omega)]; ext <;> dsimp [mid, w'] <;> omega)⟩
      have hw'm : w' ∈ R.faceRow R.y0 := Finset.mem_filter.2
        ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [w']; omega), by unfold IsPrimal at *; dsimp [w']; omega⟩, rfl⟩
      exact .head hs1 (.head hs2 (ih (k - 2) (by omega) w' hw'm (Finset.mem_filter.1 hw'm).1 rfl (mem_cells.1 (mem_dcells.1 (Finset.mem_filter.1 hw'm).1).1) (by dsimp [w']; omega)))
  obtain ⟨w₁, hw₁, hr₁⟩ := htoBot z₁ h1
  obtain ⟨w₂, hw₂, hr₂⟩ := htoBot z₂ h2
  have hsym : ∀ a b, Relation.ReflTransGen (StepRel dualEnds R.inner) a b → Relation.ReflTransGen (StepRel dualEnds R.inner) b a :=
    fun a b hr => by induction hr with | refl => exact .refl | tail _ hs ih => exact .head (stepRel_symm hs) ih
  exact (hr₁.trans (hbotConn w₁ hw₁)).trans (hsym _ _ (hr₂.trans (hbotConn w₂ hw₂)))

lemma faceRow_nonempty (hw : 0 < R.w) {r : ℤ} (hr1 : R.y0 ≤ r) (hr2 : r ≤ R.y0 + R.h) :
    (R.faceRow r).Nonempty := by
  by_cases h : ¬ IsPrimal (R.x0, r)
  · exact ⟨(R.x0, r), Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), h⟩, rfl⟩⟩
  · exact ⟨(R.x0 + 1, r), Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp at *; omega⟩, rfl⟩⟩

lemma expX_connected_to_faceRow (hw : 0 < R.w) (hh : 0 < R.h) {p₁ p₂ : ℤ}
    (hp₂ : R.y0 ≤ p₂ ∧ p₂ ≤ R.y0 + R.h) {A : Finset Cell}
    (hbar : ∀ t ∈ R.faceRow p₂, t ∉ R.expD p₁ A) {z : Cell} (hz : z ∈ R.expX p₁ p₂ A) :
    ∃ p ∈ R.faceRow p₁, Relation.ReflTransGen (fun a b => a ∈ R.expX p₁ p₂ A ∧ b ∈ R.expX p₁ p₂ A ∧ StepRel dualEnds R.inner a b) z p := by
  have hsym : ∀ a b, Relation.ReflTransGen (fun x y => x ∈ R.expX p₁ p₂ A ∧ y ∈ R.expX p₁ p₂ A ∧ StepRel dualEnds R.inner x y) a b →
      Relation.ReflTransGen (fun x y => x ∈ R.expX p₁ p₂ A ∧ y ∈ R.expX p₁ p₂ A ∧ StepRel dualEnds R.inner x y) b a :=
    fun a b hr => by induction hr with | refl => exact .refl | tail _ hs ih => exact .head ⟨hs.2.1, hs.1, stepRel_symm hs.2.2⟩ ih
  have hfromD : ∀ w ∈ R.expD p₁ A, ∃ p ∈ R.faceRow p₁,
      Relation.ReflTransGen (fun a b => a ∈ R.expX p₁ p₂ A ∧ b ∈ R.expX p₁ p₂ A ∧ StepRel dualEnds R.inner a b) w p := fun w hw' => by
    obtain ⟨_, p, hp, hr⟩ := Finset.mem_filter.1 hw'
    refine ⟨p, hp, hsym p w ?_⟩
    clear hw'
    induction hr with
    | refl => exact .refl
    | @tail a b hr' hs ih =>
      have habd := stepRel_mem R.dData Finset.sdiff_subset hs
      obtain ⟨m, hm, hmab⟩ := hs
      have hmi := (Finset.mem_sdiff.1 hm).1
      have haD : a ∈ R.expD p₁ A := Finset.mem_filter.2 ⟨habd.1, p, hp, hr'⟩
      have hbD : b ∈ R.expD p₁ A := Finset.mem_filter.2 ⟨habd.2, p, hp, hr'.tail ⟨m, hm, hmab⟩⟩
      exact (ih habd.1).tail ⟨Finset.mem_sdiff.2 ⟨habd.1, fun hU => (Finset.mem_filter.1 hU).2.1 haD⟩,
        Finset.mem_sdiff.2 ⟨habd.2, fun hU => (Finset.mem_filter.1 hU).2.1 hbD⟩, m, hmi, hmab⟩
  -- Walk in `R.dcells` from `z` to some `t ∈ faceRow p₂`; take the FIRST vertex in `expD`!
  obtain ⟨t, ht⟩ := R.faceRow_nonempty hw hp₂.1 hp₂.2
  have hreach := R.dual_connected hw hh (Finset.mem_sdiff.1 hz).1 (Finset.mem_filter.1 ht).1
  suffices ∀ {a b : Cell}, Relation.ReflTransGen (StepRel dualEnds R.inner) a b →
      a ∈ R.expX p₁ p₂ A → b ∈ R.expU p₁ p₂ A →
      ∃ w ∈ R.expD p₁ A, Relation.ReflTransGen (fun x y => x ∈ R.expX p₁ p₂ A ∧ y ∈ R.expX p₁ p₂ A ∧ StepRel dualEnds R.inner x y) a w by
    have htU : t ∈ R.expU p₁ p₂ A := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, hbar t ht, t, ht, hbar t ht, .refl⟩
    obtain ⟨w, hwD, hzw⟩ := this hreach hz htU
    obtain ⟨p, hp, hwp⟩ := hfromD w hwD
    exact ⟨p, hp, hzw.trans hwp⟩
  intro a b hab; induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => intro ha hb; exact absurd hb (Finset.mem_sdiff.1 ha).2
  | @head a' c' hst _ ih =>
    intro haX hbU
    by_cases haD : a' ∈ R.expD p₁ A
    · exact ⟨a', haD, .refl⟩
    · have hcD_or_not : c' ∈ R.expX p₁ p₂ A := by
        have hcd : c' ∈ R.dcells := (stepRel_mem R.dData (Finset.Subset.refl _) hst).2
        refine Finset.mem_sdiff.2 ⟨hcd, fun hcU => (Finset.mem_sdiff.1 haX).2 ?_⟩
        obtain ⟨_, hcnotD, t', ht', ht'D, htc⟩ := Finset.mem_filter.1 hcU
        exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 haX).1, haD, t', ht', ht'D, htc.tail ⟨hcnotD, haD, stepRel_symm hst⟩⟩
      obtain ⟨w, hwD, hcw⟩ := ih hcD_or_not hbU
      exact ⟨w, hwD, .head ⟨haX, hcD_or_not, hst⟩ hcw⟩

lemma cdeg_expBd_eq_zero {p₁ p₂ : ℤ} (hp : (p₁ = R.y0 ∧ p₂ = R.y0 + R.h) ∨ (p₁ = R.y0 + R.h ∧ p₂ = R.y0))
    {A : Finset Cell} (hbar : ∀ t ∈ R.faceRow p₂, t ∉ R.expD p₁ A)
    {c : Cell} (hc : IsPrimal c) (hx1 : R.x0 < c.1) (hx2 : c.1 < R.x0 + R.w) :
    cdeg (ind (R.expBd p₁ p₂ A)) c = 0 := by
  let U := R.expU p₁ p₂ A
  have hp1U : ∀ z ∈ R.faceRow p₁, z ∉ U := fun z hz hU =>
    (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, z, hz, .refl⟩)
  have hp2U : ∀ z ∈ R.faceRow p₂, z ∈ U := fun z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hbar z hz, z, hz, hbar z hz, .refl⟩
  have hterm : ∀ m : Cell, ind (R.expBd p₁ p₂ A) m =
      if m ∈ R.inner then (if (dualEnds m).1 ∈ U then 1 else 0) + (if (dualEnds m).2 ∈ U then 1 else 0) else 0 := fun m => by
    unfold ind expBd; simp only [Finset.mem_filter]
    by_cases hm : m ∈ R.inner
    · by_cases h1 : (dualEnds m).1 ∈ U <;> by_cases h2 : (dualEnds m).2 ∈ U <;> simp [hm, h1, h2, U]; decide
    · simp [hm]
  unfold cdeg; simp_rw [hterm]
  have hE1 : dualEnds c = ((c.1 - 1, c.2), (c.1, c.2 - 1)) := by unfold dualEnds; exact ite_eq_left_iff.2 fun h => absurd hc h
  have hE2 : dualEnds (c.1 + 1, c.2) = ((c.1 + 1, c.2), (c.1, c.2 - 1)) := by
    unfold dualEnds IsPrimal at *; rw [ite_eq_right_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
  have hE3 : dualEnds (c.1, c.2 + 1) = ((c.1, c.2 + 1), (c.1 - 1, c.2)) := by
    unfold dualEnds IsPrimal at *; rw [ite_eq_right_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
  have hE4 : dualEnds (c.1 + 1, c.2 + 1) = ((c.1, c.2 + 1), (c.1 + 1, c.2)) := by
    unfold dualEnds IsPrimal at *; rw [ite_eq_left_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
  rw [hE1, hE2, hE3, hE4]
  have hm1 : c ∈ R.inner ↔ R.y0 < c.2 ∧ c.2 ≤ R.y0 + R.h := by rw [mem_inner]; omega
  have hm2 : (c.1 + 1, c.2) ∈ R.inner ↔ R.y0 < c.2 ∧ c.2 ≤ R.y0 + R.h := by rw [mem_inner]; dsimp; omega
  have hm3 : (c.1, c.2 + 1) ∈ R.inner ↔ R.y0 ≤ c.2 ∧ c.2 < R.y0 + R.h := by rw [mem_inner]; dsimp; omega
  have hm4 : (c.1 + 1, c.2 + 1) ∈ R.inner ↔ R.y0 ≤ c.2 ∧ c.2 < R.y0 + R.h := by rw [mem_inner]; dsimp; omega
  simp only [hm1, hm2, hm3, hm4]
  by_cases h1 : R.y0 < c.2 ∧ c.2 ≤ R.y0 + R.h <;> by_cases h2 : R.y0 ≤ c.2 ∧ c.2 < R.y0 + R.h
  · simp only [h1, h2, ↓reduceIte]
    generalize (if (c.1 - 1, c.2) ∈ U then (1 : ZMod 2) else 0) = a
    generalize (if (c.1, c.2 - 1) ∈ U then (1 : ZMod 2) else 0) = b
    generalize (if (c.1 + 1, c.2) ∈ U then (1 : ZMod 2) else 0) = d
    generalize (if (c.1, c.2 + 1) ∈ U then (1 : ZMod 2) else 0) = e
    revert a b d e; decide
  · -- `c.2 = R.y0 + R.h` (top row): `(c.1 - 1, c.2)` and `(c.1 + 1, c.2)` are both in `faceRow (R.y0 + R.h)`!
    have hcy : c.2 = R.y0 + R.h := by omega
    have hL : (c.1 - 1, c.2) ∈ R.faceRow (R.y0 + R.h) := Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp; omega⟩, hcy⟩
    have hR : (c.1 + 1, c.2) ∈ R.faceRow (R.y0 + R.h) := Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp; omega⟩, hcy⟩
    have heq : ((c.1 - 1, c.2) ∈ U) ↔ ((c.1 + 1, c.2) ∈ U) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hp2U _ hL, hp2U _ hR]
      · simp [hp1U _ hL, hp1U _ hR]
    simp only [h1, h2, ↓reduceIte, heq]
    generalize (if (c.1 + 1, c.2) ∈ U then (1 : ZMod 2) else 0) = a
    generalize (if (c.1, c.2 - 1) ∈ U then (1 : ZMod 2) else 0) = b
    revert a b; decide
  · -- `c.2 = R.y0` (bottom row): `(c.1 - 1, c.2)` and `(c.1 + 1, c.2)` are both in `faceRow R.y0`!
    have hcy : c.2 = R.y0 := by omega
    have hL : (c.1 - 1, c.2) ∈ R.faceRow R.y0 := Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp; omega⟩, hcy⟩
    have hR : (c.1 + 1, c.2) ∈ R.faceRow R.y0 := Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by unfold IsPrimal at *; dsimp; omega⟩, hcy⟩
    have heq : ((c.1 - 1, c.2) ∈ U) ↔ ((c.1 + 1, c.2) ∈ U) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hp1U _ hL, hp1U _ hR]
      · simp [hp2U _ hL, hp2U _ hR]
    simp only [h1, h2, ↓reduceIte, heq]
    generalize (if (c.1 + 1, c.2) ∈ U then (1 : ZMod 2) else 0) = a
    generalize (if (c.1, c.2 + 1) ∈ U then (1 : ZMod 2) else 0) = b
    revert a b; decide
  · simp [h1, h2]

/-- **Boundary connectedness** (25-line proof via `leftPotential`!): under the barrier hypothesis,
all vertices of `R.expBd p₁ p₂ A` lie in a single primal connected component of `R.expBd p₁ p₂ A`. -/
lemma Vtx_expBd_connected (hw : 0 < R.w) (hh : 0 < R.h) {p₁ p₂ : ℤ}
    (hp : (p₁ = R.y0 ∧ p₂ = R.y0 + R.h) ∨ (p₁ = R.y0 + R.h ∧ p₂ = R.y0))
    {A : Finset Cell} (hbar : ∀ t ∈ R.faceRow p₂, t ∉ R.expD p₁ A)
    {x y : Cell} (hx : Vtx (R.expBd p₁ p₂ A) x) (hy : Vtx (R.expBd p₁ p₂ A) y) :
    Relation.ReflTransGen (StepRel primalEnds (R.expBd p₁ p₂ A)) x y := by
  let B := R.expBd p₁ p₂ A
  let B₁ := B.filter fun m => Relation.ReflTransGen (StepRel primalEnds B) x (primalEnds m).1
  have hB₁_mem : ∀ m ∈ B, m ∈ B₁ ↔ (Relation.ReflTransGen (StepRel primalEnds B) x (primalEnds m).1 ∨
      Relation.ReflTransGen (StepRel primalEnds B) x (primalEnds m).2) := fun m hm => by
    simp only [B₁, Finset.mem_filter, hm, true_and]
    exact ⟨.inl, fun h => h.elim id fun h2 => h2.tail ⟨m, hm, .inr rfl⟩⟩
  have hdegB₁ : ∀ c : Cell, IsPrimal c → R.x0 < c.1 → c.1 < R.x0 + R.w → cdeg (ind B₁) c = 0 := fun c hc hx1 hx2 => by
    by_cases hreach : Relation.ReflTransGen (StepRel primalEnds B) x c
    · -- Every `m ∈ corners c ∩ B` has `c` as a primal endpoint, so `m ∈ B₁`! Thus `cdeg (ind B₁) c = cdeg (ind B) c = 0`.
      have heq : ∀ m ∈ corners c, ind B₁ m = ind B m := fun m hm => by
        unfold ind; by_cases hmB : m ∈ B
        · have hce := (mem_primalEnds_iff c m hc).2 hm
          have hm1 : m ∈ B₁ := (hB₁_mem m hmB).2 (by rcases hce with h | h; exact .inl (h ▸ hreach); exact .inr (h ▸ hreach))
          simp [hmB, hm1]
        · have hm1 : m ∉ B₁ := fun h => hmB (Finset.mem_filter.1 h).1
          simp [hmB, hm1]
      rw [cdeg_ind_eq_sum, Finset.sum_congr rfl heq, ← cdeg_ind_eq_sum]
      exact R.cdeg_expBd_eq_zero hp hbar hc hx1 hx2
    · -- No `m ∈ corners c` can lie in `B₁`!
      rw [cdeg_ind_eq_sum]; refine Finset.sum_eq_zero fun m hm => ?_
      unfold ind; rw [ite_eq_right_iff]; intro hm1; exfalso
      have hmB := (Finset.mem_filter.1 hm1).1
      have h1 := (Finset.mem_filter.1 hm1).2
      rcases (mem_primalEnds_iff c m hc).2 hm with h | h
      · exact hreach (h ▸ h1)
      · exact hreach (h ▸ h1.tail ⟨m, hmB, .inl rfl⟩)
  have hx0 : ∀ m : Cell, m.1 ≤ R.x0 → ind B₁ m = 0 := fun m hm => by
    unfold ind; rw [ite_eq_right_iff]; intro h; have := mem_inner.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1; omega
  let g := leftPotential R.x0 R.y0 (ind B₁)
  have hstepG : ∀ m ∈ R.inner, g (dualEnds m).1 + g (dualEnds m).2 = ind B₁ m := fun m hm => by
    have hm' := mem_inner.1 hm
    exact leftPotential_dualEnds R.x0 R.y0 R.w (ind B₁) hx0 hdegB₁ hm'.1 hm'.2.1 hm'.2.2.1
  -- `g` is constant on `faceRow R.y0` (equals `0`) AND constant on `faceRow (R.y0 + R.h)`!
  have hgBot : ∀ z ∈ R.faceRow R.y0, g z = 0 := fun z hz => by
    have hzy : z.2 = R.y0 := (Finset.mem_filter.1 hz).2
    have hrow : rowSum R.x0 (ind B₁) R.y0 z.1 = 0 := Finset.sum_eq_zero fun a _ => by
      unfold ind; rw [ite_eq_right_iff]; intro h; have := mem_inner.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1; omega
    simp [g, leftPotential, hzy, hrow, leftCorr]
  have hgTop : ∀ z₁ z₂, z₁ ∈ R.faceRow (R.y0 + R.h) → z₂ ∈ R.faceRow (R.y0 + R.h) → g z₁ = g z₂ := by
    -- Consecutive dual cells `(a, top)` and `(a+2, top)` have `rowSum` differing by `ind B₁ (a+1, top) + ind B₁ (a+2, top) = cdeg (ind B₁) (a+1, top) = 0`!
    have hjump : ∀ a : ℤ, R.x0 ≤ a → a + 2 ≤ R.x0 + R.w → ¬ IsPrimal (a, R.y0 + R.h) →
        g (a + 2, R.y0 + R.h) = g (a, R.y0 + R.h) := fun a ha1 ha2 hnp => by
      have hp' : IsPrimal (a + 1, R.y0 + R.h) := by unfold IsPrimal at *; dsimp at *; omega
      have hc0 := hdegB₁ (a + 1, R.y0 + R.h) hp' (by dsimp; omega) (by dsimp; omega)
      have habove : ∀ x : ℤ, ind B₁ (x, R.y0 + R.h + 1) = 0 := fun x => by
        unfold ind; rw [ite_eq_right_iff]; intro h; have := mem_inner.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1; omega
      unfold cdeg at hc0; dsimp at hc0; rw [habove, habove, add_zero, add_zero] at hc0
      have hr1 := rowSum_succ R.x0 (ind B₁) (R.y0 + R.h) a ha1
      have hr2 := rowSum_succ R.x0 (ind B₁) (R.y0 + R.h) (a + 1) (by omega)
      rw [show a + 1 + 1 = a + 2 by ring] at hr2 hc0
      unfold g leftPotential; dsimp; rw [hr2, hr1]; linear_combination hc0
    have htoMin : ∀ z ∈ R.faceRow (R.y0 + R.h),
        g z = g (if ¬ IsPrimal (R.x0, R.y0 + R.h) then (R.x0, R.y0 + R.h) else (R.x0 + 1, R.y0 + R.h)) := fun z hz => by
      obtain ⟨hzd, hzy⟩ := Finset.mem_filter.1 hz
      have hzc := mem_cells.1 (mem_dcells.1 hzd).1
      obtain ⟨k, hk⟩ : ∃ k : ℕ, z.1 = R.x0 + k := ⟨(z.1 - R.x0).toNat, by omega⟩
      induction k using Nat.strong_induction_on generalizing z with | _ k ih =>
      rcases Nat.lt_or_ge k 2 with hlt | hge
      · have hze : z = if ¬ IsPrimal (R.x0, R.y0 + R.h) then (R.x0, R.y0 + R.h) else (R.x0 + 1, R.y0 + R.h) := by
          have hnp := (mem_dcells.1 hzd).2; unfold IsPrimal at hnp; split_ifs with h0 <;> (unfold IsPrimal at h0; dsimp at h0; ext <;> dsimp <;> omega)
        rw [hze]
      · have hz' : (z.1 - 2, R.y0 + R.h) ∈ R.faceRow (R.y0 + R.h) := Finset.mem_filter.2
          ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp; omega), by have := (mem_dcells.1 hzd).2; unfold IsPrimal at *; dsimp at *; omega⟩, rfl⟩
        have hstep := hjump (z.1 - 2) (by omega) (by omega) (mem_dcells.1 (Finset.mem_filter.1 hz').1).2
        rw [show z.1 - 2 + 2 = z.1 by ring] at hstep
        rw [show z = (z.1, R.y0 + R.h) from Prod.ext rfl hzy, hstep]
        exact ih (k - 2) (by omega) _ hz' (Finset.mem_filter.1 hz').1 rfl (mem_cells.1 (mem_dcells.1 (Finset.mem_filter.1 hz').1).1) (by dsimp; omega)
    intro z₁ z₂ h1 h2; rw [htoMin z₁ h1, htoMin z₂ h2]
  -- `g` is constant on `expU` AND constant on `expX`!
  have hgConstU : ∀ z₁ z₂, z₁ ∈ R.expU p₁ p₂ A → z₂ ∈ R.expU p₁ p₂ A → g z₁ = g z₂ := by
    have hstepU : ∀ a b, a ∈ R.expU p₁ p₂ A → b ∈ R.expU p₁ p₂ A → StepRel dualEnds R.inner a b → g a = g b := by
      rintro a b ha hb ⟨m, hmi, h12⟩
      have hmnotB : m ∉ B := fun hmB => (Finset.mem_filter.1 hmB).2 (by rcases h12 with h | h <;> (rw [h]; simp [ha, hb]))
      have h0 : g (dualEnds m).1 + g (dualEnds m).2 = 0 := (hstepG m hmi).trans (by unfold ind; rw [ite_eq_right_iff]; intro h; exact absurd (Finset.mem_filter.1 h).1 hmnotB)
      have h2 : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
      rcases h12 with h | h <;> (rw [h] at h0; first | exact h2 _ _ h0 | exact (h2 _ _ h0).symm)
    have htoRow : ∀ z ∈ R.expU p₁ p₂ A, ∃ t ∈ R.faceRow p₂, g z = g t := fun z hz => by
      obtain ⟨_, _, t, ht, htD, hr⟩ := Finset.mem_filter.1 hz
      refine ⟨t, ht, ?_⟩
      clear hz
      induction hr with
      | refl => rfl
      | @tail a b hr' hs ih =>
        have habd := stepRel_mem R.dData (Finset.Subset.refl _) hs.2.2
        have haU : a ∈ R.expU p₁ p₂ A := Finset.mem_filter.2 ⟨habd.1, hs.1, t, ht, htD, hr'⟩
        have hbU : b ∈ R.expU p₁ p₂ A := Finset.mem_filter.2 ⟨habd.2, hs.2.1, t, ht, htD, hr'.tail hs⟩
        exact (hstepU b a hbU haU (stepRel_symm hs.2.2)).trans (ih habd.1 hs.1)
    intro z₁ z₂ h1 h2
    obtain ⟨t₁, ht₁, he₁⟩ := htoRow z₁ h1; obtain ⟨t₂, ht₂, he₂⟩ := htoRow z₂ h2
    rw [he₁, he₂]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgTop t₁ t₂ ht₁ ht₂
    · rw [hgBot t₁ ht₁, hgBot t₂ ht₂]
  have hgConstX : ∀ z₁ z₂, z₁ ∈ R.expX p₁ p₂ A → z₂ ∈ R.expX p₁ p₂ A → g z₁ = g z₂ := by
    have hstepX : ∀ a b, a ∈ R.expX p₁ p₂ A → b ∈ R.expX p₁ p₂ A → StepRel dualEnds R.inner a b → g a = g b := by
      rintro a b ha hb ⟨m, hmi, h12⟩
      have hmnotB : m ∉ B := fun hmB => (Finset.mem_filter.1 hmB).2 (by
        have ha' := (Finset.mem_sdiff.1 ha).2; have hb' := (Finset.mem_sdiff.1 hb).2
        rcases h12 with h | h <;> (rw [h]; simp [ha', hb']))
      have h0 : g (dualEnds m).1 + g (dualEnds m).2 = 0 := (hstepG m hmi).trans (by unfold ind; rw [ite_eq_right_iff]; intro h; exact absurd (Finset.mem_filter.1 h).1 hmnotB)
      have h2 : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
      rcases h12 with h | h <;> (rw [h] at h0; first | exact h2 _ _ h0 | exact (h2 _ _ h0).symm)
    have htoRow : ∀ z ∈ R.expX p₁ p₂ A, ∃ p ∈ R.faceRow p₁, g z = g p := fun z hz => by
      obtain ⟨p, hp', hr⟩ := R.expX_connected_to_faceRow hw hh (by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) hbar hz
      refine ⟨p, hp', ?_⟩
      clear hp'
      induction hr with
      | refl => rfl
      | tail _ hs ih => exact ih.trans (hstepX _ _ hs.1 hs.2.1 hs.2.2)
    intro z₁ z₂ h1 h2
    obtain ⟨t₁, ht₁, he₁⟩ := htoRow z₁ h1; obtain ⟨t₂, ht₂, he₂⟩ := htoRow z₂ h2
    rw [he₁, he₂]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hgBot t₁ ht₁, hgBot t₂ ht₂]
    · exact hgTop t₁ t₂ ht₁ ht₂
  -- Now finish! Pick `m_x ∈ B` touching `x` (so `m_x ∈ B₁`) and `m_y ∈ B` touching `y`:
  obtain ⟨mx, hmxB, hxe⟩ := hx
  obtain ⟨my, hmyB, hye⟩ := hy
  have hmx1 : mx ∈ B₁ := (hB₁_mem mx hmxB).2 (by rcases hxe with h | h; exact .inl (h ▸ .refl); exact .inr (h ▸ .refl))
  have hval : ∀ m ∈ B, g (dualEnds m).1 + g (dualEnds m).2 = g (dualEnds mx).1 + g (dualEnds mx).2 := fun m hm => by
    have h1 := (Finset.mem_filter.1 hm).2; have h2 := (Finset.mem_filter.1 hmxB).2
    have hd1 := R.dData.mem m (Finset.mem_filter.1 hm).1; have hd2 := R.dData.mem mx (Finset.mem_filter.1 hmxB).1
    by_cases a1 : (dualEnds m).1 ∈ R.expU p₁ p₂ A <;> by_cases a2 : (dualEnds mx).1 ∈ R.expU p₁ p₂ A
    · have b1 : (dualEnds m).2 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd1.2, fun h => h1 (by simp [a1, h])⟩
      have b2 : (dualEnds mx).2 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd2.2, fun h => h2 (by simp [a2, h])⟩
      rw [hgConstU _ _ a1 a2, hgConstX _ _ b1 b2]
    · have b1 : (dualEnds m).2 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd1.2, fun h => h1 (by simp [a1, h])⟩
      have a2' : (dualEnds mx).1 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd2.1, a2⟩
      have b2 : (dualEnds mx).2 ∈ R.expU p₁ p₂ A := by by_contra h; exact h2 (by simp [a2, h])
      rw [hgConstU _ _ a1 b2, hgConstX _ _ b1 a2', add_comm]
    · have a1' : (dualEnds m).1 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd1.1, a1⟩
      have b1 : (dualEnds m).2 ∈ R.expU p₁ p₂ A := by by_contra h; exact h1 (by simp [a1, h])
      have b2 : (dualEnds mx).2 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd2.2, fun h => h2 (by simp [a2, h])⟩
      rw [hgConstX _ _ a1' b2, hgConstU _ _ b1 a2, add_comm]
    · have a1' : (dualEnds m).1 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd1.1, a1⟩
      have b1 : (dualEnds m).2 ∈ R.expU p₁ p₂ A := by by_contra h; exact h1 (by simp [a1, h])
      have a2' : (dualEnds mx).1 ∈ R.expX p₁ p₂ A := Finset.mem_sdiff.2 ⟨hd2.1, a2⟩
      have b2 : (dualEnds mx).2 ∈ R.expU p₁ p₂ A := by by_contra h; exact h2 (by simp [a2, h])
      rw [hgConstX _ _ a1' a2', hgConstU _ _ b1 b2]
  have hmy1 : my ∈ B₁ := by
    have h1 := hstepG my (Finset.mem_filter.1 hmyB).1
    have h2 := hstepG mx (Finset.mem_filter.1 hmxB).1
    rw [hval my hmyB] at h1
    have h3 : ind B₁ my = 1 := h1.symm.trans (h2.trans (by simp [ind, hmx1]))
    by_contra hnot; simp [ind, hnot] at h3
  have hr1 := (Finset.mem_filter.1 hmy1).2
  rcases hye with rfl | rfl
  · exact hr1
  · exact hr1.tail ⟨my, hmyB, .inl rfl⟩

/-- Local interface: a primal cell `c` in `R.pcells` with a dual neighbor in `expX` and a dual
neighbor in `expU` touches an edge of `expBd`. -/
lemma vtx_expBd_of_neighbors (hw : 0 < R.w) (hh : 0 < R.h) {p₁ p₂ : ℤ} {A : Finset Cell} {c : Cell} (hc : c ∈ R.pcells)
    {z₁ z₂ : Cell} (hz₁ : z₁ ∈ R.expX p₁ p₂ A) (hz₂ : z₂ ∈ R.expU p₁ p₂ A)
    (hn₁ : (z₁.1 - c.1).natAbs + (z₁.2 - c.2).natAbs = 1)
    (hn₂ : (z₂.1 - c.1).natAbs + (z₂.2 - c.2).natAbs = 1) :
    Vtx (R.expBd p₁ p₂ A) c := by
  have hcc := mem_cells.1 (mem_pcells.1 hc).1
  have hcp : IsPrimal c := (mem_pcells.1 hc).2
  -- The 4 cardinal neighbors of `c` in cyclic order: E `(c.1+1, c.2)`, N `(c.1, c.2+1)`, W `(c.1-1, c.2)`, S `(c.1, c.2-1)`.
  -- Each adjacent pair `(a, b)` that BOTH lie in `R.cells` shares a corner `m ∈ R.inner ∩ corners c` with `dualEnds m = (a, b)` or `(b, a)`.
  let checkPair : Cell → Cell → Cell → Prop := fun a b m =>
    a ∈ R.dcells → b ∈ R.dcells → (a ∈ R.expU p₁ p₂ A) ≠ (b ∈ R.expU p₁ p₂ A) → Vtx (R.expBd p₁ p₂ A) c
  have hEN : checkPair (c.1 + 1, c.2) (c.1, c.2 + 1) (c.1 + 1, c.2 + 1) := fun ha hb hne => by
    have hac := mem_cells.1 (mem_dcells.1 ha).1; have hbc := mem_cells.1 (mem_dcells.1 hb).1
    have hmi : (c.1 + 1, c.2 + 1) ∈ R.inner := mem_inner.2 (by dsimp; omega)
    have hde : dualEnds (c.1 + 1, c.2 + 1) = ((c.1, c.2 + 1), (c.1 + 1, c.2)) := by
      unfold dualEnds IsPrimal at *; rw [ite_eq_left_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
    refine ⟨(c.1 + 1, c.2 + 1), Finset.mem_filter.2 ⟨hmi, by rw [hde]; exact hne.symm⟩,
      (mem_primalEnds_iff c _ hcp).2 (by simp [corners])⟩
  have hNW : checkPair (c.1, c.2 + 1) (c.1 - 1, c.2) (c.1, c.2 + 1) := fun ha hb hne => by
    have hac := mem_cells.1 (mem_dcells.1 ha).1; have hbc := mem_cells.1 (mem_dcells.1 hb).1
    have hmi : (c.1, c.2 + 1) ∈ R.inner := mem_inner.2 (by dsimp; omega)
    have hde : dualEnds (c.1, c.2 + 1) = ((c.1, c.2 + 1), (c.1 - 1, c.2)) := by
      unfold dualEnds IsPrimal at *; rw [ite_eq_right_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
    refine ⟨(c.1, c.2 + 1), Finset.mem_filter.2 ⟨hmi, by rw [hde]; exact hne⟩,
      (mem_primalEnds_iff c _ hcp).2 (by simp [corners])⟩
  have hWS : checkPair (c.1 - 1, c.2) (c.1, c.2 - 1) c := fun ha hb hne => by
    have hac := mem_cells.1 (mem_dcells.1 ha).1; have hbc := mem_cells.1 (mem_dcells.1 hb).1
    have hmi : c ∈ R.inner := mem_inner.2 (by omega)
    have hde : dualEnds c = ((c.1 - 1, c.2), (c.1, c.2 - 1)) := by unfold dualEnds; exact ite_eq_left_iff.2 fun h => absurd hcp h
    refine ⟨c, Finset.mem_filter.2 ⟨hmi, by rw [hde]; exact hne⟩,
      (mem_primalEnds_iff c c hcp).2 (by simp [corners])⟩
  have hSE : checkPair (c.1, c.2 - 1) (c.1 + 1, c.2) (c.1 + 1, c.2) := fun ha hb hne => by
    have hac := mem_cells.1 (mem_dcells.1 ha).1; have hbc := mem_cells.1 (mem_dcells.1 hb).1
    have hmi : (c.1 + 1, c.2) ∈ R.inner := mem_inner.2 (by dsimp; omega)
    have hde : dualEnds (c.1 + 1, c.2) = ((c.1 + 1, c.2), (c.1, c.2 - 1)) := by
      unfold dualEnds IsPrimal at *; rw [ite_eq_right_iff.2 fun h => by dsimp at h; omega]; ext <;> dsimp <;> omega
    refine ⟨(c.1 + 1, c.2), Finset.mem_filter.2 ⟨hmi, by rw [hde]; exact hne.symm⟩,
      (mem_primalEnds_iff c _ hcp).2 (by simp [corners])⟩
  have hz₁X : z₁ ∉ R.expU p₁ p₂ A := (Finset.mem_sdiff.1 hz₁).2
  have hz₁d : z₁ ∈ R.dcells := (Finset.mem_sdiff.1 hz₁).1
  have hz₂d : z₂ ∈ R.dcells := (Finset.mem_filter.1 hz₂).1
  have hcard : ∀ z : Cell, (z.1 - c.1).natAbs + (z.2 - c.2).natAbs = 1 →
      z = (c.1 + 1, c.2) ∨ z = (c.1, c.2 + 1) ∨ z = (c.1 - 1, c.2) ∨ z = (c.1, c.2 - 1) := fun z hz => by
    have : z.1 - c.1 = 1 ∧ z.2 = c.2 ∨ z.1 = c.1 ∧ z.2 - c.2 = 1 ∨ z.1 - c.1 = -1 ∧ z.2 = c.2 ∨ z.1 = c.1 ∧ z.2 - c.2 = -1 := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext <;> dsimp <;> omega
    · right; left; ext <;> dsimp <;> omega
    · right; right; left; ext <;> dsimp <;> omega
    · right; right; right; ext <;> dsimp <;> omega
  -- If `z₁` and `z₂` are opposite (E/W or N/S), then at least one of the two intermediate neighbors (N or S, resp. E or W) is in `R.dcells`!
  have hd_of_in : ∀ z : Cell, z ∈ R.cells → (z.1 - c.1).natAbs + (z.2 - c.2).natAbs = 1 → z ∈ R.dcells := fun z hzc hzn =>
    mem_dcells.2 ⟨hzc, by unfold IsPrimal at *; omega⟩
  have h1c := mem_cells.1 (mem_dcells.1 hz₁d).1; have h2c := mem_cells.1 (mem_dcells.1 hz₂d).1
  rcases hcard z₁ hn₁ with rfl | rfl | rfl | rfl <;> rcases hcard z₂ hn₂ with h | h | h | h
  all_goals try (subst h; exact absurd hz₂ hz₁X)
  all_goals try (subst h; exact hEN hz₁d hz₂d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hEN hz₂d hz₁d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hNW hz₁d hz₂d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hNW hz₂d hz₁d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hWS hz₁d hz₂d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hWS hz₂d hz₁d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hSE hz₁d hz₂d (by simp [hz₁X, hz₂]))
  all_goals try (subst h; exact hSE hz₂d hz₁d (by simp [hz₁X, hz₂]))
  -- The 4 opposite-pair cases (E-W, W-E, N-S, S-N): pick an intermediate neighbor in `R.dcells`!
  · -- E & W: either N or S is in `R.cells` (since `R.y0 ≤ c.2 ≤ R.y0 + R.h` and if `R.h = 0`, wait: `expU` nonemptiness or `c.2 + 1 ≤ R.y0 + R.h ∨ R.y0 ≤ c.2 - 1`!)
    subst h
    by_cases hN : c.2 + 1 ≤ R.y0 + R.h
    · have hNd : (c.1, c.2 + 1) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hNU : (c.1, c.2 + 1) ∈ R.expU p₁ p₂ A
      · exact hEN hz₁d hNd (by simp [hz₁X, hNU])
      · exact hNW hNd hz₂d (by simp [hNU, hz₂])
    · by_cases hS : R.y0 ≤ c.2 - 1
      · have hSd : (c.1, c.2 - 1) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
        by_cases hSU : (c.1, c.2 - 1) ∈ R.expU p₁ p₂ A
        · exact hSE hSd hz₁d (by simp [hz₁X, hSU])
        · exact hWS hz₂d hSd (by simp [hSU, hz₂])
      · -- `R.h = 0`: impossible if `z₁ ∈ expX, z₂ ∈ expU`, wait: we need `0 < R.h` as hypothesis!
        exact False.elim (by omega)
  · subst h
    by_cases hE : c.1 + 1 ≤ R.x0 + R.w
    · have hEd : (c.1 + 1, c.2) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hEU : (c.1 + 1, c.2) ∈ R.expU p₁ p₂ A
      · exact hEN hEd hz₁d (by simp [hz₁X, hEU])
      · exact hSE hz₂d hEd (by simp [hEU, hz₂])
    · have hWd : (c.1 - 1, c.2) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hWU : (c.1 - 1, c.2) ∈ R.expU p₁ p₂ A
      · exact hNW hz₁d hWd (by simp [hz₁X, hWU])
      · exact hWS hWd hz₂d (by simp [hWU, hz₂])
  · subst h
    by_cases hN : c.2 + 1 ≤ R.y0 + R.h
    · have hNd : (c.1, c.2 + 1) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hNU : (c.1, c.2 + 1) ∈ R.expU p₁ p₂ A
      · exact hNW hNd hz₁d (by simp [hz₁X, hNU])
      · exact hEN hz₂d hNd (by simp [hNU, hz₂])
    · have hSd : (c.1, c.2 - 1) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hSU : (c.1, c.2 - 1) ∈ R.expU p₁ p₂ A
      · exact hWS hz₁d hSd (by simp [hz₁X, hSU])
      · exact hSE hSd hz₂d (by simp [hSU, hz₂])
  · subst h
    by_cases hE : c.1 + 1 ≤ R.x0 + R.w
    · have hEd : (c.1 + 1, c.2) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hEU : (c.1 + 1, c.2) ∈ R.expU p₁ p₂ A
      · exact hSE hz₁d hEd (by simp [hz₁X, hEU])
      · exact hEN hEd hz₂d (by simp [hEU, hz₂])
    · have hWd : (c.1 - 1, c.2) ∈ R.dcells := hd_of_in _ (mem_cells.2 (by dsimp; omega)) (by dsimp; omega)
      by_cases hWU : (c.1 - 1, c.2) ∈ R.expU p₁ p₂ A
      · exact hWS hWd hz₁d (by simp [hz₁X, hWU])
      · exact hNW hz₂d hWd (by simp [hWU, hz₂])

/-! ## 3. Two-sided exploration on `Q`, subgraph Markov, and `board_bl` -/

def botB (Q : Rect) (bB : ℕ) : Rect := ⟨Q.x0, Q.y0, Q.w, bB⟩
def topT (Q : Rect) (bT : ℕ) : Rect := ⟨Q.x0, Q.y0 + Q.h - bT, Q.w, bT⟩

noncomputable def exB (Q : Rect) (bB : ℕ) (A : Finset Cell) : Finset Cell := (Q.botB bB).expRm Q.y0 (Q.y0 + bB) A
noncomputable def exT (Q : Rect) (bT : ℕ) (A : Finset Cell) : Finset Cell := (Q.topT bT).expRm (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A
noncomputable def bdB (Q : Rect) (bB : ℕ) (A : Finset Cell) : Finset Cell := (Q.botB bB).expBd Q.y0 (Q.y0 + bB) A
noncomputable def bdT (Q : Rect) (bT : ℕ) (A : Finset Cell) : Finset Cell := (Q.topT bT).expBd (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A
def barB (Q : Rect) (bB : ℕ) (A : Finset Cell) : Prop := ∀ t ∈ (Q.botB bB).faceRow (Q.y0 + bB), t ∉ (Q.botB bB).expD Q.y0 A
def barT (Q : Rect) (bT : ℕ) (A : Finset Cell) : Prop := ∀ t ∈ (Q.topT bT).faceRow (Q.y0 + Q.h - bT), t ∉ (Q.topT bT).expD (Q.y0 + Q.h) A
noncomputable def exAll (Q : Rect) (bB bT : ℕ) (A : Finset Cell) : Finset Cell := Q.exB bB A ∪ Q.exT bT A
def barAll (Q : Rect) (bB bT : ℕ) (A : Finset Cell) : Prop := Q.barB bB A ∧ Q.barT bT A

structure Geo (Q : Rect) (bB bT : ℕ) : Prop where
  hw : 0 < Q.w
  hbB : 0 < bB
  hbT : 0 < bT
  hgap : bB + bT < Q.h

def crossEv (Q : Rect) (bB bT : ℕ) (A : Finset Cell) : Prop :=
  ∃ u v : Cell, u.2 ≤ Q.y0 + bB - 1 ∧ Q.y0 + Q.h - bT + 1 ≤ v.2 ∧ Relation.ReflTransGen (StepRel primalEnds A) u v

def unx (Q : Rect) (Ex : Finset Cell) : Finset Cell := Q.inner \ Ex

noncomputable def vrx (Q : Rect) (Ex : Finset Cell) : Finset Cell :=
  (Q.unx Ex).image (fun m => (primalEnds m).1) ∪ (Q.unx Ex).image (fun m => (primalEnds m).2)

lemma mem_vrx {Q : Rect} {Ex : Finset Cell} {c : Cell} : c ∈ Q.vrx Ex ↔ Vtx (Q.unx Ex) c := by
  unfold vrx Vtx; simp only [Finset.mem_union, Finset.mem_image]
  exact ⟨fun h => h.elim (fun ⟨m, hm, he⟩ => ⟨m, hm, .inl he.symm⟩) (fun ⟨m, hm, he⟩ => ⟨m, hm, .inr he.symm⟩),
         fun ⟨m, hm, h⟩ => h.elim (fun he => .inl ⟨m, hm, he.symm⟩) (fun he => .inr ⟨m, hm, he.symm⟩)⟩

lemma exB_subset_inner {Q : Rect} {bB : ℕ} (h : bB ≤ Q.h) (A : Finset Cell) : Q.exB bB A ⊆ Q.inner := fun m hm => by
  have hm' := mem_inner.1 (Finset.mem_filter.1 hm).1; exact mem_inner.2 (by dsimp [botB] at hm'; omega)

lemma exT_subset_inner {Q : Rect} {bT : ℕ} (h : bT ≤ Q.h) (A : Finset Cell) : Q.exT bT A ⊆ Q.inner := fun m hm => by
  have hm' := mem_inner.1 (Finset.mem_filter.1 hm).1; exact mem_inner.2 (by dsimp [topT] at hm'; omega)

lemma exAll_subset_inner {Q : Rect} {bB bT : ℕ} (hg : Q.Geo bB bT) (A : Finset Cell) : Q.exAll bB bT A ⊆ Q.inner :=
  Finset.union_subset (exB_subset_inner (by have := hg.hgap; omega) A) (exT_subset_inner (by have := hg.hgap; omega) A)

lemma exAll_congr {Q : Rect} {bB bT : ℕ} {A A' : Finset Cell}
    (h : A' ∩ Q.exAll bB bT A = A ∩ Q.exAll bB bT A) :
    Q.exAll bB bT A' = Q.exAll bB bT A ∧ (Q.barAll bB bT A' ↔ Q.barAll bB bT A) := by
  have hB : A' ∩ Q.exB bB A = A ∩ Q.exB bB A := by
    have := congrArg (· ∩ Q.exB bB A) h
    simpa [exAll, Finset.inter_assoc, Finset.inter_eq_right.2 Finset.subset_union_left] using this
  have hT : A' ∩ Q.exT bT A = A ∩ Q.exT bT A := by
    have := congrArg (· ∩ Q.exT bT A) h
    simpa [exAll, Finset.inter_assoc, Finset.inter_eq_right.2 Finset.subset_union_right] using this
  have hDB := expD_stop (R := Q.botB bB) Q.y0 (Q.y0 + bB) hB
  have hDT := expD_stop (R := Q.topT bT) (Q.y0 + Q.h) (Q.y0 + Q.h - bT) hT
  refine ⟨?_, ?_⟩
  · unfold exAll exB exT expRm expX expU; rw [hDB, hDT]
  · unfold barAll barB barT; rw [hDB, hDT]

/-- Shared local-interface helper for a sub-board `R` inside `Q`: any primal cell `c` in `Vtx (unx EX)`
that touches `expRm` or lies on row `p₁` must touch `expBd`. -/
lemma vtx_sub_expBd {Q : Rect} {bB bT : ℕ} (hg : Q.Geo bB bT) {A : Finset Cell}
    (hbar : Q.barAll bB bT A) {c : Cell} (hcU : Vtx (Q.unx (Q.exAll bB bT A)) c) :
    ((Vtx (Q.exB bB A) c ∨ c.2 = Q.y0) → Vtx (Q.bdB bB A) c) ∧
    ((Vtx (Q.exT bT A) c ∨ c.2 = Q.y0 + Q.h) → Vtx (Q.bdT bT A) c) := by
  -- Helper for any corner `m ∈ corners c`: each dual endpoint `z` of `m` has `|z.1 - c.1| + |z.2 - c.2| = 1`.
  have hneigh : ∀ {c m : Cell}, IsPrimal c → (c = (primalEnds m).1 ∨ c = (primalEnds m).2) →
      ((dualEnds m).1.1 - c.1).natAbs + ((dualEnds m).1.2 - c.2).natAbs = 1 ∧
      ((dualEnds m).2.1 - c.1).natAbs + ((dualEnds m).2.2 - c.2).natAbs = 1 := fun {c m} hc hce => by
    unfold primalEnds dualEnds IsPrimal at *; split_ifs at hce ⊢ <;>
      rcases hce with h | h <;> (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2 ⊢; omega)
  obtain ⟨mU, hmU, hcU'⟩ := hcU
  obtain ⟨hmUi, hmUn⟩ := Finset.mem_sdiff.1 hmU
  have hcp : IsPrimal c := by rcases hcU' with rfl | rfl; exact primalEnds_fst_primal _; exact primalEnds_snd_primal _
  have hcQ : c ∈ Q.pcells := by rcases hcU' with h | h <;> rw [h]; exact (Q.pData.mem mU hmUi).1; exact (Q.pData.mem mU hmUi).2
  have hcc := mem_cells.1 (mem_pcells.1 hcQ).1
  have hneU := hneigh hcp hcU'
  have hUrow := dualEnds_row mU; have hProw := primalEnds_row mU
  have hmU' := mem_inner.1 hmUi
  constructor
  · intro hB
    let B := Q.botB bB
    have hcy : c.2 ≤ Q.y0 + bB := by
      rcases hB with ⟨mB, hmB, hce⟩ | hcy
      · have hcm : c ∈ B.pcells := by rcases hce with h | h <;> rw [h]; exact (B.pData.mem mB (Finset.mem_filter.1 hmB).1).1; exact (B.pData.mem mB (Finset.mem_filter.1 hmB).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [B, botB] at this; omega
      · omega
    have hcB : c ∈ B.pcells := mem_pcells.2 ⟨mem_cells.2 (by dsimp [B, botB]; omega), hcp⟩
    -- Neighbor `z₁ ∈ B.expX`:
    have hz₁ : ∃ z₁ ∈ B.expX Q.y0 (Q.y0 + bB) A, (z₁.1 - c.1).natAbs + (z₁.2 - c.2).natAbs = 1 := by
      rcases hB with ⟨mB, hmB, hce⟩ | hcy0
      · obtain ⟨hmBi, h1 | h2⟩ := Finset.mem_filter.1 hmB
        · exact ⟨_, h1, (hneigh hcp hce).1⟩
        · exact ⟨_, h2, (hneigh hcp hce).2⟩
      · have hXrow : ∀ z ∈ B.faceRow Q.y0, z ∈ B.expX Q.y0 (Q.y0 + bB) A := fun z hz =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hz).1, fun hU => (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, z, hz, .refl⟩)⟩
        by_cases hx : c.1 + 1 ≤ Q.x0 + Q.w
        · refine ⟨(c.1 + 1, Q.y0), hXrow _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [B, botB]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
        · refine ⟨(c.1 - 1, Q.y0), hXrow _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [B, botB]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
    -- Neighbor `z₂ ∈ B.expU`:
    have hz₂ : ∃ z₂ ∈ B.expU Q.y0 (Q.y0 + bB) A, (z₂.1 - c.1).natAbs + (z₂.2 - c.2).natAbs = 1 := by
      by_cases hmUB : mU ∈ B.inner
      · have hmUnB : mU ∉ Q.exB bB A := fun h => hmUn (Finset.mem_union_left _ h)
        have h1 : (dualEnds mU).1 ∈ B.expU Q.y0 (Q.y0 + bB) A := by
          by_contra h; exact hmUnB (Finset.mem_filter.2 ⟨hmUB, .inl (Finset.mem_sdiff.2 ⟨(B.dData.mem mU hmUB).1, h⟩)⟩)
        exact ⟨_, h1, hneU.1⟩
      · -- `mU ∉ B.inner` while `c ∈ B.pcells` and `mU ∈ Q.inner` → `mU.2 = Q.y0 + bB + 1` and `c.2 = Q.y0 + bB`!
        have hcytop : c.2 = Q.y0 + bB := by
          rw [mem_inner] at hmUB; dsimp [B, botB] at hmUB
          rcases hcU' with h | h <;> (have hc2 := congrArg Prod.snd h; omega)
        have hUrow' : ∀ z ∈ B.faceRow (Q.y0 + bB), z ∈ B.expU Q.y0 (Q.y0 + bB) A := fun z hz =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hbar.1 z hz, z, hz, hbar.1 z hz, .refl⟩
        by_cases hx : c.1 + 1 ≤ Q.x0 + Q.w
        · refine ⟨(c.1 + 1, Q.y0 + bB), hUrow' _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [B, botB]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
        · refine ⟨(c.1 - 1, Q.y0 + bB), hUrow' _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [B, botB]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
    obtain ⟨z₁, hz₁', hn₁⟩ := hz₁; obtain ⟨z₂, hz₂', hn₂⟩ := hz₂
    exact B.vtx_expBd_of_neighbors hg.hw hg.hbB hcB hz₁' hz₂' hn₁ hn₂
  · intro hT
    let T := Q.topT bT
    have hcy : Q.y0 + Q.h - bT ≤ c.2 := by
      rcases hT with ⟨mT, hmT, hce⟩ | hcy
      · have hcm : c ∈ T.pcells := by rcases hce with h | h <;> rw [h]; exact (T.pData.mem mT (Finset.mem_filter.1 hmT).1).1; exact (T.pData.mem mT (Finset.mem_filter.1 hmT).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [T, topT] at this; omega
      · omega
    have hcT : c ∈ T.pcells := mem_pcells.2 ⟨mem_cells.2 (by dsimp [T, topT]; omega), hcp⟩
    have hz₁ : ∃ z₁ ∈ T.expX (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A, (z₁.1 - c.1).natAbs + (z₁.2 - c.2).natAbs = 1 := by
      rcases hT with ⟨mT, hmT, hce⟩ | hcy0
      · obtain ⟨hmTi, h1 | h2⟩ := Finset.mem_filter.1 hmT
        · exact ⟨_, h1, (hneigh hcp hce).1⟩
        · exact ⟨_, h2, (hneigh hcp hce).2⟩
      · have hXrow : ∀ z ∈ T.faceRow (Q.y0 + Q.h), z ∈ T.expX (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A := fun z hz =>
          Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hz).1, fun hU => (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, z, hz, .refl⟩)⟩
        by_cases hx : c.1 + 1 ≤ Q.x0 + Q.w
        · refine ⟨(c.1 + 1, Q.y0 + Q.h), hXrow _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [T, topT]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
        · refine ⟨(c.1 - 1, Q.y0 + Q.h), hXrow _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [T, topT]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
    have hz₂ : ∃ z₂ ∈ T.expU (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A, (z₂.1 - c.1).natAbs + (z₂.2 - c.2).natAbs = 1 := by
      by_cases hmUT : mU ∈ T.inner
      · have hmUnT : mU ∉ Q.exT bT A := fun h => hmUn (Finset.mem_union_right _ h)
        have h1 : (dualEnds mU).1 ∈ T.expU (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A := by
          by_contra h; exact hmUnT (Finset.mem_filter.2 ⟨hmUT, .inl (Finset.mem_sdiff.2 ⟨(T.dData.mem mU hmUT).1, h⟩)⟩)
        exact ⟨_, h1, hneU.1⟩
      · have hcybot : c.2 = Q.y0 + Q.h - bT := by
          rw [mem_inner] at hmUT; dsimp [T, topT] at hmUT
          rcases hcU' with h | h <;> (have hc2 := congrArg Prod.snd h; omega)
        have hUrow' : ∀ z ∈ T.faceRow (Q.y0 + Q.h - bT), z ∈ T.expU (Q.y0 + Q.h) (Q.y0 + Q.h - bT) A := fun z hz =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hbar.2 z hz, z, hz, hbar.2 z hz, .refl⟩
        by_cases hx : c.1 + 1 ≤ Q.x0 + Q.w
        · refine ⟨(c.1 + 1, Q.y0 + Q.h - bT), hUrow' _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [T, topT]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
        · refine ⟨(c.1 - 1, Q.y0 + Q.h - bT), hUrow' _ (Finset.mem_filter.2 ⟨mem_dcells.2 ⟨mem_cells.2 (by dsimp [T, topT]; have := hg.hw; omega),
            by unfold IsPrimal at *; dsimp; omega⟩, rfl⟩), by dsimp; omega⟩
    obtain ⟨z₁, hz₁', hn₁⟩ := hz₁; obtain ⟨z₂, hz₂', hn₂⟩ := hz₂
    exact T.vtx_expBd_of_neighbors hg.hw hg.hbT hcT hz₁' hz₂' hn₁ hn₂

/-- **Key comparison (`kc`)**: two vertices in `Vtx (unx EX)` connected in `(Q.pG, sepBC, EX)`
are either equal, both in `Vtx bdB`, or both in `Vtx bdT`. -/
lemma kc {Q : Rect} {bB bT : ℕ} (hg : Q.Geo bB bT) {A : Finset Cell} (hbar : Q.barAll bB bT A)
    {x y : Q.pcells} (hx : Vtx (Q.unx (Q.exAll bB bT A)) x.1) (hy : Vtx (Q.unx (Q.exAll bB bT A)) y.1)
    (hxy : (FK.componentSetoid Q.pG Q.sepBC (cfgOf Q.pData (Q.exAll bB bT A))).r x y) :
    x = y ∨ (Vtx (Q.bdB bB A) x.1 ∧ Vtx (Q.bdB bB A) y.1) ∨ (Vtx (Q.bdT bT A) x.1 ∧ Vtx (Q.bdT bT A) y.1) := by
  let inB (c : Q.pcells) : Prop := Vtx (Q.exB bB A) c.1 ∨ c.1.2 = Q.y0
  let inT (c : Q.pcells) : Prop := Vtx (Q.exT bT A) c.1 ∨ c.1.2 = Q.y0 + Q.h
  have hdisj : ∀ c : Q.pcells, ¬ (inB c ∧ inT c) := fun c ⟨h1, h2⟩ => by
    have hB : c.1.2 ≤ Q.y0 + bB := by
      rcases h1 with ⟨m, hm, hce⟩ | h
      · have hcm : c.1 ∈ (Q.botB bB).pcells := by rcases hce with h | h <;> rw [h]; exact ((Q.botB bB).pData.mem m (Finset.mem_filter.1 hm).1).1; exact ((Q.botB bB).pData.mem m (Finset.mem_filter.1 hm).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [botB] at this; omega
      · omega
    have hT : Q.y0 + Q.h - bT ≤ c.1.2 := by
      rcases h2 with ⟨m, hm, hce⟩ | h
      · have hcm : c.1 ∈ (Q.topT bT).pcells := by rcases hce with h | h <;> rw [h]; exact ((Q.topT bT).pData.mem m (Finset.mem_filter.1 hm).1).1; exact ((Q.topT bT).pData.mem m (Finset.mem_filter.1 hm).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [topT] at this; omega
      · omega
    have := hg.hgap; omega
  let S : Setoid Q.pcells := ⟨fun a b => a = b ∨ (inB a ∧ inB b) ∨ (inT a ∧ inT b),
    ⟨fun _ => .inl rfl, by rintro a b (rfl | h | h); exacts [.inl rfl, .inr (.inl h.symm), .inr (.inr h.symm)],
     by rintro a b c (rfl | h | h) (rfl | h' | h')
        · exact .inl rfl
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inr (.inl h)
        · exact .inr (.inl ⟨h.1, h'.2⟩)
        · exact absurd ⟨h.2, h'.1⟩ (hdisj b)
        · exact .inr (.inr h)
        · exact absurd ⟨h'.1, h.2⟩ (hdisj b)
        · exact .inr (.inr ⟨h.1, h'.2⟩)⟩⟩
  have hle : FK.componentSetoid Q.pG Q.sepBC (cfgOf Q.pData (Q.exAll bB bT A)) ≤ S :=
    componentSetoid_le_of (fun a b hopen => by
      obtain ⟨_, m, hm, h12⟩ := (openGraph_adj_cfgOf Q.pData).1 hopen
      rcases Finset.mem_union.1 (Finset.mem_inter.1 hm).1 with hmB | hmT
      · right; left; rcases h12 with h | h <;> exact ⟨.inl ⟨m, hmB, by rw [h]; simp⟩, .inl ⟨m, hmB, by rw [h]; simp⟩⟩
      · right; right; rcases h12 with h | h <;> exact ⟨.inl ⟨m, hmT, by rw [h]; simp⟩, .inl ⟨m, hmT, by rw [h]; simp⟩⟩)
      (fun a b hbc => by
        rcases hbc with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨.inr ha, .inr hb⟩)
        · exact .inr (.inr ⟨.inr ha, .inr hb⟩))
  rcases hle hxy with rfl | ⟨hxB, hyB⟩ | ⟨hxT, hyT⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨(vtx_sub_expBd hg hbar hx).1 hxB, (vtx_sub_expBd hg hbar hy).1 hyB⟩)
  · exact .inr (.inr ⟨(vtx_sub_expBd hg hbar hx).2 hxT, (vtx_sub_expBd hg hbar hy).2 hyT⟩)

/-- Any vertical crossing of `Q` in `A` contains a subpath in `A \ EX` from `Vtx bdB` to `Vtx bdT`. -/
lemma cross_to_success {Q : Rect} {bB bT : ℕ} (hg : Q.Geo bB bT) {A₀ A : Finset Cell}
    (hbar : Q.barAll bB bT A₀) (hA : A ⊆ Q.inner) {u v : Cell} (hu : u.2 = Q.y0) (hv : v.2 = Q.y0 + Q.h)
    (hpath : Relation.ReflTransGen (StepRel primalEnds A) u v) :
    ∃ x y, Vtx (Q.bdB bB A₀) x ∧ Vtx (Q.bdT bT A₀) y ∧
      Relation.ReflTransGen (StepRel primalEnds (A \ Q.exAll bB bT A₀)) x y := by
  let EX := Q.exAll bB bT A₀
  let inB (c : Cell) : Prop := Vtx (Q.exB bB A₀) c ∨ c.2 = Q.y0
  let inT (c : Cell) : Prop := Vtx (Q.exT bT A₀) c ∨ c.2 = Q.y0 + Q.h
  have hdisj : ∀ c, ¬ (inB c ∧ inT c) := fun c ⟨h1, h2⟩ => by
    have hB : c.2 ≤ Q.y0 + bB := by
      rcases h1 with ⟨m, hm, hce⟩ | h
      · have hcm : c ∈ (Q.botB bB).pcells := by rcases hce with h | h <;> rw [h]; exact ((Q.botB bB).pData.mem m (Finset.mem_filter.1 hm).1).1; exact ((Q.botB bB).pData.mem m (Finset.mem_filter.1 hm).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [botB] at this; omega
      · omega
    have hT : Q.y0 + Q.h - bT ≤ c.2 := by
      rcases h2 with ⟨m, hm, hce⟩ | h
      · have hcm : c ∈ (Q.topT bT).pcells := by rcases hce with h | h <;> rw [h]; exact ((Q.topT bT).pData.mem m (Finset.mem_filter.1 hm).1).1; exact ((Q.topT bT).pData.mem m (Finset.mem_filter.1 hm).1).2
        have := mem_cells.1 (mem_pcells.1 hcm).1; dsimp [topT] at this; omega
      · omega
    have := hg.hgap; omega
  -- Step 1: find LAST vertex `x` with `inB x` such that all subsequent edges avoid `exB` and no subsequent vertex has `inB`!
  have h1' : ∀ {a b : Cell}, Relation.ReflTransGen (StepRel primalEnds A) a b → inB a → ¬ inB b →
      ∃ x, inB x ∧ Relation.ReflTransGen (fun p q => StepRel primalEnds (A \ Q.exB bB A₀) p q ∧ ¬ inB q) x b := by
    intro a b hab; induction hab with
    | refl => intro ha hnb; exact absurd ha hnb
    | @tail c d _ hst ih =>
      intro ha hnd
      by_cases hcB : inB c
      · obtain ⟨m, hmA, hmcd⟩ := hst
        have hmnB : m ∉ Q.exB bB A₀ := fun hmB => hnd (.inl ⟨m, hmB, by rcases hmcd with h | h <;> (rw [h]; simp)⟩)
        exact ⟨c, hcB, .single ⟨⟨m, Finset.mem_sdiff.2 ⟨hmA, hmnB⟩, hmcd⟩, hnd⟩⟩
      · obtain ⟨x, hx, hxc⟩ := ih ha hcB
        obtain ⟨m, hmA, hmcd⟩ := hst
        have hmnB : m ∉ Q.exB bB A₀ := fun hmB => hnd (.inl ⟨m, hmB, by rcases hmcd with h | h <;> (rw [h]; simp)⟩)
        exact ⟨x, hx, hxc.tail ⟨⟨m, Finset.mem_sdiff.2 ⟨hmA, hmnB⟩, hmcd⟩, hnd⟩⟩
  -- Step 2: from `x`, take FIRST vertex `y` with `inT y` (induct from head!); all edges before `y` avoid `exT` too!
  have h2 : ∀ {a b : Cell}, Relation.ReflTransGen (fun p q => StepRel primalEnds (A \ Q.exB bB A₀) p q ∧ ¬ inB q) a b →
      ¬ inT a → inT b →
      ∃ y, inT y ∧ Relation.ReflTransGen (StepRel primalEnds (A \ EX)) a y ∧
        (a = y ∨ ∃ z, StepRel primalEnds (A \ EX) a z) ∧ (a = y ∨ ∃ z, StepRel primalEnds (A \ EX) z y) := by
    intro a b hab; induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro hna hb; exact absurd hb hna
    | @head a' c' hac _ ih =>
      intro hna hb
      obtain ⟨⟨m, hm, hmac⟩, _⟩ := hac
      obtain ⟨hmA, hmnB⟩ := Finset.mem_sdiff.1 hm
      have hmnT : m ∉ Q.exT bT A₀ := fun hmT => hna (.inl ⟨m, hmT, by rcases hmac with h | h <;> (rw [h]; simp)⟩)
      have hmEX : m ∈ A \ EX := Finset.mem_sdiff.2 ⟨hmA, fun h => by rcases Finset.mem_union.1 h with h1 | h2; exact hmnB h1; exact hmnT h2⟩
      have hst : StepRel primalEnds (A \ EX) a' c' := ⟨m, hmEX, hmac⟩
      by_cases hcT : inT c'
      · exact ⟨c', hcT, .single hst, .inr ⟨c', hst⟩, .inr ⟨a', hst⟩⟩
      · obtain ⟨y, hy, hcy, _, hlast⟩ := ih hcT hb
        refine ⟨y, hy, .head hst hcy, .inr ⟨c', hst⟩, ?_⟩
        rcases hlast with rfl | ⟨z, hz⟩; exacts [.inr ⟨a', hst⟩, .inr ⟨z, hz⟩]
  obtain ⟨x, hxB, hxv⟩ := h1' hpath (.inr hu) (fun h => hdisj v ⟨h, .inr hv⟩)
  obtain ⟨y, hyT, hxy, hfirst, hlast⟩ := h2 hxv (fun h => hdisj x ⟨hxB, h⟩) (.inr hv)
  have hne : x ≠ y := fun h => hdisj x ⟨hxB, h ▸ hyT⟩
  obtain ⟨z₁, m₁, hm₁, h1⟩ := hfirst.resolve_left hne
  obtain ⟨z₂, m₂, hm₂, h2⟩ := hlast.resolve_left hne
  have hxU : Vtx (Q.unx EX) x := ⟨m₁, Finset.mem_sdiff.2 ⟨hA (Finset.mem_sdiff.1 hm₁).1, (Finset.mem_sdiff.1 hm₁).2⟩, by rcases h1 with h | h <;> (rw [h]; simp)⟩
  have hyU : Vtx (Q.unx EX) y := ⟨m₂, Finset.mem_sdiff.2 ⟨hA (Finset.mem_sdiff.1 hm₂).1, (Finset.mem_sdiff.1 hm₂).2⟩, by rcases h2 with h | h <;> (rw [h]; simp)⟩
  exact ⟨x, y, (vtx_sub_expBd hg hbar hxU).1 hxB, (vtx_sub_expBd hg hbar hyU).2 hyT, hxy⟩

/-! ## 4. Embedded subgraph Markov & `board_bl` -/

lemma subData (Q : Rect) (Ex : Finset Cell) : EndData primalEnds (Q.vrx Ex) (Q.unx Ex) :=
  ⟨fun m hm => ⟨mem_vrx.2 ⟨m, hm, .inl rfl⟩, mem_vrx.2 ⟨m, hm, .inr rfl⟩⟩, primalEnds_ne, fun _ _ h => primalEnds_inj h⟩

noncomputable abbrev subGraph (Q : Rect) (Ex : Finset Cell) : SimpleGraph (Q.vrx Ex) :=
  endGraph primalEnds (Q.vrx Ex) (Q.unx Ex)

noncomputable def subEmb (Q : Rect) (Ex : Finset Cell) : Q.vrx Ex ↪ Q.pcells :=
  ⟨fun v => ⟨v.1, by
    obtain ⟨m, hm, hce⟩ := mem_vrx.1 v.2
    have hmi := (Finset.mem_sdiff.1 hm).1
    rcases hce with h | h <;> rw [h]; exact (Q.pData.mem m hmi).1; exact (Q.pData.mem m hmi).2⟩,
   fun a b h => Subtype.ext (congrArg (fun x : Q.pcells => x.1) h)⟩

lemma subGraph_map_le (Q : Rect) (Ex : Finset Cell) : (subGraph Q Ex).map (subEmb Q Ex) ≤ Q.pG := by
  intro x y hxy; rw [SimpleGraph.map_adj] at hxy; obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
  rw [endGraph_adj] at hab ⊢
  exact ⟨fun h => hab.1 ((subEmb Q Ex).injective h), hab.2.imp (fun ⟨m, hm, h⟩ => ⟨m, (Finset.mem_sdiff.1 hm).1, h⟩)
    (fun ⟨m, hm, h⟩ => ⟨m, (Finset.mem_sdiff.1 hm).1, h⟩)⟩

lemma markov_cell {Q : Rect} {Ex : Finset Cell} (hEx : Ex ⊆ Q.inner) (θ : FK.Parameters)
    (ξ : FK.BoundaryCondition Q.pcells) {H₀ : Finset Cell} (hH : H₀ ⊆ Ex) (𝒮 : Set (Finset Cell)) :
    FK.measure Q.pG θ ξ {C | openMedials Q.pData C ∩ Ex = H₀ ∧ openMedials Q.pData C ∩ Q.unx Ex ∈ 𝒮} =
    FK.measure (subGraph Q Ex) θ (FK.isolatedExtensionPullbackBoundary (subEmb Q Ex) (FK.frozenBoundary ξ (cfgOf Q.pData H₀)))
      {C' | openMedials (subData Q Ex) C' ∈ 𝒮} *
    FK.measure Q.pG θ ξ {C | openMedials Q.pData C ∩ Ex = H₀} := by
  let : Fintype Q.pG.edgeSet := Fintype.ofFinite _
  let : Fintype (subGraph Q Ex).edgeSet := Fintype.ofFinite _
  let remG := FK.subgraphRemovedEdges ((subGraph Q Ex).map (subEmb Q Ex)) Q.pG
  have hmemRem : ∀ {m : Cell} (hm : m ∈ Q.inner), endEdgeEquiv Q.pData ⟨m, hm⟩ ∈ remG ↔ m ∈ Ex := fun {m} hm => by
    unfold remG; rw [FK.mem_subgraphRemovedEdges]
    have hval : (endEdgeEquiv Q.pData ⟨m, hm⟩).1 = s(⟨(primalEnds m).1, (Q.pData.mem m hm).1⟩, ⟨(primalEnds m).2, (Q.pData.mem m hm).2⟩) := rfl
    rw [hval]; change ¬ ((subGraph Q Ex).map (subEmb Q Ex)).Adj _ _ ↔ m ∈ Ex
    rw [SimpleGraph.map_adj]; constructor
    · intro h; by_contra hmE
      have hmU : m ∈ Q.unx Ex := Finset.mem_sdiff.2 ⟨hm, hmE⟩
      exact h ⟨⟨(primalEnds m).1, mem_vrx.2 ⟨m, hmU, .inl rfl⟩⟩, ⟨(primalEnds m).2, mem_vrx.2 ⟨m, hmU, .inr rfl⟩⟩,
        (endGraph_adj _ _).2 ⟨fun h' => primalEnds_ne m (congrArg Subtype.val h'), .inl ⟨m, hmU, rfl⟩⟩, rfl, rfl⟩
    · rintro hmE ⟨a, b, hab, ha, hb⟩
      have ha' : a.1 = (primalEnds m).1 := congrArg (fun x : Q.pcells => x.1) ha
      have hb' : b.1 = (primalEnds m).2 := congrArg (fun x : Q.pcells => x.1) hb
      rcases ((endGraph_adj a b).1 hab).2 with ⟨m', hm', he⟩ | ⟨m', hm', he⟩
      · have : m' = m := primalEnds_inj (.inl (by rw [he, ha', hb']))
        subst this; exact (Finset.mem_sdiff.1 hm').2 hmE
      · have : m' = m := primalEnds_inj (.inr (by rw [he, ha', hb']; rfl))
        subst this; exact (Finset.mem_sdiff.1 hm').2 hmE
  have hrestr : ∀ C : FK.Configuration Q.pG,
      openMedials (subData Q Ex) (FK.embeddedConfigurationRestriction (subGraph Q Ex) Q.pG (subEmb Q Ex) (subGraph_map_le Q Ex) C) =
      openMedials Q.pData C ∩ Q.unx Ex := fun C => by
    ext m; rw [Finset.mem_inter, mem_openMedials, mem_openMedials]
    have hemb : ∀ (hm : m ∈ Q.unx Ex), FK.embeddedEdgeEmbedding (subGraph Q Ex) Q.pG (subEmb Q Ex) (subGraph_map_le Q Ex)
        (endEdgeEquiv (subData Q Ex) ⟨m, hm⟩) = endEdgeEquiv Q.pData ⟨m, (Finset.mem_sdiff.1 hm).1⟩ := fun _ => Subtype.ext rfl
    exact ⟨fun ⟨hm, h⟩ => ⟨⟨(Finset.mem_sdiff.1 hm).1, by rwa [FK.mem_embeddedConfigurationRestriction, hemb] at h⟩, hm⟩,
           fun ⟨⟨_, h⟩, hm⟩ => ⟨hm, by rw [FK.mem_embeddedConfigurationRestriction, hemb]; exact h⟩⟩
  have hKsub : cfgOf Q.pData H₀ ⊆ remG := fun e he => by
    obtain ⟨m, rfl⟩ := (endEdgeEquiv Q.pData).surjective e
    exact (hmemRem m.2).2 (hH ((mem_cfgOf Q.pData H₀ m).1 he))
  let K : FK.RemovedConfiguration Q.pG remG := ⟨cfgOf Q.pData H₀, hKsub⟩
  have hfroz : FK.frozenStateEvent remG K = {C | openMedials Q.pData C ∩ Ex = H₀} := by
    ext C; simp only [FK.frozenStateEvent, Set.mem_ofPred_eq, K, Finset.ext_iff, Finset.mem_inter]
    constructor
    · intro h m; constructor
      · rintro ⟨hmC, hmE⟩
        have hmi := hEx hmE
        exact (mem_cfgOf Q.pData H₀ ⟨m, hmi⟩).1 ((h _).1 ⟨((mem_openMedials Q.pData).1 hmC).2, (hmemRem hmi).2 hmE⟩)
      · intro hmH
        have hmE := hH hmH; have hmi := hEx hmE
        exact ⟨(mem_openMedials Q.pData).2 ⟨hmi, ((h _).2 ((mem_cfgOf Q.pData H₀ ⟨m, hmi⟩).2 hmH)).1⟩, hmE⟩
    · intro h e; obtain ⟨m, rfl⟩ := (endEdgeEquiv Q.pData).surjective e
      rw [hmemRem m.2, mem_cfgOf, ← h m.1, mem_openMedials]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨m.2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hmain := FK.law_filter_frozen_map_embeddedRestriction (subGraph Q Ex) Q.pG (subEmb Q Ex) (subGraph_map_le Q Ex) θ ξ K
  have hF := FK.frozenStateEvent_support θ ξ remG K
  have h1 : (FK.law (subGraph Q Ex) θ (FK.isolatedExtensionPullbackBoundary (subEmb Q Ex) (FK.frozenBoundary ξ K.val))).toMeasure
        {C' | openMedials (subData Q Ex) C' ∈ 𝒮} =
      ((FK.law Q.pG θ ξ).filter (FK.frozenStateEvent remG K) hF).toMeasure
        ((FK.embeddedConfigurationRestriction (subGraph Q Ex) Q.pG (subEmb Q Ex) (subGraph_map_le Q Ex)) ⁻¹' {C' | openMedials (subData Q Ex) C' ∈ 𝒮}) := by
    rw [← hmain, PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSpace.measurableSet_top]
  have hfilt : ∀ T : Set (FK.Configuration Q.pG),
      ((FK.law Q.pG θ ξ).filter (FK.frozenStateEvent remG K) hF).toMeasure T =
      FK.measure Q.pG θ ξ (T ∩ FK.frozenStateEvent remG K) / FK.measure Q.pG θ ξ (FK.frozenStateEvent remG K) := fun T => by
    have hT := PMF.toMeasure_apply_fintype ((FK.law Q.pG θ ξ).filter (FK.frozenStateEvent remG K) hF) T
    have hTF := PMF.toMeasure_apply_fintype (FK.law Q.pG θ ξ) (T ∩ FK.frozenStateEvent remG K)
    have hFF := PMF.toMeasure_apply_fintype (FK.law Q.pG θ ξ) (FK.frozenStateEvent remG K)
    change _ = (FK.law Q.pG θ ξ).toMeasure (T ∩ _) / (FK.law Q.pG θ ξ).toMeasure _
    rw [hT, hTF, hFF, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT, PMF.filter_apply, tsum_fintype]
      by_cases hxF : x ∈ FK.frozenStateEvent remG K
      · rw [Set.indicator_of_mem (show x ∈ T ∩ _ from ⟨hxT, hxF⟩), Set.indicator_of_mem hxF, mul_comm]
      · rw [Set.indicator_of_notMem (show x ∉ T ∩ _ from fun h => hxF h.2), Set.indicator_of_notMem hxF, zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem (show x ∉ T ∩ _ from fun h => hxT h.1), mul_zero]
  rw [hfilt] at h1
  have hpos : 0 < FK.measure Q.pG θ ξ (FK.frozenStateEvent remG K) :=
    (FK.measure_pos_iff _ _ _ _).2 (by obtain ⟨C, hC, _⟩ := hF; exact ⟨C, hC⟩)
  have hev : {C | openMedials Q.pData C ∩ Ex = H₀ ∧ openMedials Q.pData C ∩ Q.unx Ex ∈ 𝒮} =
      ((FK.embeddedConfigurationRestriction (subGraph Q Ex) Q.pG (subEmb Q Ex) (subGraph_map_le Q Ex)) ⁻¹'
        {C' | openMedials (subData Q Ex) C' ∈ 𝒮}) ∩ FK.frozenStateEvent remG K := by
    ext C; rw [hfroz]; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hrestr]; tauto
  rw [hev, hfroz]; change FK.measure Q.pG θ ξ _ = (FK.law (subGraph Q Ex) θ _).toMeasure _ * FK.measure Q.pG θ ξ _
  rw [h1, ← hfroz, ENNReal.div_mul_cancel hpos.ne' (MeasureTheory.measure_ne_top _ _)]

lemma nu_mono {Q : Rect} {Ex : Finset Cell} (θ : FK.Parameters)
    (ξ₁ ξ₂ : FK.BoundaryCondition Q.pcells) {H₁ H₂ : Finset Cell}
    (hP : ∀ x y : Q.pcells, Vtx (Q.unx Ex) x.1 → Vtx (Q.unx Ex) y.1 →
      (FK.componentSetoid Q.pG ξ₁ (cfgOf Q.pData H₁)).r x y → (FK.componentSetoid Q.pG ξ₂ (cfgOf Q.pData H₂)).r x y)
    {𝒮 : Set (Finset Cell)} (h𝒮 : ∀ A B, A ⊆ B → A ∈ 𝒮 → B ∈ 𝒮) :
    (FK.measure (subGraph Q Ex) θ (FK.isolatedExtensionPullbackBoundary (subEmb Q Ex) (FK.frozenBoundary ξ₁ (cfgOf Q.pData H₁)))
      {C' | openMedials (subData Q Ex) C' ∈ 𝒮}).toReal ≤
    (FK.measure (subGraph Q Ex) θ (FK.isolatedExtensionPullbackBoundary (subEmb Q Ex) (FK.frozenBoundary ξ₂ (cfgOf Q.pData H₂)))
      {C' | openMedials (subData Q Ex) C' ∈ 𝒮}).toReal := by
  refine FK.measure_boundary_comparison θ _ _ (fun x y hxy =>
    hP (subEmb Q Ex x) (subEmb Q Ex y) (mem_vrx.1 x.2) (mem_vrx.1 y.2) hxy) _ fun C₁ C₂ hC h1 =>
    h𝒮 _ _ (fun m hm => by obtain ⟨hmU, h⟩ := (mem_openMedials (subData Q Ex)).1 hm; exact (mem_openMedials (subData Q Ex)).2 ⟨hmU, hC h⟩) h1

/-- Fiber-wise board bound for any `A₀` satisfying `barAll`. -/
lemma board_bl_fiber {Q : Rect} {bB bT : ℕ} (q : Set.Ici (1 : ℝ)) (hg : Q.Geo bB bT)
    (η : FK.BoundaryCondition Q.pcells) {A₀ : Finset Cell} (hbar : Q.barAll bB bT A₀) :
    (FK.measure Q.pG (critParams q) Q.sepBC Q.crossP).toReal *
      (FK.measure Q.pG (critParams q) η {C | openMedials Q.pData C ∩ Q.exAll bB bT A₀ = A₀ ∩ Q.exAll bB bT A₀}).toReal ≤
    (FK.measure Q.pG (critParams q) η {C | openMedials Q.pData C ∩ Q.exAll bB bT A₀ = A₀ ∩ Q.exAll bB bT A₀ ∧
      Q.crossEv bB bT (openMedials Q.pData C)}).toReal := by
  let : Fintype Q.pG.edgeSet := Fintype.ofFinite _
  let θ := critParams q
  let κ := (FK.measure Q.pG θ Q.sepBC Q.crossP).toReal
  let EX := Q.exAll bB bT A₀
  have hEXin : EX ⊆ Q.inner := exAll_subset_inner hg A₀
  let H₀ := A₀ ∩ EX
  have hBDB_EX : Q.bdB bB A₀ ⊆ EX := ((Q.botB bB).expBd_subset_expRm _ _ A₀).trans Finset.subset_union_left
  have hBDT_EX : Q.bdT bT A₀ ⊆ EX := ((Q.topT bT).expBd_subset_expRm _ _ A₀).trans Finset.subset_union_right
  have hBDB_H : Q.bdB bB A₀ ⊆ H₀ := Finset.subset_inter ((Q.botB bB).expBd_subset _ _ A₀) hBDB_EX
  have hBDT_H : Q.bdT bT A₀ ⊆ H₀ := Finset.subset_inter ((Q.topT bT).expBd_subset _ _ A₀) hBDT_EX
  let 𝒮 : Set (Finset Cell) := {A' | ∃ x y, Vtx (Q.bdB bB A₀) x ∧ Vtx (Q.bdT bT A₀) y ∧
    Relation.ReflTransGen (StepRel primalEnds (A' ∪ Q.bdB bB A₀ ∪ Q.bdT bT A₀)) x y}
  have h𝒮 : ∀ A B, A ⊆ B → A ∈ 𝒮 → B ∈ 𝒮 := fun A B hAB ⟨x, y, hx, hy, hxy⟩ =>
    ⟨x, y, hx, hy, Relation.ReflTransGen.mono (fun _ _ h => stepRel_mono (Finset.union_subset_union_left (Finset.union_subset_union_left hAB)) h) _ _ hxy⟩
  -- (1) `𝒮` on the fiber forces `crossEv`
  have h1 : (FK.measure Q.pG θ η {C | openMedials Q.pData C ∩ EX = H₀ ∧ openMedials Q.pData C ∩ Q.unx EX ∈ 𝒮}).toReal ≤
      (FK.measure Q.pG θ η {C | openMedials Q.pData C ∩ EX = H₀ ∧ Q.crossEv bB bT (openMedials Q.pData C)}).toReal := by
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono ?_)
    rintro C ⟨hC1, x, y, hx, hy, hxy⟩
    refine ⟨hC1, ?_⟩
    have hHC : H₀ ⊆ openMedials Q.pData C := hC1 ▸ Finset.inter_subset_left
    have hsubA : (openMedials Q.pData C ∩ Q.unx EX) ∪ Q.bdB bB A₀ ∪ Q.bdT bT A₀ ⊆ openMedials Q.pData C :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_left (hBDB_H.trans hHC)) (hBDT_H.trans hHC)
    have hlow : ∃ u, u.2 ≤ Q.y0 + bB - 1 ∧ Relation.ReflTransGen (StepRel primalEnds (openMedials Q.pData C)) u x := by
      obtain ⟨e, he, hxe⟩ := hx
      have hr := mem_inner.1 (Finset.mem_filter.1 he).1
      have hlo : (primalEnds e).2.2 ≤ Q.y0 + bB - 1 := by rw [(primalEnds_row e).2]; dsimp [botB] at hr; omega
      rcases hxe with rfl | rfl
      · exact ⟨(primalEnds e).2, hlo, .single ⟨e, hBDB_H.trans hHC he, .inr rfl⟩⟩
      · exact ⟨_, hlo, .refl⟩
    have hup : ∃ v, Q.y0 + Q.h - bT + 1 ≤ v.2 ∧ Relation.ReflTransGen (StepRel primalEnds (openMedials Q.pData C)) y v := by
      obtain ⟨e, he, hye⟩ := hy
      have hr := mem_inner.1 (Finset.mem_filter.1 he).1
      have hhi : Q.y0 + Q.h - bT + 1 ≤ (primalEnds e).1.2 := by rw [(primalEnds_row e).1]; dsimp [topT] at hr; omega
      rcases hye with rfl | rfl
      · exact ⟨_, hhi, .refl⟩
      · exact ⟨(primalEnds e).1, hhi, .single ⟨e, hBDT_H.trans hHC he, .inr rfl⟩⟩
    obtain ⟨u, hu, hux⟩ := hlow; obtain ⟨v, hv, hyv⟩ := hup
    exact ⟨u, v, hu, hv, (hux.trans (Relation.ReflTransGen.mono (fun _ _ h => stepRel_mono hsubA h) _ _ hxy)).trans hyv⟩
  rw [markov_cell hEXin θ η Finset.inter_subset_right 𝒮, ENNReal.toReal_mul] at h1
  -- (2) Boundary comparison `sepBC(EX) ≤ η(H₀)` on `unx EX`:
  have hcomp : ∀ (S : Finset Cell), S ⊆ H₀ → ∀ x y : Q.pcells,
      Relation.ReflTransGen (StepRel primalEnds S) x.1 y.1 → (FK.componentSetoid Q.pG η (cfgOf Q.pData H₀)).r x y := fun S hS x y hr =>
    FK.actualConnected_component _ _ _ ((actualConnected_cfgOf_iff Q.pData (Finset.inter_subset_right.trans hEXin)).2
      (Relation.ReflTransGen.mono (fun _ _ h => stepRel_mono hS h) _ _ hr))
  have h2 := nu_mono θ Q.sepBC η (H₁ := EX) (H₂ := H₀) (fun x y hx hy hxy => by
    rcases kc hg hbar hx hy hxy with rfl | ⟨hxB, hyB⟩ | ⟨hxT, hyT⟩
    · exact (FK.componentSetoid _ _ _).refl _
    · exact hcomp _ hBDB_H x y ((Q.botB bB).Vtx_expBd_connected hg.hw hg.hbB (.inl ⟨rfl, rfl⟩) hbar.1 hxB hyB)
    · exact hcomp _ hBDT_H x y ((Q.topT bT).Vtx_expBd_connected hg.hw hg.hbT (.inr ⟨by dsimp [topT]; omega, rfl⟩) hbar.2 hxT hyT)) h𝒮
  -- (3) Compare `sepBC(EX)` with `κ = P_sepBC(crossP)` via FKG positive association!
  have h3 : κ ≤ (FK.measure (subGraph Q EX) θ
      (FK.isolatedExtensionPullbackBoundary (subEmb Q EX) (FK.frozenBoundary Q.sepBC (cfgOf Q.pData EX)))
      {C' | openMedials (subData Q EX) C' ∈ 𝒮}).toReal := by
    have hfroz := markov_cell hEXin θ Q.sepBC (Finset.Subset.refl EX) 𝒮
    have hset : {C : FK.Configuration Q.pG | openMedials Q.pData C ∩ EX = EX} = {C | EX ⊆ openMedials Q.pData C} := by
      ext C; simp [Finset.inter_eq_right]
    have hinc : {C : FK.Configuration Q.pG | EX ⊆ openMedials Q.pData C} ∩ Q.crossP ⊆
        {C | openMedials Q.pData C ∩ EX = EX ∧ openMedials Q.pData C ∩ Q.unx EX ∈ 𝒮} := by
      rintro C ⟨hC1, u, v, hu, hv, huv⟩
      refine ⟨Finset.inter_eq_right.2 hC1, ?_⟩
      rw [← cfgOf_openMedials Q.pData C, actualConnected_cfgOf_iff Q.pData (openMedials_subset Q.pData C)] at huv
      obtain ⟨x, y, hx, hy, hxy⟩ := cross_to_success hg hbar (openMedials_subset Q.pData C) hu hv huv
      refine ⟨x, y, hx, hy, ?_⟩
      have heq : openMedials Q.pData C ∩ Q.unx EX = openMedials Q.pData C \ EX := by
        ext m; simp only [Finset.mem_inter, Finset.mem_sdiff, unx]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, openMedials_subset Q.pData C h1, h3⟩⟩
      rw [heq]; exact Relation.ReflTransGen.mono (fun _ _ h => stepRel_mono (Finset.subset_union_left.trans Finset.subset_union_left) h) _ _ hxy
    have hup1 : IsUpperSet {C : FK.Configuration Q.pG | EX ⊆ openMedials Q.pData C} := by
      intro C₁ C₂ hC h1 m hm
      obtain ⟨hmi, h⟩ := (mem_openMedials Q.pData).1 (h1 hm)
      exact (mem_openMedials Q.pData).2 ⟨hmi, hC h⟩
    have hFKG := FK.measure_positive_association (G := Q.pG) θ Q.sepBC _ _ hup1 Q.isUpperSet_crossP
    have hle1 : (FK.measure Q.pG θ Q.sepBC ({C | EX ⊆ openMedials Q.pData C} ∩ Q.crossP)).toReal ≤
        (FK.measure Q.pG θ Q.sepBC {C | openMedials Q.pData C ∩ EX = EX ∧ openMedials Q.pData C ∩ Q.unx EX ∈ 𝒮}).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hinc)
    rw [hfroz, ENNReal.toReal_mul, hset] at hle1
    have hpos : 0 < (FK.measure Q.pG θ Q.sepBC {C | EX ⊆ openMedials Q.pData C}).toReal := by
      apply ENNReal.toReal_pos
      · exact ((FK.measure_pos_iff Q.pG θ Q.sepBC {C | EX ⊆ openMedials Q.pData C}).2 ⟨Finset.univ, fun m hm =>
          (mem_openMedials Q.pData).2 ⟨hEXin hm, Finset.mem_univ _⟩⟩).ne'
      · exact MeasureTheory.measure_ne_top _ _
    exact le_of_mul_le_mul_left (by have := hFKG.trans hle1; linarith) hpos
  exact (mul_le_mul_of_nonneg_right (h3.trans h2) ENNReal.toReal_nonneg).trans h1

private lemma sum_fibers {X I : Type*} [Fintype X] [MeasurableSpace X] (hms : ∀ s : Set X, MeasurableSet s)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (key : X → I) (E Y : Set X) (κ : ℝ)
    (hE : ∀ x ∈ E, ∀ x', key x' = key x → x' ∈ E)
    (hfib : ∀ x ∈ E, κ * (μ {x' | key x' = key x}).toReal ≤ (μ (Y ∩ {x' | key x' = key x})).toReal) :
    κ * (μ E).toReal ≤ (μ (Y ∩ E)).toReal := by
  let K : Finset I := (Finset.univ.filter fun x => x ∈ E).image key
  have hEdec : E = ⋃ k ∈ K, {x' | key x' = k} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hx => ⟨key x, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩, rfl⟩,
      fun ⟨k, hk, hxk⟩ => ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hk
    exact hE x₀ (Finset.mem_filter.1 hx₀).2 x hxk
  have hdisj : (↑K : Set I).PairwiseDisjoint fun k => {x' : X | key x' = k} :=
    fun _ _ _ _ hab => Set.disjoint_left.2 fun _ h1 h2 => hab (h1.symm.trans h2)
  have h1 : μ.real E = ∑ k ∈ K, μ.real {x' : X | key x' = k} := by
    rw [hEdec]; exact MeasureTheory.measureReal_biUnion_finset hdisj fun _ _ => hms _
  have h2 : μ.real (Y ∩ E) = ∑ k ∈ K, μ.real (Y ∩ {x' : X | key x' = k}) := by
    rw [hEdec, Set.inter_iUnion₂]
    exact MeasureTheory.measureReal_biUnion_finset (fun a ha b hb hab => (hdisj ha hb hab).mono Set.inter_subset_right Set.inter_subset_right) fun _ _ => hms _
  change κ * μ.real E ≤ μ.real (Y ∩ E)
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
  exact hfib x (Finset.mem_filter.1 hx).2

/-- **Board-level bound**: for every boundary condition `η` on `Q.pG`,
`P_sepBC(crossP) * P_η(barAll) ≤ P_η(crossEv)`. -/
theorem board_bl {Q : Rect} {bB bT : ℕ} (q : Set.Ici (1 : ℝ)) (hg : Q.Geo bB bT)
    (η : FK.BoundaryCondition Q.pcells) :
    (FK.measure Q.pG (critParams q) Q.sepBC Q.crossP).toReal *
      (FK.measure Q.pG (critParams q) η {C | Q.barAll bB bT (openMedials Q.pData C)}).toReal ≤
    (FK.measure Q.pG (critParams q) η {C | Q.crossEv bB bT (openMedials Q.pData C)}).toReal := by
  let : Fintype Q.pG.edgeSet := Fintype.ofFinite _
  let key : FK.Configuration Q.pG → Finset Cell × Finset Cell := fun C =>
    (Q.exAll bB bT (openMedials Q.pData C), openMedials Q.pData C ∩ Q.exAll bB bT (openMedials Q.pData C))
  have hkeyEq : ∀ x : FK.Configuration Q.pG, {C | key C = key x} =
      {C | openMedials Q.pData C ∩ Q.exAll bB bT (openMedials Q.pData x) =
        openMedials Q.pData x ∩ Q.exAll bB bT (openMedials Q.pData x)} := fun x => by
    ext C; simp only [key, Prod.ext_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1] at h2; exact h2
    · intro h; exact ⟨(exAll_congr h).1, by rw [(exAll_congr h).1, h]⟩
  have hmain := sum_fibers (fun _ => MeasurableSpace.measurableSet_top) (FK.measure Q.pG (critParams q) η) key
    {C | Q.barAll bB bT (openMedials Q.pData C)} {C | Q.crossEv bB bT (openMedials Q.pData C)}
    (FK.measure Q.pG (critParams q) Q.sepBC Q.crossP).toReal
    (fun x hx C hC => by
      have hC' : C ∈ {C | key C = key x} := hC
      rw [hkeyEq x] at hC'
      exact (exAll_congr hC').2.2 hx)
    (fun x hx => by
      have h1 := board_bl_fiber q hg η hx
      have h2 : {C | Q.crossEv bB bT (openMedials Q.pData C)} ∩ {C | key C = key x} =
          {C | openMedials Q.pData C ∩ Q.exAll bB bT (openMedials Q.pData x) =
            openMedials Q.pData x ∩ Q.exAll bB bT (openMedials Q.pData x) ∧ Q.crossEv bB bT (openMedials Q.pData C)} := by
        rw [hkeyEq x]; ext C; simp [and_comm]
      rw [h2, hkeyEq x]; exact h1)
  calc _ ≤ _ := hmain
    _ ≤ _ := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono Set.inter_subset_left)

end Rect
end PottsDiscontinuity.TorusCrossing
