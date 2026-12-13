module

public import RequestProject.Combinatorial
public import RequestProject.NecessaryAlgebra

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains

open scoped commutatorElement
open MonoidAlgebra
variable {α : Type*} [Fintype α] [DecidableEq α] (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-! ### The chain complex of the cover `K_N` and the Crowell exact sequence -/

/-- The group ring `ℤ[Q]` of the deck group `Q = F/Ñ` of the cover. -/
abbrev CoverRing := MonoidAlgebra ℤ (FreeGroup α ⧸ Nsub)

/-- The projection `π : ℤ[F] → ℤ[Q]`. -/
def proj :=
  MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' Nsub)

/-- The image of a word in `ℤ[Q]`. -/
def qgrp (g : FreeGroup α) : CoverRing Nsub :=
  MonoidAlgebra.single (QuotientGroup.mk g) 1

/-- The augmentation `ℤ[Q] → ℤ`. -/
def augQ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α ⧸ Nsub) 1).toRingHom

/-- A set-theoretic lift `ℤ[Q] → ℤ[F]` of the projection. -/
def liftQ (z : CoverRing Nsub) :=
  MonoidAlgebra.mapDomain (fun q => Quotient.out q) z

section

omit [Fintype α] [DecidableEq α]

theorem proj_apply b :
    proj Nsub b = MonoidAlgebra.mapDomain (fun g => QuotientGroup.mk g) b := rfl

@[simp] theorem proj_single g n :
    proj Nsub (single g n) = single (QuotientGroup.mk g) n := MonoidAlgebra.mapDomain_single

theorem proj_grp g : proj Nsub (grp g) = qgrp Nsub g := by
  rw [grp_eq_single, proj_single, qgrp]

theorem qgrp_eq_one_of_mem {g : FreeGroup α} (hg : g ∈ Nsub) : qgrp Nsub g = 1 := by
  have h := (QuotientGroup.eq_one_iff g).2 hg
  rw [qgrp, h]
  rfl

theorem proj_grp_of_mem {g : FreeGroup α} (hg : g ∈ Nsub) : proj Nsub (grp g) = 1 := by
  simp_all [proj_grp, qgrp_eq_one_of_mem]

@[simp] theorem augQ_single q n : augQ Nsub (single q n) = n := by
  simp [augQ]

theorem augQ_proj b : augQ Nsub (proj Nsub b) = aug b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single g n => rw [proj_single, augQ_single, aug_single]

theorem proj_liftQ z : proj Nsub (liftQ Nsub z) = z := by
  have hcomp : (fun q : FreeGroup α ⧸ Nsub => (QuotientGroup.mk (Quotient.out q) : FreeGroup α ⧸ Nsub))
      = id := funext fun q => QuotientGroup.out_eq' q
  rw [proj_apply, liftQ, ← MonoidAlgebra.mapDomain_comp]
  show MonoidAlgebra.mapDomain (fun q : FreeGroup α ⧸ Nsub =>
    QuotientGroup.mk (Quotient.out q)) z = z
  simp_all

end

/-! ### The Fox vector of a word -/

/-- The Fox vector `(π(∂w/∂x_i))_i ∈ ℤ[Q]^n` of a word. -/
def foxVec w :=
  fun i => proj Nsub (fox i w)

omit [Fintype α] in
@[simp] theorem foxVec_one : foxVec Nsub 1 = 0 := rfl

variable {Nsub}

section

omit [Fintype α]

theorem foxVec_mul {v : FreeGroup α} (hv : v ∈ Nsub) w :
    foxVec Nsub (v * w) = foxVec Nsub v + foxVec Nsub w := by
  funext i
  simp only [foxVec, fox_mul, map_add, map_mul, proj_grp_of_mem Nsub hv, one_mul, Pi.add_apply]

theorem foxVec_inv {v : FreeGroup α} (hv : v ∈ Nsub) :
    foxVec Nsub v⁻¹ = - foxVec Nsub v := by
  have h := foxVec_mul (Subgroup.inv_mem _ hv) v
  rw [inv_mul_cancel, foxVec_one] at h
  have h' := h.symm
  exact eq_neg_of_add_eq_zero_left h'

theorem foxVec_conj {r : FreeGroup α} (hr : r ∈ Nsub) f :
    foxVec Nsub (f * r * f⁻¹) = proj Nsub (grp f) • foxVec Nsub r := by
  funext i
  have hfox : fox i (f * r * f⁻¹)
      = fox i f + grp f * fox i r + grp (f * r) * fox i f⁻¹ := by
    rw [fox_mul, fox_mul]
  have hff : proj Nsub (grp f) * proj Nsub (grp f⁻¹) = 1 := by
    rw [← map_mul, ← grp_mul, mul_inv_cancel, grp_one, map_one]
  simp only [foxVec, Pi.smul_apply, smul_eq_mul, hfox, fox_inv, grp_mul, map_add, map_mul,
    map_neg, proj_grp_of_mem Nsub hr, mul_one]
  rw [mul_neg, ← mul_assoc, hff, one_mul]
  abel

theorem foxVec_zpow {r : FreeGroup α} (hr : r ∈ Nsub) (n : ℤ) :
    foxVec Nsub (r ^ n) = n • foxVec Nsub r := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hmem : r ^ (k : ℤ) ∈ Nsub := Subgroup.zpow_mem _ hr _
      rw [zpow_add_one, foxVec_mul hmem, ih, add_smul, one_smul]
  | pred k ih =>
      have hmem : r ^ (-(k : ℤ)) ∈ Nsub := Subgroup.zpow_mem _ hr _
      rw [zpow_sub_one, foxVec_mul hmem, foxVec_inv hr, ih, sub_smul, one_smul, sub_eq_add_neg]

end

/-! ### The module of Fox vectors -/

/-- The set of Fox vectors of the elements of `Ñ`; by the Crowell exact sequence this is
exactly the module of `1`-cycles of the cover. -/
def foxMod : Submodule (CoverRing Nsub) (α → CoverRing Nsub) where
  carrier := {c | ∃ r ∈ Nsub, c = foxVec Nsub r}
  zero_mem' := ⟨1, Subgroup.one_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r * s, Subgroup.mul_mem _ hr hs, by rw [foxVec_mul hr]⟩
  smul_mem' := by
    rintro u a ⟨r, hr, rfl⟩
    induction u using MonoidAlgebra.induction_linear with
    | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | add u₁ u₂ h₁ h₂ =>
        obtain ⟨r₁, hr₁, e₁⟩ := h₁
        obtain ⟨r₂, hr₂, e₂⟩ := h₂
        refine ⟨r₁ * r₂, Subgroup.mul_mem _ hr₁ hr₂, ?_⟩
        rw [foxVec_mul hr₁, ← e₁, ← e₂, add_smul]
    | single q n =>
        obtain ⟨f, rfl⟩ := Quotient.exists_rep q
        have hconj := Subgroup.Normal.conj_mem ‹Nsub.Normal› r hr f
        refine ⟨(f * r * f⁻¹) ^ n, Subgroup.zpow_mem _ hconj n, ?_⟩
        have hsingle : (single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n)
            = n • proj Nsub (grp f) := by
          rw [proj_grp, qgrp, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [foxVec_zpow hconj, foxVec_conj hr, hsingle, smul_assoc]

/-! ### The kernel of the projection `ℤ[F] → ℤ[Q]` -/

/-- Reindexing of a group-ring element along a map of the free group, viewed on `ℤ[F]`. -/
def mapDom (φ : FreeGroup α → FreeGroup α) (c : FreeGroupRing α) := MonoidAlgebra.mapDomain φ c

section

omit [Fintype α] [DecidableEq α]

theorem mapDom_add φ (c d : FreeGroupRing α) :
    mapDom φ (c + d) = mapDom φ c + mapDom φ d := MonoidAlgebra.mapDomain_add φ c d

theorem mapDom_single φ (g : FreeGroup α) n :
    mapDom φ (single g n) = single (φ g) n := MonoidAlgebra.mapDomain_single

end

variable (Nsub)

/-- The left ideal of `ℤ[F]` generated by the elements `r - 1` with `r ∈ Ñ`. -/
def relIdeal :=
  Submodule.span (FreeGroupRing α) {y | ∃ r ∈ Nsub, y = grp r - 1}

omit [Fintype α] [DecidableEq α] in
theorem mem_relIdeal_of_proj_eq_zero b (hb : proj Nsub b = 0) :
    b ∈ relIdeal Nsub := by
  set φ : FreeGroup α → FreeGroup α :=
    fun g => Quotient.out (QuotientGroup.mk g) with hφ
  have hmap : mapDom φ b = 0 := by
    show MonoidAlgebra.mapDomain φ b = 0
    have hcomp : MonoidAlgebra.mapDomain φ b
        = MonoidAlgebra.mapDomain (fun q : FreeGroup α ⧸ Nsub => Quotient.out q)
            (MonoidAlgebra.mapDomain (fun g => (QuotientGroup.mk g : FreeGroup α ⧸ Nsub)) b) :=
      MonoidAlgebra.mapDomain_comp _ _ b
    rw [hcomp, ← proj_apply, hb, MonoidAlgebra.mapDomain_zero]
  have key : ∀ c : FreeGroupRing α, c - mapDom φ c ∈ relIdeal Nsub := by
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero =>
        have hz : 0 - mapDom φ 0 = 0 := by
          rw [show mapDom φ 0 = 0 from MonoidAlgebra.mapDomain_zero φ, sub_zero]
        rw [hz]
        exact Submodule.zero_mem _
    | add c₁ c₂ h₁ h₂ =>
        have hsplit : (c₁ + c₂) - mapDom φ (c₁ + c₂)
            = (c₁ - mapDom φ c₁) + (c₂ - mapDom φ c₂) := by
          rw [mapDom_add]; abel
        rw [hsplit]
        exact Submodule.add_mem _ h₁ h₂
    | single g n =>
        have hmk : (QuotientGroup.mk (φ g) : FreeGroup α ⧸ Nsub) = QuotientGroup.mk g :=
          QuotientGroup.out_eq' _
        have hmem := QuotientGroup.eq.1 hmk
        have hmapd :=
          mapDom_single φ g n
        have hgrp : grp (φ g) * (grp ((φ g)⁻¹ * g) - 1) = grp g - grp (φ g) := by
          rw [mul_sub, ← grp_mul, mul_inv_cancel_left, mul_one]
        have hrewrite : (single g n) - mapDom φ (single g n)
            = (n : ℤ) * (grp (φ g) * (grp ((φ g)⁻¹ * g) - 1)) := by
          rw [hmapd, hgrp, single_eq_smul_grp, single_eq_smul_grp, ← smul_sub, zsmul_eq_mul]
        rw [hrewrite]
        have hgen : grp ((φ g)⁻¹ * g) - 1 ∈ relIdeal Nsub :=
          Submodule.subset_span ⟨_, hmem, rfl⟩
        have h1 : grp (φ g) * (grp ((φ g)⁻¹ * g) - 1) ∈ relIdeal Nsub := by
          exact Submodule.smul_mem (relIdeal Nsub) (grp (φ g)) hgen
        simpa [smul_eq_mul] using
          Submodule.smul_mem (relIdeal Nsub) ((n : ℤ)) h1
  have hb' := key b
  rwa [hmap, sub_zero] at hb'

/-! ### The Fox vector of a ring element -/

/-- The Fox vector of an element of `ℤ[F]`, i.e. the vector of the linearly extended Fox
derivatives, projected to `ℤ[Q]`. -/
def foxProj b :=
  fun i => proj Nsub (foxLin i b)

section

omit [Fintype α]

theorem foxProj_add b₁ b₂ :
    foxProj Nsub (b₁ + b₂) = foxProj Nsub b₁ + foxProj Nsub b₂ := by
  funext i; simp [foxProj]

theorem foxProj_mul_of_aug_zero u b (hb : aug b = 0) :
    foxProj Nsub (u * b) = proj Nsub u • foxProj Nsub b := by
  funext i
  simp_all [foxProj, foxLin_mul]

theorem foxProj_mem_foxMod b (hb : proj Nsub b = 0) :
    foxProj Nsub b ∈ foxMod := by
  have hmem := mem_relIdeal_of_proj_eq_zero Nsub b hb
  refine (Submodule.span_induction
    (p := fun y _ => aug y = 0 ∧ foxProj Nsub y ∈ foxMod (Nsub := Nsub)) ?_ ?_ ?_ ?_ hmem).2
  · rintro y ⟨r, hr, rfl⟩
    refine ⟨by simp [map_sub], ?_⟩
    have hval : foxProj Nsub (grp r - 1) = foxVec Nsub r := by
      funext i
      have h1 : foxLin i 1 = 0 := by
        rw [← grp_one, foxLin_grp, fox_one]
      simp only [foxProj, foxVec, map_sub, foxLin_grp, h1, sub_zero]
    rw [hval]
    exact ⟨r, hr, rfl⟩
  · exact ⟨by simp, Submodule.zero_mem _⟩
  · rintro x y hx hy ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [map_add, hx1, hy1, add_zero], by
      rw [foxProj_add]; exact Submodule.add_mem _ hx2 hy2⟩
  · rintro a x hx ⟨hx1, hx2⟩
    refine ⟨by rw [smul_eq_mul, map_mul, hx1, mul_zero], ?_⟩
    rw [smul_eq_mul, foxProj_mul_of_aug_zero Nsub a x hx1]
    exact Submodule.smul_mem _ _ hx2

end

variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-! ### The boundary maps of the cover -/
/-! ### The second boundary and the homology of the cover -/

/-- The boundary `∂₂ : ℤ[Q]^m → ℤ[Q]^n`, `∂₂(e_j) = (π(∂r_j/∂x_i))_i`. -/
def bdry2 (u : J → CoverRing Nsub) :=
  fun i => ∑ j : J, u j * proj Nsub (fox i (ρ j))

omit [Fintype α]

theorem bdry2_add u v :
    bdry2 Nsub ρ (u + v) = bdry2 Nsub ρ u + bdry2 Nsub ρ v := by
  funext i
  simp [bdry2, add_mul, Finset.sum_add_distrib]

theorem bdry2_zero : bdry2 Nsub ρ 0 = 0 := by
  funext i; simp [bdry2]

end FiniteChains

namespace FiniteChains.Comb

open MonoidAlgebra
variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]

/-! ### The presentation complex, its covers, and the dictionary with the Fox complex -/
/-! ### Paths in a complex with one vertex -/

theorem isPath_of_subsingleton {V E : Type*} [Subsingleton V] (src tgt : E → V)
    p a b : IsPath src tgt p a b := by
  induction p generalizing a with
  | nil => exact Subsingleton.elim ..
  | cons e p ih => exact ⟨Subsingleton.elim .., ih _⟩

/-! ### The presentation complex -/

/-- The two-complex of the presentation `⟨x_i | r_j⟩`: one vertex, an edge for every
generator and a two-cell for every relator, attached along the relator word. -/
abbrev presComplex (ρ : J → FreeGroup α) : Complex2 where
  V := PUnit
  E := α
  F := J
  src _ := PUnit.unit
  tgt _ := PUnit.unit
  base _ := PUnit.unit
  att j := FreeGroup.toWord (ρ j)
  att_isLoop _ := isPath_of_subsingleton ..

variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-! ### The cover attached to a normal subgroup of the free group -/

/-- The image of a generator in the deck group `Q = F/Ñ`. -/
def qof (i : α) : FreeGroup α ⧸ Nsub := QuotientGroup.mk (FreeGroup.of i)

variable {Nsub}

/-- The lift at the vertex `q` of the edge path spelled by a word. -/
def liftPath : List (α × Bool) → (FreeGroup α ⧸ Nsub) →
    List (((FreeGroup α ⧸ Nsub) × α) × Bool)
  | [], _ => []
  | (i, true) :: L, q => ((q, i), true) :: liftPath L (q * qof Nsub i)
  | (i, false) :: L, q => ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹)

section

omit [Fintype α] [DecidableEq α]

@[simp] theorem liftPath_cons_true i L q :
    liftPath ((i, true) :: L) q = ((q, i), true) :: liftPath L (q * qof Nsub i) := rfl

@[simp] theorem liftPath_cons_false i L q :
    liftPath ((i, false) :: L) q
      = ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹) := rfl

end

section

omit [Fintype α]

theorem mk_cons_true (i : α) L :
    FreeGroup.mk ((i, true) :: L) = FreeGroup.of i * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

theorem mk_cons_false (i : α) L :
    FreeGroup.mk ((i, false) :: L) = (FreeGroup.of i)⁻¹ * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

end

omit [Fintype α] [DecidableEq α] in
/-- The projection of the lift of a word is the word itself. -/
theorem map_liftPath L (q : FreeGroup α ⧸ Nsub) :
    (liftPath L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp_all

variable (Nsub)

omit [Fintype α] in
/-- The lift at `q` of the word `w` is an edge path from `q` to `q · w`. -/
theorem liftPath_isPath L q :
    IsPath (fun e : (FreeGroup α ⧸ Nsub) × α => e.1)
      (fun e : (FreeGroup α ⧸ Nsub) × α => e.1 * qof Nsub e.2) (liftPath L q) q
      (q * QuotientGroup.mk (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil =>
      show q = q * QuotientGroup.mk (FreeGroup.mk [])
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · have hmk : (QuotientGroup.mk (FreeGroup.mk ((i, false) :: L)) : FreeGroup α ⧸ Nsub)
            = (qof Nsub i)⁻¹ * QuotientGroup.mk (FreeGroup.mk L) := rfl
        refine ⟨?_, ?_⟩
        · simp
        · have h := ih (q * (qof Nsub i)⁻¹)
          rw [hmk, ← mul_assoc]
          exact h
      · have hmk : (QuotientGroup.mk (FreeGroup.mk ((i, true) :: L)) : FreeGroup α ⧸ Nsub)
            = qof Nsub i * QuotientGroup.mk (FreeGroup.mk L) := rfl
        refine ⟨rfl, ?_⟩
        have h := ih (q * qof Nsub i)
        rw [hmk, ← mul_assoc]
        exact h

variable (ρ : J → FreeGroup α)

/-- The cover `K_N` of the presentation complex attached to `Ñ ◁ F`: vertices the deck
group `Q = F/Ñ`, one edge `(q, x_i)` from `q` to `q x_i` for every `q` and every generator,
one two-cell `(q, r_j)` attached along the lift at `q` of the relator `r_j`. -/
abbrev coverComplex (hρ : ∀ j, ρ j ∈ Nsub) : Complex2 where
  V := FreeGroup α ⧸ Nsub
  E := (FreeGroup α ⧸ Nsub) × α
  F := (FreeGroup α ⧸ Nsub) × J
  src e := e.1
  tgt e := e.1 * qof Nsub e.2
  base f := f.1
  att f := liftPath (FreeGroup.toWord (ρ f.2)) f.1
  att_isLoop f := by
    have h := liftPath_isPath Nsub (FreeGroup.toWord (ρ f.2)) f.1
    rw [FreeGroup.mk_toWord] at h
    simp_all [(QuotientGroup.eq_one_iff (ρ f.2)).2, mul_one]

variable {Nsub ρ} (Nsub)

/-! ### Coordinates: the cellular chains of the cover as free `ℤ[Q]`-modules -/

/-- The cellular chains on the cells `Q × β` of the cover, read as the free `ℤ[Q]`-module
on `β`. -/
def coords (β : Type u) [Fintype β] [DecidableEq β] :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ Nsub) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ ((FreeGroup α ⧸ Nsub) →₀ ℤ) β).trans
        (LinearEquiv.piCongrRight fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm)))

variable {Nsub}

omit [Fintype α] [DecidableEq α] [Nsub.Normal] in
/-- The coordinates of a cellular chain: the coefficient of the cell `(q, i)`. -/
theorem coords_apply β [Fintype β] [DecidableEq β]
    c i q :
    ((coords Nsub β c) i).coeff q = c (q, i) := rfl

omit [Fintype α] [DecidableEq α] in
theorem coords_single β [Fintype β] [DecidableEq β] q
    i n :
    coords Nsub β (Finsupp.single (q, i) n) = Pi.single i (MonoidAlgebra.single q n) := by
  funext k
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q' => ?_
  rw [coords_apply, Finsupp.single_apply]
  by_cases h : k = i
  · aesop
  · simp_all [Ne.symm]

/-- **The dictionary between the cellular boundary and the Fox derivative.**  In the
coordinates above, the cellular chain carried by the lift at `q` of the word `w` is the
Fox vector `q · (∂w/∂x_i)_i`. -/
theorem coords_pathChain_liftPath L q :
    coords Nsub α (pathChain (liftPath L q))
      = fun i => (MonoidAlgebra.single q (1 : ℤ)) *
          proj Nsub (fox i (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil =>
      funext i
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp [liftPath]
  | cons a L ih =>
      obtain ⟨i₀, b⟩ := a
      cases b
      · -- the letter `x_{i₀}⁻¹`
        have hq : (MonoidAlgebra.single (q * (qof Nsub i₀)⁻¹) (1 : ℤ))
            = (MonoidAlgebra.single q (1 : ℤ)) *
              proj Nsub (grp (FreeGroup.of i₀)⁻¹) := by
          rw [proj_grp, qgrp, QuotientGroup.mk_inv, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp only [Bool.false_eq_true, if_false, map_add, map_neg]
        rw [ih]
        funext i
        rw [Pi.add_apply, Pi.neg_apply, coords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = i₀
        · subst h
          rw [Pi.single_eq_same, fox_of, if_pos rfl, map_one, mul_one]
        · rw [Pi.single_eq_of_ne h, fox_of, if_neg h, map_zero, mul_zero, neg_zero]
      · -- the letter `x_{i₀}`
        have hq : (MonoidAlgebra.single (q * qof Nsub i₀) (1 : ℤ))
            = (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
              proj Nsub (grp (FreeGroup.of i₀)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp only [if_true, map_add]
        rw [ih]
        funext i
        rw [Pi.add_apply, coords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = i₀
        · subst h
          rw [Pi.single_eq_same, fox_of, if_pos rfl, map_one, mul_one]
        · rw [Pi.single_eq_of_ne h, fox_of, if_neg h, map_zero, mul_zero]

variable (hρ : ∀ j, ρ j ∈ Nsub)

/-! ### The cellular chain complex of the cover is the Fox complex -/

include hρ in
/-- `∂₂` of the cover complex is the Fox boundary `∂₂(e_j) = (∂r_j/∂x_i)_i`. -/
theorem coverComplex_bdry2 u :
    _root_.FiniteChains.bdry2 Nsub ρ (coords Nsub J u)
      = coords Nsub α (Comb.bdry2 (coverComplex Nsub ρ hρ) u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, _root_.FiniteChains.bdry2_zero, map_zero, map_zero]
  | add u₁ u₂ h₁ h₂ =>
      rw [map_add, _root_.FiniteChains.bdry2_add, h₁, h₂, map_add, ← map_add]
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [coords_single, bdry2_single, map_smul, coords_pathChain_liftPath, FreeGroup.mk_toWord]
      funext i
      show ∑ j' : J, (Pi.single j (MonoidAlgebra.single q n) : J → CoverRing Nsub) j' *
          proj Nsub (fox i (ρ j')) = _
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [Pi.single_eq_of_ne h])
        fun h => absurd (Finset.mem_univ j) h]
      simp only [Pi.single_eq_same, Pi.smul_apply]
      rw [show (MonoidAlgebra.single q n)
          = n • (MonoidAlgebra.single q (1 : ℤ)) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc]

/-! ### Acyclicity of the cover -/
/-! ### The cover is connected -/
/-! ### The covering map and the deck action -/

/-- The projection of the cover onto the presentation complex. -/
def coverProj : Hom (coverComplex Nsub ρ hρ) (presComplex ρ) where
  onV _ := PUnit.unit
  onE e := e.2
  onF f := f.2
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (map_liftPath (FreeGroup.toWord (ρ f.2)) f.1).symm

end FiniteChains.Comb

namespace FiniteChains

section

open MonoidAlgebra

/-! ### The Hurewicz input for a presented complex is a theorem -/
/-! ### Transport of the lifting property along isomorphisms -/

/-- `LiftsMod` transfers along additive isomorphisms intertwining the two maps. -/
theorem liftsMod_of_addEquiv {U V U' V' : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V'] f f'
    (eU : U ≃+ U') (eV : V ≃+ V') (hcomm : ∀ u, f' (eU u) = eV (f u)) n
    (h : LiftsMod f n) : LiftsMod f' n := by
  intro u' ⟨w', hw'⟩
  obtain ⟨u, rfl⟩ : ∃ u, eU u = u' := ⟨eU.symm u', eU.apply_symm_apply u'⟩
  have hfu : eV (f u) = n • w' := by simp_all
  have : f u = n • eV.symm w' := by
    apply eV.injective
    rw [hfu, map_nsmul, eV.apply_symm_apply]
  obtain ⟨u₀, hu₀⟩ := h u ⟨eV.symm w', this⟩
  exact ⟨eU u₀, by rw [hu₀, map_nsmul]⟩

/-! ### A torsion-freeness criterion -/

/-- If, in a normal subgroup `N`, a power of an element lying in `[N, N]` forces the element
itself into `[N, N]`, then the abelian group `N/[N, N]` is torsion free. -/
theorem isMulTorsionFree_map_commutator_of_pow {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hkey : ∀ g ∈ N, ∀ n : ℕ, n ≠ 0 → g ^ n ∈ ⁅N, N⁆ → g ∈ ⁅N, N⁆) :
    IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  haveI hcomm :=
    isMulCommutative_map_commutator N
  constructor
  intro n hn a b hab
  have hab' : a ^ n = b ^ n := hab
  have hcab : Commute a b⁻¹ := hcomm.is_comm.comm a b⁻¹
  have hone : (a * b⁻¹) ^ n = 1 := by
    rw [hcab.mul_pow, hab', inv_pow, mul_inv_cancel]
  obtain ⟨z, hz, hzeq⟩ := (a * b⁻¹).2
  have hzn : z ^ n ∈ ⁅N, N⁆ := by
    have hz1 : (QuotientGroup.mk' ⁅N, N⁆) (z ^ n) = 1 := by
      rw [map_pow, hzeq]
      exact congrArg Subtype.val hone
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hz1
  have hzmem := hkey z hz n hn hzn
  have hab1 : (a * b⁻¹) = 1 := by
    apply Subtype.ext
    erw [Subgroup.coe_one, ← hzeq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hzmem
  exact mul_inv_eq_one.1 hab1

variable {α : Type*} [Fintype α] [DecidableEq α] {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-! ### The presented complex -/

/-- The relator subgroup `R = ⟪r_1, …, r_m⟫ ◁ F`. -/
def relSub := Subgroup.normalClosure (Set.range ρ)

instance relSub_normal : (relSub ρ).Normal := Subgroup.normalClosure_normal

/-- The fundamental group `G = π₁(K) = F/R` of the presented complex. -/
abbrev PresGroup := FreeGroup α ⧸ relSub ρ

/-- The Fox boundary matrix of the presentation, read in `ℤ[G]`. -/
def foxMatrixPres i j :=
  quotRingHom ℤ (relSub ρ) (fox i (ρ j))

omit [Fintype α] [Fintype J] in
theorem foxMatrixPres_col_finite j : {i : α | foxMatrixPres ρ i j ≠ 0}.Finite :=
  (fox_generator_support_finite (ρ j)).subset (by
    intro i hi
    by_contra hz
    simp only [Set.mem_setOf_eq, not_not] at hz
    exact hi (by simp only [foxMatrixPres, hz, map_zero]))

section
variable (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)

/-- The normal subgroup `N = Ñ/R ◁ G` attached to `Ñ ◁ F`. -/
def presSub := Nt.map (QuotientGroup.mk' (relSub ρ))

instance presSub_normal : (presSub ρ Nt).Normal :=
  Subgroup.Normal.map ‹Nt.Normal› _ (QuotientGroup.mk'_surjective _)

/-- The identification `G/N ≅ F/Ñ` of the deck group of the cover. -/
def quotQuotEquivPres :=
  QuotientGroup.quotientQuotientEquivQuotient (relSub ρ) Nt hR

omit [Fintype α] [DecidableEq α] [Fintype J] in
theorem quotQuotEquivPres_mk w :
    quotQuotEquivPres ρ Nt hR
        (QuotientGroup.mk (QuotientGroup.mk w : PresGroup ρ))
      = (QuotientGroup.mk w) :=
  (MulEquiv.eq_symm_apply (quotQuotEquivPres ρ Nt hR)).mp rfl

/-- The induced isomorphism of group rings `ℤ[G/N] ≅ ℤ[F/Ñ]`. -/
def ringEquivPres :=
  MonoidAlgebra.domCongr ℤ ℤ (quotQuotEquivPres ρ Nt hR)

omit [Fintype α] [DecidableEq α] [Fintype J] in
/-- The reduction of the group ring of the free group to `ℤ[F/Ñ]` factors through the two
successive quotients. -/
theorem ringEquivPres_quot x :
    ringEquivPres ρ Nt hR (quotRingHom ℤ (presSub ρ Nt) (quotRingHom ℤ (relSub ρ) x))
      = proj Nt x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | single g n =>
      rw [quotRingHom_single, quotRingHom_single, proj_single]
      erw [MonoidAlgebra.domCongr_single, quotQuotEquivPres_mk]

end

/-! ### The Cockcroft property of a presentation complex -/

/-- The augmentation `ℤ[G] → ℤ` of the group ring of the presented group. -/
abbrev augPres := augQ (relSub ρ)

/-- The entries `M_{ij}` of the exponent-sum matrix of the presentation: the exponent sum of
`x_i` in the relator `r_j`. -/
def expEntry i j := Multiplicative.toAdd (expSum i (ρ j))

omit [Fintype α] [Fintype J] in
/-- Augmenting the Fox matrix gives the exponent-sum matrix. -/
theorem augPres_foxMatrixPres i j :
    augPres ρ (foxMatrixPres ρ i j) = expEntry ρ i j := by
  have h : foxMatrixPres ρ i j = proj (relSub ρ) (fox i (ρ j)) := rfl
  simp_all [augQ_proj, aug_fox, expEntry]

/-- A **Fox cycle**: an element of `π₂` of the presentation complex, in the coordinates of
`RequestProject/UniversalCoverPi2.lean`. -/
def IsFoxCycle (v : J → MonoidAlgebra ℤ (PresGroup ρ)) :=
  ∀ i : α, ∑ j, v j * foxMatrixPres ρ i j = 0

/-- **The Cockcroft property.**  The Hurewicz map of the presentation complex is zero: every
Fox cycle (i.e. every element of `π₂`) has zero augmentation in every coordinate. -/
def IsCockcroft :=
  ∀ v : J → MonoidAlgebra ℤ (PresGroup ρ), IsFoxCycle ρ v → ∀ j, augPres ρ (v j) = 0

end

variable {α : Type*} [DecidableEq α]

/-! Finitely supported Fox calculus for arbitrary generator sets. -/

def foxGradient (w : FreeGroup α) :=
  Finsupp.ofSupportFinite (fun i => fox i w) (fox_generator_support_finite w)

@[simp] theorem foxGradient_apply w (i : α) :
    foxGradient w i = fox i w := rfl

@[simp] theorem foxGradient_one : foxGradient (1 : FreeGroup α) = 0 := by
  ext i
  simp

@[simp] theorem foxGradient_of (i : α) :
    foxGradient (FreeGroup.of i) = Finsupp.single i 1 := by
  ext j
  simp [fox_of, Finsupp.single_apply, eq_comm]

theorem foxGradient_mul (a b : FreeGroup α) :
    foxGradient (a * b) = foxGradient a + grp a • foxGradient b := by
  ext i
  simp [fox_mul]

theorem foxGradient_inv (a : FreeGroup α) :
    foxGradient a⁻¹ = -(grp a⁻¹ • foxGradient a) := by
  ext i
  simp [fox_inv]

def freeFirstBoundary :
    (α →₀ FreeGroupRing α) →ₗ[FreeGroupRing α] FreeGroupRing α :=
  Finsupp.linearCombination _ fun i => grp (FreeGroup.of i) - 1

/-- The fundamental Fox identity without a finite-generator hypothesis. -/
theorem fox_fundamental_finsupp (w : FreeGroup α) :
    freeFirstBoundary (foxGradient w) = grp w - 1 := by
  induction w using FreeGroup.induction_on <;> simp_all [freeFirstBoundary, foxGradient_inv, map_neg, map_smul, mul_sub, grp_inv_mul_grp, mul_one, foxGradient_mul, map_add, grp_mul]

variable (N : Subgroup (FreeGroup α)) [N.Normal]

def coverFoxGradient w :=
  (foxGradient w).mapRange (proj N) (map_zero _)

def coverFirstBoundary :
    (α →₀ CoverRing N) →ₗ[CoverRing N] CoverRing N :=
  Finsupp.linearCombination _ fun i => qgrp N (FreeGroup.of i) - 1

omit [DecidableEq α] in
/-- Projection of the group ring commutes with the finitely supported first boundary. -/
theorem coverFirstBoundary_mapRange c :
    coverFirstBoundary N (c.mapRange (proj N) (map_zero _)) =
      proj N (freeFirstBoundary c) := by
  simp only [coverFirstBoundary, freeFirstBoundary, Finsupp.linearCombination_apply,
    smul_eq_mul]
  rw [Finsupp.sum_mapRange_index fun i => zero_mul _, map_finsuppSum]
  apply Finsupp.sum_congr
  intro i ci
  simp only [map_mul, map_sub, map_one, proj_grp]

theorem coverFirstBoundary_gradient w :
    coverFirstBoundary N (coverFoxGradient N w) = qgrp N w - 1 := by
  rw [coverFoxGradient, coverFirstBoundary_mapRange, fox_fundamental_finsupp,
    map_sub, proj_grp, map_one]

theorem coverFoxGradient_isCycle {w : FreeGroup α} (hw : w ∈ N) :
    coverFirstBoundary N (coverFoxGradient N w) = 0 := by
  simp_all [coverFirstBoundary_gradient, qgrp_eq_one_of_mem]

def coverSecondBoundary {J : Type*} (ρ : J → FreeGroup α) :
    (J →₀ CoverRing N) →ₗ[CoverRing N] (α →₀ CoverRing N) :=
  Finsupp.linearCombination _ fun j => coverFoxGradient N (ρ j)

/-- The finitely supported cover boundaries form a chain complex, with no finite-cell
assumptions on either the generators or relators. -/
theorem coverFirstBoundary_coverSecondBoundary {J : Type*} ρ
    (hρ : ∀ j, ρ j ∈ N) (c : J →₀ CoverRing N) :
    coverFirstBoundary N (coverSecondBoundary N ρ c) = 0 := by
  simp_all [coverSecondBoundary, Finsupp.linearCombination_apply, map_finsuppSum, map_smul, coverFoxGradient_isCycle, smul_zero]

end FiniteChains

namespace FiniteChains.Comb.SpanningTree

variable {K : Complex2.{u}} (T : SpanningTree K)

/-! ### The presentation of `π₁` read off a spanning tree -/
/-! ### The word spelled by an edge path -/

/-- The edges of `K` outside the spanning tree: the generators of the presentation. -/
abbrev NonTree (T : SpanningTree K) := {e : K.E // ¬ T.isTree e}

open Classical in
/-- The letter contributed by an oriented edge: nothing for a tree edge, the generator (or its
inverse) for an edge outside the tree. -/
def germWord (g : K.E × Bool) :=
  if h : T.isTree g.1 then 1 else
    if g.2 then FreeGroup.of ⟨g.1, h⟩ else (FreeGroup.of (⟨g.1, h⟩ : NonTree T))⁻¹

/-- The word in the non-tree edges spelled by an edge path. -/
def pathWord (l : List (K.E × Bool)) :=
  (l.map (germWord T)).prod

/-- The relator of a two-cell: the word spelled by its attaching path. -/
def treeRel f := pathWord T (K.att f)

@[simp] theorem pathWord_nil : pathWord T [] = 1 := rfl

theorem pathWord_cons g l :
    pathWord T (g :: l) = germWord T g * pathWord T l := by
  simp [pathWord]

theorem pathWord_append l l' :
    pathWord T (l ++ l') = pathWord T l * pathWord T l' := by
  simp [pathWord]

theorem germWord_revGerm g :
    germWord T (revGerm g) = (germWord T g)⁻¹ := by
  obtain ⟨e, b⟩ := g
  by_cases h : T.isTree e <;> · cases b <;> simp [germWord, revGerm, h]

theorem pathWord_revPath l :
    pathWord T (revPath l) = (pathWord T l)⁻¹ := by
  induction l <;> simp_all [revPath, revPath_cons, pathWord_append, pathWord_cons, germWord_revGerm, pathWord]

theorem germWord_of_isTree {g : K.E × Bool} (h : T.isTree g.1) : germWord T g = 1 := by
  simp_all [germWord]

theorem pathWord_eq_one_of_tree {l : List (K.E × Bool)} (hl : ∀ g ∈ l, T.isTree g.1) :
    pathWord T l = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
      rw [pathWord_cons, germWord_of_isTree T (hl g (by simp)), one_mul]
      simp_all

/-- Tree paths spell the empty word. -/
@[simp] theorem pathWord_treePath a : pathWord T (T.treePath a) = 1 :=
  pathWord_eq_one_of_tree T fun _ hg => T.isTree_of_mem_treePath a hg

/-! ### From edge loops to the presented group -/

/-- The class of the word spelled by an edge path, in the presented group. -/
def wordClass (l : List (K.E × Bool)) : PresGroup (treeRel T) :=
  QuotientGroup.mk (pathWord T l)

theorem wordClass_append l l' :
    wordClass T (l ++ l') = wordClass T l * wordClass T l' := by
  unfold wordClass
  rw [pathWord_append, QuotientGroup.mk_mul]

theorem wordClass_att f : wordClass T (K.att f) = 1 := by
  rw [show wordClass T (K.att f) = QuotientGroup.mk (treeRel T f) from rfl,
    QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨f, rfl⟩

theorem wordClass_cancels {l l' : List (K.E × Bool)} (h : Cancels K l l') :
    wordClass T l = wordClass T l' := by
  rcases h with ⟨p, q, g, hl, hl'⟩ | ⟨p, q, f, hl, hl'⟩
  · subst hl; subst hl'
    rw [wordClass_append, wordClass_append]
    congr 1
    show QuotientGroup.mk (pathWord T (g :: revGerm g :: q)) = QuotientGroup.mk (pathWord T q)
    simp [pathWord_cons, germWord_revGerm]
  · simp_all [wordClass_append, wordClass_att]

theorem wordClass_htpy {a b : K.V} {l l' : List (K.E × Bool)} (h : Htpy K a b l l') :
    wordClass T l = wordClass T l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (wordClass_cancels T hs.2.2)
      · exact ih.trans (wordClass_cancels T hs.2.2).symm

/-- The homomorphism `π₁(K) → ⟨E ∖ T | r⟩` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 K T.root →* PresGroup (treeRel T) where
  toFun := Quotient.lift (fun p => wordClass T p.1) fun _ _ h => wordClass_htpy T h
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact wordClass_append T p.1 q.1

/-! ### From the presented group to edge loops -/

/-- The loop obtained from a path by prefixing and suffixing tree paths. -/
def conjPath l a b :=
  T.treePath a ++ l ++ revPath (T.treePath b)

theorem conjPath_isLoop {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) :
    IsPath K.src K.tgt (conjPath T l a b) T.root T.root :=
  isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hl⟩,
    isPath_revPath (T.treePath_isPath b)⟩

/-- The class in `π₁(K, root)` of a path, conjugated into a loop by the tree paths. -/
def loopOf {l : List (K.E × Bool)} {a b : K.V}
    hl :=
  Pi1.mk ⟨conjPath T l a b, conjPath_isLoop T hl⟩

@[simp] theorem loopOf_nil a :
    loopOf T (l := []) (b := a) rfl = 1 := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T [] a a) []
  simpa [conjPath] using htpy_append_revPath (T.treePath_isPath a)

/-- Concatenation of paths corresponds to multiplication of their classes. -/
theorem loopOf_mul {p q : List (K.E × Bool)} {a m b : K.V}
    (hp : IsPath K.src K.tgt p a m) (hq : IsPath K.src K.tgt q m b) :
    loopOf T hp * loopOf T hq = loopOf T (hp.append hq) := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T p a m ++ conjPath T q m b) (conjPath T (p ++ q) a b)
  have hcancel :=
    htpy_revPath_append (T.treePath_isPath m)
  have hleft :=
    isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hp⟩
  have hright :=
    isPath_append_iff.mpr ⟨b, hq, isPath_revPath (T.treePath_isPath b)⟩
  have hmain := hcancel.congr_append hleft hright
  simp_all [conjPath]

/-- Reversing a path inverts its class. -/
theorem loopOf_rev {l : List (K.E × Bool)} {a b : K.V} (hl : IsPath K.src K.tgt l a b) :
    loopOf T (isPath_revPath hl) = (loopOf T hl)⁻¹ := by
  refine Quotient.sound ?_
  simp [conjPath, revPath_append, revPath_revPath]

/-- `loopOf` depends only on the path and its endpoints. -/
theorem loopOf_eq {l l' : List (K.E × Bool)} {a b a' b' : K.V}
    (hl : IsPath K.src K.tgt l a b) (hl' : IsPath K.src K.tgt l' a' b')
    (hll : l = l') (ha : a = a') (hb : b = b') : loopOf T hl = loopOf T hl' := by
  simp_all

/-- The loop of a single non-tree edge: the generator of the presentation. -/
def genLoop (e : NonTree T) :=
  loopOf T (isPath_single (e, true))

/-- The homomorphism from the free group on the non-tree edges to `π₁(K)`. -/
def freeToPi1 :=
  FreeGroup.lift (genLoop T)

@[simp] theorem freeToPi1_of e :
    freeToPi1 T (FreeGroup.of e) = genLoop T e := by
  simp [freeToPi1]

/-- A tree edge, traversed from the vertex towards the root, gives the trivial class. -/
theorem loopOf_up {a : K.V} ha :
    loopOf T (isPath_single (T.up a ha)) = 1 := by
  set u := T.up a ha with hu
  set m := T.parent a ha with hm
  have hsrc : germSrc K.src K.tgt u = a := T.up_src a ha
  have htgt : germTgt K.src K.tgt u = m := rfl
  have hpar : T.treePath a = T.treePath m ++ [revGerm u] := T.treePath_of_ne ha
  refine Quotient.sound ?_
  show Htpy K T.root T.root
    (conjPath T [u] (germSrc K.src K.tgt u) (germTgt K.src K.tgt u)) []
  have hrw : conjPath T [u] (germSrc K.src K.tgt u) (germTgt K.src K.tgt u) =
      (T.treePath m ++ [revGerm u, u]) ++ revPath (T.treePath m) := by
    simp [conjPath, hsrc, htgt, hpar]
  rw [hrw]
  have hpath : IsPath K.src K.tgt [revGerm u, u] m m := by
    simp_all
  have hstep : Htpy K m m [revGerm u, u] [] := by
    refine Htpy.of_step ⟨hpath, rfl, Or.inl ⟨[], [], revGerm u, ?_, rfl⟩⟩
    simp
  have hbig := hstep.congr_append (T.treePath_isPath m) (isPath_revPath (T.treePath_isPath m))
  refine hbig.trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath m)

/-- A tree edge, traversed in either direction, gives the trivial class. -/
theorem loopOf_single_eq_one_of_isTree {g : K.E × Bool} (hg : T.isTree g.1) :
    loopOf T (isPath_single g) = 1 := by
  obtain ⟨a, ha, hae⟩ := (T.isTree_iff g.1).1 hg
  by_cases hb : g.2 = (T.up a ha).2
  · have hgeq := Prod.ext hae.symm hb
    subst hgeq
    exact loopOf_up T ha
  · have hgeq : g = revGerm (T.up a ha) := by
      refine Prod.ext hae.symm ?_
      show g.2 = !(T.up a ha).2
      grind
    subst hgeq
    have h := loopOf_rev T (isPath_single (T.up a ha))
    simp_all [loopOf_up]

theorem freeToPi1_germWord g :
    freeToPi1 T (germWord T g) = loopOf T (isPath_single g) := by
  by_cases h : T.isTree g.1
  · simp_all [germWord_of_isTree, loopOf_single_eq_one_of_isTree]
  · obtain ⟨e, b⟩ := g
    cases b
    · have hgw : germWord T (e, false) = (FreeGroup.of ⟨e, h⟩)⁻¹ := by
        simp_all [germWord]
      rw [hgw, map_inv, freeToPi1_of, genLoop]
      have h1 := loopOf_rev T (isPath_single (e, true))
      simp_all
    · simp_all [germWord, freeToPi1_of, genLoop]

/-- **The image of an arbitrary edge path**: the free group element it spells is sent to the
class of the path, conjugated into a loop by the tree paths. -/
theorem freeToPi1_pathWord {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) :
    freeToPi1 T (pathWord T l) = loopOf T hl := by
  induction l generalizing a with
  | nil =>
      cases hl <;> simp
  | cons g l ih =>
      obtain ⟨ha, hrest⟩ := hl
      subst ha
      rw [pathWord_cons, map_mul, freeToPi1_germWord, ih]
      exact loopOf_mul T (isPath_single g) hrest

theorem freeToPi1_treeRel f : freeToPi1 T (treeRel T f) = 1 := by
  have hf := K.att_isLoop f
  rw [show treeRel T f = pathWord T (K.att f) from rfl, freeToPi1_pathWord T hf]
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T (K.att f) (K.base f) (K.base f)) []
  have hstep : Htpy K (K.base f) (K.base f) (K.att f) [] :=
    Htpy.of_step ⟨hf, rfl, Or.inr ⟨[], [], f, by simp, rfl⟩⟩
  have hbig := hstep.congr_append (T.treePath_isPath (K.base f))
    (isPath_revPath (T.treePath_isPath (K.base f)))
  rw [conjPath]
  refine hbig.trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath (K.base f))

theorem relSub_le_ker_freeToPi1 : relSub (treeRel T) ≤ (freeToPi1 T).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨f, rfl⟩
  exact freeToPi1_treeRel T f

/-- The homomorphism `⟨E ∖ T | r⟩ → π₁(K)`. -/
def presToPi1 :=
  QuotientGroup.lift (relSub (treeRel T)) (freeToPi1 T)
    fun _ hx => relSub_le_ker_freeToPi1 T hx

@[simp] theorem presToPi1_mk w :
    presToPi1 T (QuotientGroup.mk w) = freeToPi1 T w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres x : presToPi1 T (pi1ToPres T x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 T (wordClass T l) = Pi1.mk ⟨l, hl⟩
      rw [show wordClass T l = QuotientGroup.mk (pathWord T l) from rfl, presToPi1_mk,
        freeToPi1_pathWord T hl]
      refine Quotient.sound ?_
      simp [conjPath]

theorem pi1ToPres_presToPi1 g :
    pi1ToPres T (presToPi1 T g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk]
      induction w using FreeGroup.induction_on with
      | one => simp
      | of e =>
          rw [freeToPi1_of, genLoop]
          show wordClass T (conjPath T [(e, true)] ..) = _
          rw [conjPath, wordClass_append, wordClass_append]
          have h1 : wordClass T (T.treePath (germSrc K.src K.tgt (e, true))) = 1 := by
            simp [wordClass]
          have h2 : wordClass T
              (revPath (T.treePath (germTgt K.src K.tgt (e, true)))) = 1 := by
            simp [wordClass, pathWord_revPath]
          rw [h1, h2, one_mul, mul_one]
          show QuotientGroup.mk (pathWord T [(e, true)]) = _
          grind [pathWord, germWord]
      | inv_of e ih =>
          simp_all
      | mul x y hx hy =>
          simp_all

/-- **The fundamental group of a two-complex is presented by the non-tree edges and the
attaching words.**  For any spanning tree `T` of the one-skeleton, `π₁(K, root)` is isomorphic
to `⟨E ∖ T | the attaching words of the two-cells, with the tree letters deleted⟩`. -/
def pi1EquivPres : Pi1 K T.root ≃* PresGroup (treeRel T) where
  toFun := pi1ToPres T
  invFun := presToPi1 T
  left_inv := presToPi1_pi1ToPres T
  right_inv := pi1ToPres_presToPi1 T
  map_mul' := (pi1ToPres T).map_mul

variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-! ### The cover of a two-complex attached to a normal subgroup of the collapsed presentation -/

/-- The deck group of the cover: the presented group of the collapse modulo `N`. -/
abbrev CovQ := FreeGroup (NonTree T) ⧸ N

/-- The translation of the cover attached to an oriented edge: trivial for a tree edge, the
class of the generator otherwise. -/
def germQ (g : K.E × Bool) : CovQ T N := QuotientGroup.mk (germWord T g)

/-- The translation attached to an edge path. -/
def wordQ (p : List (K.E × Bool)) : CovQ T N :=
  QuotientGroup.mk (pathWord T p)

variable {T N}

@[simp] theorem wordQ_nil : wordQ T N [] = 1 := rfl

theorem wordQ_cons g p :
    wordQ T N (g :: p) = germQ T N g * wordQ T N p := rfl

theorem wordQ_append p p' :
    wordQ T N (p ++ p') = wordQ T N p * wordQ T N p' := by
  unfold wordQ
  rw [pathWord_append, QuotientGroup.mk_mul]

theorem germQ_revGerm g : germQ T N (revGerm g) = (germQ T N g)⁻¹ := by
  unfold germQ
  rw [germWord_revGerm, QuotientGroup.mk_inv]

theorem germQ_false_eq_inv e :
    germQ T N (e, false) = (germQ T N (e, true))⁻¹ := germQ_revGerm (e, true)

theorem germQ_false_mul_true e :
    germQ T N (e, false) * germQ T N (e, true) = 1 := by
  simp [germQ_false_eq_inv]

@[simp] theorem wordQ_treePath a : wordQ T N (T.treePath a) = 1 := by
  simp [wordQ, pathWord_treePath]

variable (T N)

/-! ### The vertices, the edges and their endpoints -/

/-- The source of an edge of the cover. -/
def covSrc (x : CovQ T N × K.E) := (x.1, K.src x.2)

/-- The target of an edge of the cover. -/
def covTgt (x : CovQ T N × K.E) :=
  (x.1 * germQ T N (x.2, true), K.tgt x.2)

/-- The lift at the vertex `q` of an oriented edge of `K`. -/
def liftGerm q (g : K.E × Bool) :=
  if g.2 then ((q, g.1), true) else ((q * germQ T N g, g.1), false)

/-- The lift at the vertex `q` of an edge path of `K`. -/
def liftK : List (K.E × Bool) → CovQ T N → List ((CovQ T N × K.E) × Bool)
  | [], _ => []
  | g :: L, q => liftGerm T N q g :: liftK L (q * germQ T N g)

variable {T N}

@[simp] theorem liftK_cons g L q :
    liftK T N (g :: L) q = liftGerm T N q g :: liftK T N L (q * germQ T N g) := rfl

@[simp] theorem liftGerm_fst_snd q g :
    ((liftGerm T N q g).1.2, (liftGerm T N q g).2) = g := by
  grind [liftGerm]

theorem germSrc_liftGerm q g :
    germSrc (covSrc T N) (covTgt T N) (liftGerm T N q g) = (q, germSrc K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b
  · show covTgt T N (q * germQ T N (e, false), e) = (q, K.tgt e)
    show (q * germQ T N (e, false) * germQ T N (e, true), K.tgt e) = (q, K.tgt e)
    rw [mul_assoc, germQ_false_mul_true, mul_one]
  · rfl

theorem germTgt_liftGerm q g :
    germTgt (covSrc T N) (covTgt T N) (liftGerm T N q g) =
      (q * germQ T N g, germTgt K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b <;> rfl

/-- The projection of a lifted path is the path itself. -/
theorem map_liftK L q :
    (liftK T N L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons g L ih => simp [ih]

/-- The lift at `q` of a path from `a` to `b` is a path from `(q, a)` to `(q · w, b)`, where
`w` is the word spelled by the path. -/
theorem liftK_isPath {L : List (K.E × Bool)} {a b : K.V} (hL : IsPath K.src K.tgt L a b)
    q :
    IsPath (covSrc T N) (covTgt T N) (liftK T N L q) (q, a) (q * wordQ T N L, b) := by
  induction L generalizing a q with
  | nil =>
      have hab := hL
      subst hab
      simp [liftK, wordQ]
  | cons g L ih =>
      obtain ⟨ha, hrest⟩ := hL
      subst ha
      refine ⟨?_, ?_⟩
      · rw [germSrc_liftGerm]
      · grind [germTgt_liftGerm, wordQ_cons]

variable (T N)

/-! ### The cover -/

/-- **The cover of `K` attached to `N ◁ F(E ∖ T)`**: vertices `Q × V`, edges `Q × E`,
two-cells `Q × F`, with the two-cell `(q, f)` attached along the lift at `q` of the attaching
path of `f`. -/
def treeCover (hN : ∀ f, treeRel T f ∈ N) : Complex2 where
  V := CovQ T N × K.V
  E := CovQ T N × K.E
  F := CovQ T N × K.F
  src := covSrc T N
  tgt := covTgt T N
  base f := (f.1, K.base f.2)
  att f := liftK T N (K.att f.2) f.1
  att_isLoop f := by
    have h := liftK_isPath (K.att_isLoop f.2) f.1
    have hw : wordQ T N (K.att f.2) = 1 := by
      erw [QuotientGroup.eq_one_iff]
      exact hN f.2
    simp_all

variable {T N}

@[simp] theorem treeCover_src hN x :
    (treeCover T N hN).src x = covSrc T N x := rfl

@[simp] theorem treeCover_tgt hN x :
    (treeCover T N hN).tgt x = covTgt T N x := rfl

variable (T N)

/-- The projection of the cover onto `K`. -/
def treeCoverProj hN : Hom (treeCover T N hN) K where
  onV x := x.2
  onE x := x.2
  onF x := x.2
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (map_liftK (K.att f.2) f.1).symm

/-! ### The projection is a covering -/
/-! ### The deck action -/
/-! ### Connectedness -/

/-- Every element of the free group on the non-tree edges is spelled by a loop of `K` at the
root. -/
theorem exists_loop_spelling w :
    ∃ p : List (K.E × Bool), IsPath K.src K.tgt p T.root T.root ∧ pathWord T p = w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨[], rfl, rfl⟩
  | of e =>
      refine ⟨conjPath T [(e, true)] (K.src e) (K.tgt e), ?_, ?_⟩
      · exact conjPath_isLoop T (isPath_single _)
      · rw [conjPath, pathWord_append, pathWord_append, pathWord_treePath, pathWord_revPath,
          pathWord_treePath]
        simp [pathWord, germWord, dif_neg e.2]
  | inv_of e ih =>
      obtain ⟨p, hp, hw⟩ := ih
      exact ⟨revPath p, isPath_revPath hp, by rw [pathWord_revPath, hw]⟩
  | mul x y hx hy =>
      obtain ⟨p, hp, hpw⟩ := hx
      obtain ⟨p', hp', hpw'⟩ := hy
      exact ⟨p ++ p', hp.append hp', by rw [pathWord_append, hpw, hpw']⟩

end FiniteChains.Comb.SpanningTree
