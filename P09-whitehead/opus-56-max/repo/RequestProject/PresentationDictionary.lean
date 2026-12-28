module

public import RequestProject.NerveDegree
public import RequestProject.MedianGraphMetric

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains
open MonoidAlgebra
/-!
# The Hurewicz input for a presented complex is a theorem

Let `K` be the two-complex of a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩`, let `F`
be the free group on the generators, `R = ⟪r_1, …, r_m⟫` the relator subgroup and
`G = π₁(K) = F/R`.  The requirements (2.2) of Section 2 are attached to the Fox matrix
`b i j = ∂r_j/∂x_i` read in `ℤ[G]`.

`RequestProject/HurewiczDictionary.lean` proves, for a normal subgroup `Ñ ◁ F` containing
the relators, that the Fox vector of `w ∈ Ñ` is a boundary of the chain complex of the
cover exactly when `w ∈ R·[Ñ, Ñ]`, and deduces that `Ñ/(R·[Ñ, Ñ])` is torsion free as soon
as the Fox boundary is injective modulo every prime.

This file transports that statement across the identification `G/N ≅ F/Ñ`
(`FiniteChains.quotQuotEquivPres`) and obtains the Hurewicz input of Section 2 as a
theorem: for every normal subgroup `N ◁ G` satisfying the requirements (2.2) modulo every
prime, the abelianization `N/[N, N]` is torsion free
(`FiniteChains.isMulTorsionFree_of_foxSatMod_pres`).

Consequently the implication `(1) ⇒ (2)` of Theorem A holds for a presented complex with
only two topological inputs left: the cell data of the chains and the construction of the
cover (`FiniteChains.hasAcyclicRegularCover_of_cellDataMod_pres`).
-/

/-! ### Transport of the lifting property along isomorphisms -/

/-- `LiftsMod` transfers along additive isomorphisms intertwining the two maps. -/
theorem liftsMod_of_addEquiv {U V U' V' : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V'] (f : U →+ V) (f' : U' →+ V')
    (eU : U ≃+ U') (eV : V ≃+ V') (hcomm : ∀ u, f' (eU u) = eV (f u)) (n : ℕ)
    (h : LiftsMod f n) : LiftsMod f' n := by
  intro u' ⟨w', hw'⟩
  obtain ⟨u, rfl⟩ : ∃ u, eU u = u' := ⟨eU.symm u', eU.apply_symm_apply u'⟩
  have : f u = n • eV.symm w' := by
    apply eV.injective
    simp_all
  obtain ⟨u₀, hu₀⟩ := h u ⟨eV.symm w', this⟩ <;> grind

/-! ### A torsion-freeness criterion -/

/-- If, in a normal subgroup `N`, a power of an element lying in `[N, N]` forces the element
itself into `[N, N]`, then the abelian group `N/[N, N]` is torsion free. -/
theorem isMulTorsionFree_map_commutator_of_pow {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hkey : ∀ g ∈ N, ∀ n : ℕ, n ≠ 0 → g ^ n ∈ ⁅N, N⁆ → g ∈ ⁅N, N⁆) :
    IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  constructor
  intro n hn a b hab
  have hab' : a ^ n = b ^ n := hab
  have hcab : Commute a b⁻¹ := (isMulCommutative_map_commutator N).is_comm.comm a b⁻¹
  obtain ⟨z, hz, hzeq⟩ := (a * b⁻¹).2
  have hzmem  := hkey z hz n hn (by
    have hz1 : (QuotientGroup.mk' ⁅N, N⁆) (z ^ n) = 1 := by
      rw [map_pow, hzeq]
      exact congrArg Subtype.val (by
    rw [hcab.mul_pow, hab', inv_pow, mul_inv_cancel] : (a * b⁻¹) ^ n = 1)
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hz1)
  exact mul_inv_eq_one.1 (by
    apply Subtype.ext
    rwa [Subgroup.coe_one, ← hzeq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff])

/-! ### The presented complex -/

variable {α : Type*} [Fintype α] [DecidableEq α] {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-- The relator subgroup `R = ⟪r_1, …, r_m⟫ ◁ F`. -/
def relSub : Subgroup (FreeGroup α) := Subgroup.normalClosure (Set.range ρ)

instance relSub_normal : (relSub ρ).Normal := Subgroup.normalClosure_normal

/-- The fundamental group `G = π₁(K) = F/R` of the presented complex. -/
abbrev PresGroup : Type _ := FreeGroup α ⧸ relSub ρ

/-- The Fox boundary matrix of the presentation, read in `ℤ[G]`. -/
def foxMatrixPres (i : α) (j : J) : MonoidAlgebra ℤ (PresGroup ρ) :=
  quotRingHom ℤ (relSub ρ) (fox i (ρ j))

omit [Fintype α] [Fintype J] in
theorem foxMatrixPres_col_finite (j : J) : {i : α | foxMatrixPres ρ i j ≠ 0}.Finite :=
  (fox_generator_support_finite (ρ j)).subset (by
    grind [foxMatrixPres])

section Subgroups

variable (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)

/-- The normal subgroup `N = Ñ/R ◁ G` attached to `Ñ ◁ F`. -/
def presSub : Subgroup (PresGroup ρ) := Nt.map (QuotientGroup.mk' (relSub ρ))

instance presSub_normal : (presSub ρ Nt).Normal :=
  Subgroup.Normal.map ‹Nt.Normal› _ (QuotientGroup.mk'_surjective _)

/-- The identification `G/N ≅ F/Ñ` of the deck group of the cover. -/
def quotQuotEquivPres :
    (PresGroup ρ ⧸ presSub ρ Nt) ≃* (FreeGroup α ⧸ Nt) :=
  QuotientGroup.quotientQuotientEquivQuotient (relSub ρ) Nt hR

/-- The induced isomorphism of group rings `ℤ[G/N] ≅ ℤ[F/Ñ]`. -/
def ringEquivPres :
    MonoidAlgebra ℤ (PresGroup ρ ⧸ presSub ρ Nt) ≃ₐ[ℤ] MonoidAlgebra ℤ (FreeGroup α ⧸ Nt) :=
  MonoidAlgebra.domCongr ℤ ℤ (quotQuotEquivPres ρ Nt hR)

omit [Fintype α] [DecidableEq α] [Fintype J] in
/-- The reduction of the group ring of the free group to `ℤ[F/Ñ]` factors through the two
successive quotients. -/
theorem ringEquivPres_quot (x : MonoidAlgebra ℤ (FreeGroup α)) :
    ringEquivPres ρ Nt hR (quotRingHom ℤ (presSub ρ Nt) (quotRingHom ℤ (relSub ρ) x))
      = proj Nt x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | single g n =>
      show MonoidAlgebra.domCongr ℤ ℤ _ _ = _
      aesop

end Subgroups

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The Hurewicz dictionary as an explicit isomorphism `H₁(K_N) ≅ N/[N, N]`

`RequestProject/HurewiczDictionary.lean` proves the two membership statements that identify
the first homology of the cover.  Here they are assembled into honest isomorphisms of
groups.

For a presentation `⟨x | ρ⟩` with free group `F`, relator subgroup `R = ⟪ρ⟫`, a normal
subgroup `Ñ ◁ F` containing the relators and cover group `Q = F/Ñ`:

* `FiniteChains.CoverH1` is the first homology `ker ∂₁ / im ∂₂` of the chain complex of the
  cover `K_N`;
* `FiniteChains.coverH1Equiv : (Ñ ⧸ (R·[Ñ, Ñ])) ≃* Multiplicative (H₁(K_N))` — the Crowell
  sequence (surjectivity) plus the Magnus theorem (the kernel);
* `FiniteChains.quotRelCommEquivAbelianization : (Ñ ⧸ (R·[Ñ, Ñ])) ≃* Abelianization N`,
  where `N = Ñ/R ◁ G = F/R`;
* `FiniteChains.coverH1EquivAbelianization : Abelianization N ≃* Multiplicative (H₁(K_N))`,
  the Hurewicz dictionary `H₁(K_N) = N/[N, N]` of Section 2.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-! ### The homology of the chain complex of the cover -/

/-! ### `Ñ/(R·[Ñ, Ñ]) = N/[N, N]` -/

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Cycles lift modulo `m`: a theorem, not a citation

Formula (2.3) modulo `m` was derived in `RequestProject/ChainFormulaMod.lean` from the
property `CycleLiftsMod`, quoted in the paper from Hatcher: in the chain complex of the
universal cover of a stage, a chain whose boundary is divisible by `m` is congruent modulo
`m` to a genuine cycle.

For the two-complex of a finite presentation this is a consequence of what is already
proved here.  Write `C₂ --∂₂--> C₁ --∂₁--> C₀` for the chain complex of the universal cover
(the cover attached to the relator subgroup `R`, with deck group `G = π₁(K)`).  Then
`H₁ = 0` (`FiniteChains.exists_bdry2_preimage`, which for `Ñ = R` needs no hypothesis).
If `∂₂u = m·w` then `m·∂₁w = ∂₁∂₂u = 0`, so `∂₁w = 0` because the group ring is torsion
free, hence `w = ∂₂z` and `u - m·z` is a cycle congruent to `u` modulo `m`.

`FiniteChains.exists_cycle_of_bdry2_nsmul` is this statement in the coordinates used by
`ChainInput`.
-/

variable {β : Type*} [Fintype β] [DecidableEq β]
variable {K : Type*} [Fintype K] [DecidableEq K] (σ : K → FreeGroup β)

omit [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K] in
/-- The relators lie in the relator subgroup. -/
theorem rel_mem_relSub' (j : K) : σ j ∈ relSub σ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

omit [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K] in
/-- A group ring over `ℤ` has no additive torsion. -/
theorem nsmul_eq_zero_iff_of_ne {G : Type*} (m : ℕ) (hm : m ≠ 0) (x : MonoidAlgebra ℤ G) :
    m • x = 0 ↔ x = 0 := by
  all_goals simp_all

end FiniteChains
namespace FiniteChains
/-! Finitely supported Fox calculus for arbitrary generator sets. -/

variable {α : Type*} [DecidableEq α]

def foxGradient (w : FreeGroup α) : α →₀ FreeGroupRing α :=
  Finsupp.ofSupportFinite (fun i => fox i w) (fox_generator_support_finite w)

@[simp] theorem foxGradient_apply (w : FreeGroup α) (i : α) :
    foxGradient w i = fox i w := rfl

@[simp] theorem foxGradient_one : foxGradient (1 : FreeGroup α) = 0 := by
  ext i
  simp

@[simp] theorem foxGradient_of (i : α) :
    foxGradient (FreeGroup.of i) = Finsupp.single i 1 := by
  aesop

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
  Finsupp.linearCombination _ (fun i => grp (FreeGroup.of i) - 1)

/-- The fundamental Fox identity without a finite-generator hypothesis. -/
theorem fox_fundamental_finsupp (w : FreeGroup α) :
    freeFirstBoundary (foxGradient w) = grp w - 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp [freeFirstBoundary]
  | inv_of k hk =>
      rw [foxGradient_inv, map_neg, map_smul, hk]
      change -(_ * (grp _ - 1)) = _
      rw [mul_sub, grp_inv_mul_grp]
      noncomm_ring
  | mul a b ha hb =>
      rw [foxGradient_mul, map_add, map_smul, ha, hb, grp_mul]
      change _ + grp a * _ = _
      noncomm_ring

variable (N : Subgroup (FreeGroup α)) [N.Normal]

def coverFoxGradient (w : FreeGroup α) : α →₀ CoverRing N :=
  (foxGradient w).mapRange (proj N) (map_zero _)

def coverFirstBoundary :
    (α →₀ CoverRing N) →ₗ[CoverRing N] CoverRing N :=
  Finsupp.linearCombination _ (fun i => qgrp N (FreeGroup.of i) - 1)

omit [DecidableEq α] in
/-- Projection of the group ring commutes with the finitely supported first boundary. -/
theorem coverFirstBoundary_mapRange (c : α →₀ FreeGroupRing α) :
    coverFirstBoundary N (c.mapRange (proj N) (map_zero _)) =
      proj N (freeFirstBoundary c) := by
  simp  [coverFirstBoundary, freeFirstBoundary, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_mapRange_index (fun i => zero_mul _), map_finsuppSum]
  apply Finsupp.sum_congr
  intro i ci
  simp  [proj_grp]

theorem coverFirstBoundary_gradient (w : FreeGroup α) :
    coverFirstBoundary N (coverFoxGradient N w) = qgrp N w - 1 := by
  rw [coverFoxGradient, coverFirstBoundary_mapRange, fox_fundamental_finsupp,
    map_sub, proj_grp, map_one]

def coverSecondBoundary {J : Type*} (ρ : J → FreeGroup α) :
    (J →₀ CoverRing N) →ₗ[CoverRing N] (α →₀ CoverRing N) :=
  Finsupp.linearCombination _ (fun j => coverFoxGradient N (ρ j))

/-- The finitely supported cover boundaries form a chain complex, with no finite-cell
assumptions on either the generators or relators. -/
theorem coverFirstBoundary_coverSecondBoundary {J : Type*} (ρ : J → FreeGroup α)
    (hρ : ∀ j, ρ j ∈ N) (c : J →₀ CoverRing N) :
    coverFirstBoundary N (coverSecondBoundary N ρ c) = 0 := by
  rw [coverSecondBoundary, Finsupp.linearCombination_apply, map_finsuppSum]
  change ∑ j ∈ c.support, coverFirstBoundary N (c j • _) = 0
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul, (by
    rw [coverFirstBoundary_gradient, qgrp_eq_one_of_mem N (hρ j), sub_self] : coverFirstBoundary N (coverFoxGradient N (ρ j)) = 0), smul_zero]

end FiniteChains
namespace FiniteChains
/-! The Crowell sequence with finite chains and arbitrary cell-index types. -/

variable {α : Type*} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]

@[simp] theorem coe_coverFoxGradient (w : FreeGroup α) :
    (coverFoxGradient N w : α → CoverRing N) = foxVec N w := rfl

theorem coverFoxGradient_mul {v : FreeGroup α} (hv : v ∈ N) (w : FreeGroup α) :
    coverFoxGradient N (v * w) = coverFoxGradient N v + coverFoxGradient N w := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_mul hv w) i

theorem coverFoxGradient_inv {v : FreeGroup α} (hv : v ∈ N) :
    coverFoxGradient N v⁻¹ = -coverFoxGradient N v := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_inv hv) i

theorem coverFoxGradient_conj {r : FreeGroup α} (hr : r ∈ N) (f : FreeGroup α) :
    coverFoxGradient N (f * r * f⁻¹) = qgrp N f • coverFoxGradient N r := by
  apply Finsupp.ext
  intro i
  simpa  [proj_grp] using congrFun (foxVec_conj hr f) i

@[simp] theorem coverFoxGradient_one : coverFoxGradient N (1 : FreeGroup α) = 0 := by
  aesop

theorem coverFoxGradient_mul' (u v : FreeGroup α) :
    coverFoxGradient N (u * v) = coverFoxGradient N u + qgrp N u • coverFoxGradient N v := by
  ext1 i
  simp [coverFoxGradient, foxGradient_mul, proj_grp]

theorem coverFoxGradient_eq_zero_iff {w : FreeGroup α} (hw : w ∈ N) :
    coverFoxGradient N w = 0 ↔ w ∈ ⁅N, N⁆ := by
  rw [← Subgroup.map_subtype_commutator]
  constructor
  · intro h
    have mem (u : FreeGroup α) : u * (u : FreeGroup α ⧸ N).out⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).1 (by simp)
    let c (n : N) : Additive (Abelianization N) := .ofMul (.of n)
    let ψ u := c ⟨_, mem u⟩
    have hψ (n : N) u : ψ (n * u) = c n + ψ u := by
      rw [← ofMul_mul, ← map_mul]
      simp [ψ, c, (QuotientGroup.eq_one_iff _).2 n.2, mul_assoc]
      rfl
    let φ : (α →₀ CoverRing N) →+ Additive (Abelianization N) :=
      Finsupp.liftAddHom fun a => (Finsupp.liftAddHom fun q =>
        zmultiplesHom _ (ψ (q.out * .of a) - ψ q.out)).comp
          MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    have key v : ∀ u : FreeGroup α, φ (MonoidAlgebra.single (u : FreeGroup α ⧸ N) (1 : ℤ) • coverFoxGradient N v) =
        ψ (u * v) - ψ u := by
      induction v using FreeGroup.induction_on with
      | one => simp
      | of a =>
        intro u
        have h1 := hψ ⟨_, mem u⟩ (u : FreeGroup α ⧸ N).out
        have h2 := hψ ⟨_, mem u⟩ ((u : FreeGroup α ⧸ N).out * .of a)
        simp [mul_assoc] at h1 h2
        simp [φ, coverFoxGradient, h1, h2]
      | inv_of a ih =>
        intro u
        have h := coverFoxGradient_mul' N (.of a)⁻¹ (.of a)
        simp at h
        have := ih (u * (.of a)⁻¹)
        simp at this
        simp [eq_neg_of_add_eq_zero_left h.symm, qgrp, smul_smul, this]
      | mul v w hv hw =>
        intro u
        have := hw (u * v)
        simp [mul_assoc] at this
        simp [coverFoxGradient_mul', hv, qgrp, smul_smul, this]
    have := key w 1
    have h1 := hψ ⟨w, hw⟩ 1
    simp [h] at this h1
    simp [h1] at this
    exact ⟨⟨w, hw⟩, (QuotientGroup.eq_one_iff _).1 this.symm, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact Abelianization.commutator_subset_ker (MonoidHom.mk'
      (fun n : N => Multiplicative.ofAdd (coverFoxGradient N n))
      fun a b => congrArg _ (coverFoxGradient_mul N a.2 b)) hn

variable {J : Type*} (ρ : J → FreeGroup α)

@[simp] theorem coverSecondBoundary_single (j : J) (x : CoverRing N) :
    coverSecondBoundary N ρ (Finsupp.single j x) = x • coverFoxGradient N (ρ j) :=
  Finsupp.linearCombination_single _ x j

/-- The Fox vector of every consequence of the relators is a finite two-boundary. -/
theorem exists_coverSecondBoundary_of_mem_normalClosure (hρ : ∀ j, ρ j ∈ N)
    {w : FreeGroup α} (hw : w ∈ Subgroup.normalClosure (Set.range ρ)) :
    ∃ c : J →₀ CoverRing N, coverSecondBoundary N ρ c = coverFoxGradient N w := by
  classical
  let T : Subgroup (FreeGroup α) :=
    { carrier := {v | v ∈ N ∧ ∃ c : J →₀ CoverRing N,
        coverSecondBoundary N ρ c = coverFoxGradient N v}
      one_mem' := ⟨N.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro v w ⟨hv, c, hc⟩ ⟨hw, d, hd⟩
        exact ⟨N.mul_mem hv hw, c + d, by
          rw [map_add, hc, hd, coverFoxGradient_mul N hv]⟩
      inv_mem' := by
        rintro w ⟨hw, c, hc⟩
        exact ⟨N.inv_mem hw, -c, by grind [coverFoxGradient_inv]⟩ }
  haveI : T.Normal := by
    constructor
    rintro w ⟨hw, c, hc⟩ f
    refine ⟨Subgroup.Normal.conj_mem ‹N.Normal› w hw f, qgrp N f • c, ?_⟩
    rw [map_smul, hc, coverFoxGradient_conj N hw]
  exact ((Subgroup.normalClosure_le_normal (by
    rintro _ ⟨j, rfl⟩
    exact ⟨hρ j, Finsupp.single j 1, by simp⟩ : Set.range ρ ⊆ (T : Set (FreeGroup α)))) hw).2

/-- Every finite two-boundary is the Fox vector of a consequence of the relators. -/
theorem exists_mem_normalClosure_of_coverSecondBoundary (hρ : ∀ j, ρ j ∈ N)
    (c : J →₀ CoverRing N) :
    ∃ w ∈ Subgroup.normalClosure (Set.range ρ),
      coverSecondBoundary N ρ c = coverFoxGradient N w := by
  classical
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  induction c using Finsupp.induction_linear with
  | zero => aesop
  | add c d hc hd =>
      obtain ⟨v, hv, he⟩ := hc
      obtain ⟨w, hw, hf⟩ := hd
      exact ⟨v * w, Subgroup.mul_mem _ hv hw, by
        rw [map_add, he, hf, coverFoxGradient_mul N (hRle hv)]⟩
  | single j x =>
      obtain ⟨w, hw, he⟩ := exists_mem_smul_foxVec hRle
        (Subgroup.subset_normalClosure (Set.mem_range_self j)) x
      refine ⟨w, hw, ?_⟩
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      exact congrFun he i

/-- The integral Hurewicz membership calculation for arbitrary presentations. -/
theorem coverFoxGradient_mem_range_iff (hρ : ∀ j, ρ j ∈ N)
    {w : FreeGroup α} (hw : w ∈ N) :
    (∃ c : J →₀ CoverRing N, coverSecondBoundary N ρ c = coverFoxGradient N w) ↔
      w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆ := by
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr, he⟩ := exists_mem_normalClosure_of_coverSecondBoundary N ρ hρ c
    rw [(by group : w = (w * r⁻¹) * r)]
    exact Subgroup.mul_mem _
      ((le_sup_right : _ ≤ _ ⊔ ⁅N, N⁆) ((coverFoxGradient_eq_zero_iff N (N.mul_mem hw (N.inv_mem (hRle hr)))).mp (by
      rw [coverFoxGradient_mul N hw, coverFoxGradient_inv N (hRle hr), ← hc, ← he]
      simp)))
      ((le_sup_left : _ ≤
        _ ⊔ ⁅N, N⁆) hr)
  · intro hw'
    obtain ⟨r, hr, t, ht, he⟩ := Subgroup.mem_sup_of_normal_right.mp hw'
    obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure N ρ hρ hr
    refine ⟨c, ?_⟩
    rwa [← he, coverFoxGradient_mul N (hRle hr),
      (coverFoxGradient_eq_zero_iff N (Subgroup.commutator_le_left N N ht)).mpr ht, add_zero]

/-- Perfectness of the quotient covering subgroup gives exactness in degree one,
without any finite-presentation restriction. -/
theorem exists_coverSecondBoundary_preimage (hρ : ∀ j, ρ j ∈ N)
    (hperfect : N ≤ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆)
    (c : α →₀ CoverRing N) (hc : coverFirstBoundary N c = 0) :
    ∃ d : J →₀ CoverRing N, coverSecondBoundary N ρ d = c := by
  obtain ⟨w, hw, rfl⟩ := (by
    classical
    let a  := fun i => liftQ N (c i)
    let b  := ∑ i ∈ c.support, a i * (grp (FreeGroup.of i) - 1)
    have hproja : ∀ i, proj N (a i) = c i := fun i => proj_liftQ N _
    have hfoxb : foxProj N b = (c : α → CoverRing N) := by
      funext j
      have hterm : ∀ i, foxLin j (a i * (grp (FreeGroup.of i) - 1)) =
          a i * (if j = i then 1 else 0) := by
        intro i
        rw [foxLin_mul, map_sub, aug_grp, map_one, sub_self,
          zero_smul, map_sub]
        have h1 : foxLin j 1 = 0 := by
          rw [← grp_one, foxLin_grp, fox_one]
        simp_all
      change proj N _ = c j
      dsimp  [b]
      by_cases hj : j ∈ c.support <;> simp_all
    obtain ⟨r, hr, he⟩ := foxProj_mem_foxMod N b (by
      rw [map_sum]
      have he : ∑ i ∈ c.support, proj N (a i * (grp (FreeGroup.of i) - 1)) =
          coverFirstBoundary N c := by
        change _ = ∑ i ∈ c.support, c i * _
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_mul, map_sub, proj_grp, map_one, hproja]
      grind)
    refine ⟨r, hr, ?_⟩
    apply Finsupp.ext
    simp_all : ∃ r ∈ N, c = coverFoxGradient N r)
  exact (coverFoxGradient_mem_range_iff N ρ hρ hw).mpr (hperfect hw)

end FiniteChains
namespace FiniteChains
/-! Integral first homology and its torsion test for arbitrarily many cells. -/

variable {α J : Type*} [DecidableEq α]
  (N : Subgroup (FreeGroup α)) [N.Normal] (ρ : J → FreeGroup α)

end FiniteChains
namespace FiniteChains
section
/-! The necessity dictionary for arbitrary presentations, with finitely supported chains. -/

variable {α J : Type*} [DecidableEq α] (ρ : J → FreeGroup α)
  (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)

include hR in
theorem fs_liftsMod_of_foxSatMod (p : ℕ)
    (h : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) :
    LiftsMod (coverSecondBoundary Nt ρ).toAddMonoidHom p := by
  let E := ringEquivPres ρ Nt hR
  apply liftsMod_of_addEquiv
    (boundaryMapK ℤ _ (foxMatrixPres_col_finite ρ) (presSub ρ Nt))
    (coverSecondBoundary Nt ρ).toAddMonoidHom
    (Finsupp.mapRange.addEquiv E.toAddEquiv) (Finsupp.mapRange.addEquiv E.toAddEquiv)
    ?_ p (liftsMod_of_foxSatMod _ _
      _ p h)
  intro c
  apply Finsupp.ext
  intro i
  exact (by
    classical
    rw [coverSecondBoundary, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun j =>
        zero_smul _ (coverFoxGradient Nt _)), boundaryMapK_apply_coord, map_sum, Finsupp.sum_apply]
    change (∑ j ∈ c.support,
        ringEquivPres ρ Nt hR (c j) * proj Nt (fox i _)) = _
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul]
    congr 1
    exact (ringEquivPres_quot ρ Nt hR _).symm : coverSecondBoundary Nt ρ (c.mapRange (ringEquivPres ρ Nt hR) (map_zero _)) i =
      ringEquivPres ρ Nt hR
        (boundaryMapK ℤ (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt) c i))

include hR in
theorem fs_injective_boundary_of_foxSatMod
    (hmod : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) :
    Function.Injective (coverSecondBoundary Nt ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  refine Finsupp.ext fun j => MonoidAlgebra.coeff_injective (Finsupp.ext fun q => ?_)
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (((u j).coeff q).natAbs + 1)
  obtain ⟨w, rfl⟩ := fs_liftsMod_of_foxSatMod ρ Nt hR p (hmod p h) u ⟨0, by simpa using hu⟩
  refine Int.eq_zero_of_abs_lt_dvd (m := p) ⟨(w j).coeff q, nsmul_eq_mul p ((w j).coeff q)⟩ ?_
  rw [Int.abs_eq_natAbs]
  omega

include hR in
theorem fs_hkey_presSub
    (hmod : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) (hρ : ∀ j, ρ j ∈ Nt) :
    ∀ g ∈ presSub ρ Nt, ∀ n : ℕ, n ≠ 0 →
      g ^ n ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ → g ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ := by
  rintro _ ⟨w, hw, rfl⟩ n hn hpow
  have hcommmap : ⁅presSub ρ Nt, presSub ρ Nt⁆ =
      ⁅Nt, Nt⁆.map (QuotientGroup.mk' _) := by
    rw [presSub, ← Subgroup.map_commutator]
  have hw' := (by
    have he : coverFoxGradient Nt (w ^ n) = n • coverFoxGradient Nt w := by
      simpa using by
        apply Finsupp.ext
        intro i
        exact congrFun (foxVec_zpow hw (n : ℤ)) i
    obtain ⟨c, hc⟩ := (coverFoxGradient_mem_range_iff Nt ρ hρ (Nt.pow_mem hw n)).mpr (by
      have hmem : (QuotientGroup.mk' _) (w ^ n) ∈
          ⁅Nt, Nt⁆.map (QuotientGroup.mk' (relSub ρ)) := by
        grind
      have hh : w ^ n ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
        rwa [← Subgroup.comap_map_eq]
      rw [QuotientGroup.ker_mk', sup_comm] at hh
      exact hh)
    have hr : n • coverFoxGradient Nt w ∈ (coverSecondBoundary Nt ρ).toAddMonoidHom.range :=
      ⟨c, hc.trans he⟩
    have hmem := mem_range_of_nsmul_mem_range (coverSecondBoundary Nt ρ).toAddMonoidHom
      (fun p hp => fs_liftsMod_of_foxSatMod ρ Nt hR p (hmod p hp)) n hn (coverFoxGradient Nt w) hr
    exact (coverFoxGradient_mem_range_iff Nt ρ hρ hw).mp hmem : w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅Nt, Nt⁆)
  have hh : w ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
    rwa [QuotientGroup.ker_mk', sup_comm]
  rw [← Subgroup.comap_map_eq] at hh
  rwa [hcommmap]

section Compactness

/-- The algebraic necessity conclusion for an arbitrary presentation, with the homological
torsion-freeness input discharged by the finitely supported Hurewicz calculation. -/
theorem fs_exists_perfect_normal_of_cellChains
    {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)
    (hchains : HasCellChainsLift (foxMatrixPres ρ)) :
    ∃ N : Subgroup (PresGroup ρ), N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
        FoxSatMod p (foxMatrixPres ρ) v N) ∧ ⁅N, N⁆ = N :=
  exists_perfect_normal_foxSatMod_of_finite_columns _ hchains
    (foxMatrixPres_col_finite ρ) (fun N _ h => by
      let Nt := N.comap (QuotientGroup.mk' _)
      have hR : relSub ρ ≤ Nt := by
        intro r hr
        change _ ∈ N
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff r).mpr hr]
        exact N.one_mem
      have hNeq : presSub ρ Nt = N :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) N
      have hk := fs_hkey_presSub ρ Nt hR (by
        grind) (fun j =>
        hR (Subgroup.subset_normalClosure (Set.mem_range_self j)))
      apply isMulTorsionFree_map_commutator_of_pow N
      grind)

end Compactness

end
end FiniteChains
namespace FiniteChains.Comb
open MonoidAlgebra
section
/-!
# The presentation complex, its covers, and the dictionary with the Fox complex

For a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩` this file builds, inside the
combinatorial world of `RequestProject/CellComplex.lean`:

* `FiniteChains.Comb.presComplex ρ` — the presentation complex `K`: one vertex, one edge
  per generator, one two-cell per relator, attached along the relator word;
* `FiniteChains.Comb.coverComplex ρ Nsub` — for a normal subgroup `Ñ ◁ F` containing the
  relators, the cover `K_N` with deck group `Q = F/Ñ`: vertices `Q`, edges `Q × {x_i}`,
  two-cells `Q × {r_j}` attached along the lift of the relator word;
* `FiniteChains.Comb.coverProj` — the covering map `K_N → K`, which is proved to be a
  combinatorial covering (`coverProj_isCovering`), regular with deck group `Q`
  (`coverProj_isRegular`), with `K_N` connected (`coverComplex_isConnected`).

The **dictionary between topology and algebra** is the content of
`FiniteChains.Comb.coords_pathChain_liftPath`: in the coordinates
`ℤ[cells of K_N] ≅ ℤ[Q]^{cells of K}`, the cellular chain carried by the lift at `q` of a
word `w` is `q · (∂w/∂x_i)_i`, the Fox vector of `w`.  Consequently the cellular chain
complex of `K_N` *is* the Fox complex of `RequestProject/CoverChainComplex.lean`
(`coverComplex_bdry1`, `coverComplex_bdry2`, `coverComplex_augC`), and the algebraic
acyclicity proved there becomes acyclicity of the cover as a two-complex
(`coverComplex_isAcyclic`).

The final statement, `FiniteChains.Comb.presComplex_hasAcyclicRegularCover`, is exactly the
topological input `cover` of Section 2, now a theorem: a perfect normal subgroup satisfying
the requirements (2.2) produces a connected acyclic regular cover of the presentation
complex.
-/

variable {α : Type u} [Fintype α] [DecidableEq α]
variable {J : Type u} [Fintype J] [DecidableEq J]

/-! ### Paths in a complex with one vertex -/

theorem isPath_of_subsingleton {V E : Type*} [Subsingleton V] (src tgt : E → V)
    (p : List (E × Bool)) (a b : V) : IsPath src tgt p a b := by
  induction p generalizing a with
  | nil => exact Subsingleton.elim _ _
  | cons e p ih => exact ⟨Subsingleton.elim _ _, ih _⟩

/-! ### The presentation complex -/

/-- The two-complex of the presentation `⟨x_i | r_j⟩`: one vertex, an edge for every
generator and a two-cell for every relator, attached along the relator word. -/
abbrev presComplex (ρ : J → FreeGroup α) : Complex2.{u} where
  V := PUnit.{u + 1}
  E := α
  F := J
  src _ := PUnit.unit
  tgt _ := PUnit.unit
  base _ := PUnit.unit
  att j := FreeGroup.toWord (ρ j)
  att_isLoop _ := isPath_of_subsingleton _ _ _ _ _

/-! ### The cover attached to a normal subgroup of the free group -/

variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-- The image of a generator in the deck group `Q = F/Ñ`. -/
def qof (i : α) : FreeGroup α ⧸ Nsub := QuotientGroup.mk (FreeGroup.of i)

variable {Nsub}

/-- The lift at the vertex `q` of the edge path spelled by a word. -/
def liftPath : List (α × Bool) → (FreeGroup α ⧸ Nsub) →
    List (((FreeGroup α ⧸ Nsub) × α) × Bool)
  | [], _ => []
  | (i, true) :: L, q => ((q, i), true) :: liftPath L (q * qof Nsub i)
  | (i, false) :: L, q => ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem liftPath_nil (q : FreeGroup α ⧸ Nsub) : liftPath [] q = [] := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem liftPath_cons_true (i : α) (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    liftPath ((i, true) :: L) q = ((q, i), true) :: liftPath L (q * qof Nsub i) := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem liftPath_cons_false (i : α) (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    liftPath ((i, false) :: L) q
      = ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹) := rfl

omit [Fintype α] in
theorem mk_cons_true (i : α) (L : List (α × Bool)) :
    FreeGroup.mk ((i, true) :: L) = FreeGroup.of i * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

omit [Fintype α] in
theorem mk_cons_false (i : α) (L : List (α × Bool)) :
    FreeGroup.mk ((i, false) :: L) = (FreeGroup.of i)⁻¹ * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

omit [Fintype α] [DecidableEq α] in
/-- The projection of the lift of a word is the word itself. -/
theorem map_liftPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    (liftPath L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp_all

variable (Nsub)

omit [Fintype α] in
/-- The lift at `q` of the word `w` is an edge path from `q` to `q · w`. -/
theorem liftPath_isPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    IsPath (fun e : (FreeGroup α ⧸ Nsub) × α => e.1)
      (fun e : (FreeGroup α ⧸ Nsub) × α => e.1 * qof Nsub e.2) (liftPath L q) q
      (q * QuotientGroup.mk (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil =>
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · have hmk : QuotientGroup.mk (FreeGroup.mk ((i, false) :: L))
            = (qof Nsub i)⁻¹ * QuotientGroup.mk (FreeGroup.mk L) := by
          rfl
        refine ⟨?_, ?_⟩
        · simp
        grind [germTgt]
      · have hmk : QuotientGroup.mk (FreeGroup.mk ((i, true) :: L))
            = qof Nsub i * QuotientGroup.mk (FreeGroup.mk L) := by
          rfl
        refine ⟨rfl, ?_⟩
        grind [germTgt]

variable (ρ : J → FreeGroup α)

/-- The cover `K_N` of the presentation complex attached to `Ñ ◁ F`: vertices the deck
group `Q = F/Ñ`, one edge `(q, x_i)` from `q` to `q x_i` for every `q` and every generator,
one two-cell `(q, r_j)` attached along the lift at `q` of the relator `r_j`. -/
abbrev coverComplex (hρ : ∀ j, ρ j ∈ Nsub) : Complex2.{u} where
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
    rwa [(QuotientGroup.eq_one_iff _).2 (hρ f.2), mul_one] at h

variable {Nsub ρ}

/-! ### Coordinates: the cellular chains of the cover as free `ℤ[Q]`-modules -/

variable (Nsub)

/-- The cellular chains on the cells `Q × β` of the cover, read as the free `ℤ[Q]`-module
on `β`. -/
def coords (β : Type u) [Fintype β] [DecidableEq β] :
    (((FreeGroup α ⧸ Nsub) × β) →₀ ℤ) ≃ₗ[ℤ] (β → CoverRing Nsub) :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ Nsub) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ ((FreeGroup α ⧸ Nsub) →₀ ℤ) β).trans
        (LinearEquiv.piCongrRight (fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm))))

variable {Nsub}

omit [Fintype α] [DecidableEq α] [Nsub.Normal] in
/-- The coordinates of a cellular chain: the coefficient of the cell `(q, i)`. -/
theorem coords_apply (β : Type u) [Fintype β] [DecidableEq β]
    (c : ((FreeGroup α ⧸ Nsub) × β) →₀ ℤ) (i : β) (q : FreeGroup α ⧸ Nsub) :
    ((coords Nsub β c) i).coeff q = c (q, i) := by
  rfl

omit [Fintype α] [DecidableEq α] in
theorem coords_single (β : Type u) [Fintype β] [DecidableEq β] (q : FreeGroup α ⧸ Nsub)
    (i : β) (n : ℤ) :
    coords Nsub β (Finsupp.single (q, i) n) = Pi.single i (MonoidAlgebra.single q n) := by
  classical
  funext k
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q' => ?_
  rw [coords_apply, Finsupp.single_apply]
  by_cases h : k = i <;> aesop

/-- **The dictionary between the cellular boundary and the Fox derivative.**  In the
coordinates above, the cellular chain carried by the lift at `q` of the word `w` is the
Fox vector `q · (∂w/∂x_i)_i`. -/
theorem coords_pathChain_liftPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    coords Nsub α (pathChain (liftPath L q))
      = fun i => (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
          proj Nsub (fox i (FreeGroup.mk L)) := by
  classical
  induction L generalizing q with
  | nil =>
      funext i
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp
  | cons a L ih =>
      obtain ⟨i₀, b⟩ := a
      cases b
      · -- the letter `x_{i₀}⁻¹`
        have hq : (MonoidAlgebra.single (q * (qof Nsub i₀)⁻¹) (1 : ℤ) : CoverRing Nsub)
            = (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
              proj Nsub (grp (FreeGroup.of i₀)⁻¹) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp  [map_neg]
        funext i
        rw [Pi.add_apply, coords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg, ← mul_assoc, ← mul_assoc]
        aesop
      · -- the letter `x_{i₀}`
        have hq : (MonoidAlgebra.single (q * qof Nsub i₀) (1 : ℤ) : CoverRing Nsub)
            = (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
              proj Nsub (grp (FreeGroup.of i₀)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp  [map_add]
        funext i
        rw [coords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc]
        aesop

/-! ### The cellular chain complex of the cover is the Fox complex -/

variable (hρ : ∀ j, ρ j ∈ Nsub)

include hρ in
/-- `∂₂` of the cover complex is the Fox boundary `∂₂(e_j) = (∂r_j/∂x_i)_i`. -/
theorem coverComplex_bdry2 (u : ((FreeGroup α ⧸ Nsub) × J) →₀ ℤ) :
    _root_.FiniteChains.bdry2 Nsub ρ (coords Nsub J u)
      = coords Nsub α (Comb.bdry2 (coverComplex Nsub ρ hρ) u) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, _root_.FiniteChains.bdry2_zero, map_zero, map_zero]
  | add u₁ u₂ h₁ h₂ =>
      rw [map_add, _root_.FiniteChains.bdry2_add, h₁, h₂, map_add, ← map_add]
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [coords_single, bdry2_single, map_smul, coords_pathChain_liftPath, FreeGroup.mk_toWord]
      funext i
      show ∑ j' : J, _ = _
      rw [Finset.sum_eq_single j (fun j' _ h => by simp_all)
        (fun h => absurd (Finset.mem_univ j) h)]
      simp only [Pi.single_eq_same, Pi.smul_apply]
      rw [show MonoidAlgebra.single q n
          = n • MonoidAlgebra.single q (1 : ℤ) by
        simp, smul_mul_assoc]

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

/-! ### The topological input of Section 2, as a theorem -/

end
/-!
# The universal cover of a presentation complex and its two-cycles

The two-cells of a presentation complex `K` carry, over the universal cover, the module
`π₂(K) = H₂(K̃) = ker ∂₂`; this is the module the requirements (2.2) and the chain
condition of Theorem A speak about.  In the combinatorial model the universal cover is the
cover attached to the relator subgroup `R = ⟪ρ⟫` (whose deck group is `G = π₁(K) = F/R`),
and this file identifies its two-cycles: a cellular two-chain of `K̃` is a cycle exactly
when its coordinate vector over `ℤ[G]` is killed by the Fox matrix
(`FiniteChains.Comb.univCover_bdry2_eq_zero_iff`).

This is the precise form of the statement "`π₂ = ker ∂₂`" used throughout Section 2: the
condition assumed of a chain of presentation complexes (the inclusions are zero on `π₂`)
is exactly the vanishing of the image of such a cycle.
-/

variable {α : Type u} [Fintype α] [DecidableEq α]
variable {J : Type u} [Fintype J] [DecidableEq J] (ρ : J → FreeGroup α)

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] in
theorem rel_mem_relSub (j : J) : ρ j ∈ relSub ρ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

/-- The universal cover of the presentation complex: the cover attached to the relator
subgroup, with deck group `G = π₁(K)`. -/
abbrev univCover : Complex2.{u} :=
  coverComplex (relSub ρ) ρ (rel_mem_relSub ρ)

/-- **The two-cycles of the universal cover.**  A cellular two-chain of `K̃` is a cycle
exactly when its coordinate vector over `ℤ[G]` is killed by the Fox matrix of the
presentation; that is, `π₂(K) = ker ∂₂` in explicit coordinates. -/
theorem univCover_bdry2_eq_zero_iff (u : ((FreeGroup α ⧸ relSub ρ) × J) →₀ ℤ) :
    Comb.bdry2 (univCover ρ) u = 0 ↔
      ∀ i : α, ∑ j : J, (coords (relSub ρ) J u) j * foxMatrixPres ρ i j = 0 := by
  constructor
  · intro h i
    have := congrFun (by
      rw [coverComplex_bdry2 (rel_mem_relSub ρ), h, map_zero] : _root_.FiniteChains.bdry2 _ ρ (coords _ J u) = 0) i
    exact this
  · intro h
    have h' : _root_.FiniteChains.bdry2 _ ρ (coords _ J u) = 0 := by
      funext i
      aesop
    rw [coverComplex_bdry2 (rel_mem_relSub ρ)] at h'
    simp_all

end FiniteChains.Comb
namespace FiniteChains.Comb
open MonoidAlgebra
/-!
# The condition "the inclusion is zero on `π₂`" in cellular and in Fox coordinates

Condition (1) of Theorem A is topological: for a chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of
two-complexes the inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`.  For a presentation complex
`π₂` is the module of cellular two-cycles of the universal cover
(`FiniteChains.Comb.univCover_bdry2_eq_zero_iff`), and the inclusion of complexes lifts to
the universal covers as the map of two-cells `(q, c) ↦ (Φ q, g c)`, where `Φ` is the map
induced on fundamental groups and `g` is the inclusion of the sets of two-cells.

This file proves that the resulting condition on cellular chains of the universal cover is
*equivalent* to the algebraic condition used in Section 2 (a Fox cycle over `ℤ[π₁(X_r)]`
has zero image in the chain module of `X_{r+1}`):
`FiniteChains.Comb.univCover_zero_pi2_iff`.

Thus the hypothesis carried by `FiniteChains.PresChain` is exactly condition (1) of the
paper, read in the combinatorial model, and nothing more.
-/

variable {α : Type u} [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
variable {Q : Type u} [Group Q] {K : Type u}

omit [DecidableEq α] [Fintype J] [DecidableEq J] in
/-- The same statement in Fox coordinates: the image of a coefficient vector vanishes iff
each coefficient dies in the group ring of the next stage. -/
theorem mapDomain_mapRange_eq_zero_iff (Φ : (FreeGroup α ⧸ Nsub) →* Q) (g : J → K)
    (hg : Function.Injective g) (v : J →₀ CoverRing Nsub) :
    Finsupp.mapDomain g
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v) = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (v j) = 0 := by
  classical
  constructor
  · intro h j
    have := congrArg (fun w  => w j) (by
      refine Finsupp.mapDomain_injective hg ?_
      simp_all : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0)
    trivial
  · intro h
    have h0 : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0 := by
      aesop
    simp_all

variable [Fintype α]

end FiniteChains.Comb
namespace FiniteChains.Comb
open MonoidAlgebra
section
/-! Actual presentation covers with arbitrarily many edges and faces. -/

variable {α J : Type u} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]

def fsCoords (β : Type u) :
    (((FreeGroup α ⧸ N) × β) →₀ ℤ) ≃ₗ[ℤ] (β →₀ CoverRing N) :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ N) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm))

omit [DecidableEq α] in
theorem fsCoords_single (β : Type u) (q : FreeGroup α ⧸ N) (i : β) (n : ℤ) :
    fsCoords N β (Finsupp.single (q, i) n) =
      Finsupp.single i (MonoidAlgebra.single q n : CoverRing N) := by
  simp [fsCoords]

theorem fsCoords_pathChain_liftPath_apply (L : List (α × Bool))
    (q : FreeGroup α ⧸ N) (i : α) :
    fsCoords N α (pathChain (liftPath L q)) i =
      (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (fox i (FreeGroup.mk L)) := by
  classical
  induction L generalizing q with
  | nil =>
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp
  | cons a L ih =>
      obtain ⟨k, b⟩ := a
      cases b
      · have hq : (MonoidAlgebra.single (q * (qof N k)⁻¹) (1 : ℤ) : CoverRing N) =
            (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (grp (FreeGroup.of k)⁻¹) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp  [Finsupp.neg_apply]
        rw [fsCoords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg,
          ← mul_assoc, ← mul_assoc]
        aesop
      · have hq : (MonoidAlgebra.single (q * qof N k) (1 : ℤ) : CoverRing N) =
            (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (grp (FreeGroup.of k)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp  [Finsupp.add_apply]
        rw [fsCoords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc]
        aesop

variable (ρ : J → FreeGroup α) (hρ : ∀ j, ρ j ∈ N)

include hρ in
theorem fs_coverComplex_bdry2 (c : ((FreeGroup α ⧸ N) × J) →₀ ℤ) :
    coverSecondBoundary N ρ (fsCoords N J c) =
      fsCoords N α (bdry2 (coverComplex N ρ hρ) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [fsCoords_single, bdry2_single, map_smul, coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [fsCoords_pathChain_liftPath_apply, FreeGroup.mk_toWord]
      change MonoidAlgebra.single q n * proj N (fox i _) =
        _
      rw [show MonoidAlgebra.single q n =
          n • MonoidAlgebra.single q 1 by
        simp, smul_mul_assoc]

end
end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# The fundamental group of a presentation complex

`RequestProject/CombPi1.lean` defines the edge-path fundamental group `Comb.Pi1` of a
combinatorial two-complex, and `RequestProject/CoverComplex.lean` defines the presentation
complex `Comb.presComplex ρ` of a presentation `⟨x_i | r_j⟩` (one vertex, one edge per
generator, one two-cell per relator).  Everywhere in the project the group of the
presentation is taken to be `FiniteChains.PresGroup ρ = FreeGroup α ⧸ relSub ρ`; this file
proves that this really is the fundamental group of the complex:

`FiniteChains.Comb.pi1PresEquiv : Pi1 (presComplex ρ) PUnit.unit ≃* PresGroup ρ`.

The proof is the usual one, made combinatorial: an edge loop is literally a word in the
generators, homotopies are backtrack cancellations (trivial in the free group) and removals
of attaching words (trivial modulo the normal closure of the relators), and conversely the
free group maps to `π₁` by sending a generator to the corresponding edge loop.
-/

variable {α : Type u} [DecidableEq α] {J : Type u}

/-! ### From edge loops to the presented group -/

section

variable (ρ : J → FreeGroup α)

/-- The class in `G = F/R` of the word spelled by an edge path of the presentation
complex. -/
def presWord (l : List (α × Bool)) : PresGroup ρ := QuotientGroup.mk (FreeGroup.mk l)

omit [DecidableEq α] in
@[simp] theorem presWord_nil : presWord ρ [] = 1 := rfl

omit [DecidableEq α] in
theorem presWord_append (l l' : List (α × Bool)) :
    presWord ρ (l ++ l') = presWord ρ l * presWord ρ l' := by
  rfl

theorem presWord_att (j : J) : presWord ρ ((presComplex ρ).att j) = 1 := by
  rw [(by
    unfold presWord
    rw [FreeGroup.mk_toWord] : presWord ρ _ = _), QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨j, rfl⟩

/-- Elementary cancellations of edge paths do not change the class of the spelled word. -/
theorem presWord_cancels {l l' : List (α × Bool)} (h : Cancels (presComplex ρ) l l') :
    presWord ρ l = presWord ρ l' := by
  rcases h with ⟨p, q, eb, hl, hl'⟩ | ⟨p, q, j, hl, hl'⟩
  · obtain ⟨x, b⟩ := eb
    subst hl
    subst hl'
    exact congrArg QuotientGroup.mk (Quot.sound FreeGroup.Red.Step.not)
  · subst hl; subst hl'
    rw [presWord_append, presWord_append, presWord_append, presWord_att, mul_one]

/-- Homotopic edge paths spell the same element of `G`. -/
theorem presWord_htpy {a b : (presComplex ρ).V} {l l' : List (α × Bool)}
    (h : Htpy (presComplex ρ) a b l l') : presWord ρ l = presWord ρ l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (presWord_cancels ρ hs.2.2)
      · exact ih.trans (presWord_cancels ρ hs.2.2).symm

/-- The homomorphism `π₁(K) → G` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 (presComplex ρ) PUnit.unit →* PresGroup ρ where
  toFun := Quotient.lift (fun p => presWord ρ p.1) (fun _ _ h => presWord_htpy ρ h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    rfl

/-! ### From the presented group to edge loops -/

/-- The class of an arbitrary word, read as an edge loop of the presentation complex. -/
def loopClass (l : List (α × Bool)) : Pi1 (presComplex ρ) PUnit.unit :=
  Pi1.mk ⟨l, isPath_of_subsingleton _ _ _ _ _⟩

@[simp] theorem loopClass_nil : loopClass ρ [] = 1 := rfl

/-- The edge loop of a generator. -/
def genLoop (i : α) : Pi1 (presComplex ρ) PUnit.unit := loopClass ρ [(i, true)]

/-- Attaching words are null-homotopic, so they give the trivial loop class. -/
theorem loopClass_att (j : J) : loopClass ρ ((presComplex ρ).att j) = 1 := by
  refine Quotient.sound ?_
  refine Htpy.of_step ⟨isPath_of_subsingleton _ _ _ _ _, isPath_of_subsingleton _ _ _ _ _, ?_⟩
  simp [Cancels]

/-- The homomorphism `F → π₁(K)` sending a generator to its edge loop. -/
def freeToPi1 : FreeGroup α →* Pi1 (presComplex ρ) PUnit.unit := FreeGroup.lift (genLoop ρ)

theorem freeToPi1_mk (l : List (α × Bool)) :
    freeToPi1 ρ (FreeGroup.mk l) = loopClass ρ l := by
  induction l with
  | nil =>
      rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih]
      cases b <;> rfl

theorem relSub_le_ker_freeToPi1 : relSub ρ ≤ (freeToPi1 ρ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨j, rfl⟩
  exact (by
    rw [(by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := ρ j)]
      rw [freeToPi1_mk] : freeToPi1 ρ _ = loopClass ρ _), loopClass_att] : freeToPi1 ρ (ρ j) = 1)

/-- The homomorphism `G → π₁(K)` induced by `F → π₁(K)`. -/
def presToPi1 : PresGroup ρ →* Pi1 (presComplex ρ) PUnit.unit :=
  QuotientGroup.lift (relSub ρ) (freeToPi1 ρ) (fun _ hx => relSub_le_ker_freeToPi1 ρ hx)

@[simp] theorem presToPi1_mk (w : FreeGroup α) :
    presToPi1 ρ (QuotientGroup.mk w) = freeToPi1 ρ w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres (x : Pi1 (presComplex ρ) PUnit.unit) :
    presToPi1 ρ (pi1ToPres ρ x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 ρ (presWord ρ l) = loopClass ρ l
      grind [presWord, presToPi1_mk, freeToPi1_mk]

theorem pi1ToPres_presToPi1 (g : PresGroup ρ) : pi1ToPres ρ (presToPi1 ρ g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk, ← FreeGroup.mk_toWord (x := w), freeToPi1_mk]
      rfl

/-- **The fundamental group of a presentation complex is the presented group**: the edge-path
group of `presComplex ρ` at its unique vertex is `F/⟪r_j⟫`. -/
def pi1PresEquiv : Pi1 (presComplex ρ) PUnit.unit ≃* PresGroup ρ where
  toFun := pi1ToPres ρ
  invFun := presToPi1 ρ
  left_inv := presToPi1_pi1ToPres ρ
  right_inv := pi1ToPres_presToPi1 ρ
  map_mul' := (pi1ToPres ρ).map_mul

end

end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-!
# Chains of presentation complexes

Condition (1) of Theorem A speaks of a chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of two-complexes whose
inclusions are zero on `π₂`.  For complexes given by presentations, "`X_r ⊂ X_{r+1}`" means
concretely: the generators and the two-cells of `X_r` are generators and two-cells of
`X_{r+1}`, and an old two-cell is attached along the same word.  This is the structure
`FiniteChains.PresChain`.

From such a chain the cell-level data `ChainInput` used throughout Section 2 is *derived*
(`FiniteChains.PresChain.toChainInput`): the fundamental groups `π₁(X_r)` are the presented
groups, the maps between them are induced by the inclusions of the generating sets, and the
Fox boundary matrices restrict correctly — this last point is the naturality of the Fox
derivative proved in `RequestProject/FoxNaturality.lean`.  The only data that is not
derived but assumed is the topological content itself: the inclusion is zero on
`π₂ = ker ∂₂` (field `zero_pi2`).  The lifting of cycles modulo `m`, quoted in the paper
from Hatcher, is here a theorem (`RequestProject/CycleLifting.lean`).

Combining this with `RequestProject/PresentationNecessity.lean` gives
`FiniteChains.presComplex_hasAcyclicRegularCover_of_presChains`: if chains of nested
presentation complexes of every length exist over `K`, then `K` has a connected acyclic
regular cover, constructed as a two-complex.
-/

variable {α J : Type u}

end FiniteChains
namespace FiniteChains
open List
/-!
# The stages of a chain of presentations are subcomplexes

`RequestProject/PresentationChain.lean` describes a chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` of
presentation complexes by an inclusion of generating sets and of two-cells such that an old
two-cell is attached along the same word.  This file checks that this is really an
inclusion of subcomplexes in the combinatorial model of
`RequestProject/CellComplex.lean`: such data induce a cellular map of the presentation
complexes which is injective on edges and on two-cells
(`FiniteChains.Comb.presInclHom`), and in particular every stage of a
`FiniteChains.PresChain` includes into the next one
(`FiniteChains.PresChain.stageHomIncl`) and `K` includes into `X₀`
(`FiniteChains.PresChain.baseHomIncl`).

The only nontrivial ingredient is that the reduced word of the image of `w` under an
injective map of generating sets is the image of the reduced word of `w`
(`FiniteChains.toWord_map`).
-/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The reduced word of the image of `w` under an injective map of generating sets is the
image of the reduced word of `w`. -/
theorem toWord_map (f : α → β) (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (fun p => (f p.1, p.2)) := by
  have hred : FreeGroup.IsReduced (w.toWord.map (fun p => (f p.1, p.2))) :=
    isChain_map_of_isChain _ (fun a b hab hfa => hab (hf hfa))
      (FreeGroup.isReduced_toWord )
  rw [(by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rfl : FreeGroup.map f w = FreeGroup.mk _), FreeGroup.toWord_mk, hred.reduce_eq]

namespace Comb

variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u}

/-- An inclusion of presentations — an injective map of generators and an injective map of
two-cells carrying a two-cell to one attached along the same word — is a cellular map of
the presentation complexes. -/
def presInclHom (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    Hom (presComplex ρ) (presComplex σ) where
  onV _ := PUnit.unit
  onE := f
  onF := g
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF j := by
    simp_all [toWord_map]

@[simp] theorem presInclHom_onE (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    (presInclHom f hf ρ σ g hg).onE = f := rfl

@[simp] theorem presInclHom_onF (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    (presInclHom f hf ρ σ g hg).onF = g := rfl

end Comb

end FiniteChains
namespace FiniteChains.SquareComplex
open RollerBridge
/-!
# From the walls of a square complex to a wall space

`RequestProject/SquareComplexWalls.lean` produces, for a connected and simply connected square
complex carrying a system of walls, halfspace coordinates `σ i : Vx → ZMod 2`: each wall cuts
the vertex set into two sides, an edge changes exactly one coordinate, and only finitely many
walls separate two given vertices.  `RequestProject/WallSpaceDual.lean` shows that a *wall
space* has a median dual cube complex.

This file joins the two halves.  The single missing ingredient is the *separation* property —
distinct vertices are separated by some wall — which is exactly the part of Sageev's theorem
that is not proved in the project; it is therefore carried here as an explicit hypothesis.
Granting it:

* `FiniteChains.SquareComplex.wallSpaceOf` — the vertices, with the walls, form a
  `FiniteChains.WallSpace`;
* `FiniteChains.SquareComplex.wallSpaceOf_coord_injective` — the vertices embed into the
  median dual complex;
* `FiniteChains.SquareComplex.wallSpaceOf_dsym_adj` — an edge of the complex becomes an edge
  of the dual: the halfspace coordinates of its endpoints differ in exactly one wall.

Thus, granting separation, the one-skeleton of such a complex maps injectively and
edge-preservingly into a median (CAT(0) cube complex) graph.
-/

variable {Vx : Type u}

section WallSpace

variable {ι : Type*} {σ : ι → Vx → ZMod 2} {x₀ : Vx}

end WallSpace

end FiniteChains.SquareComplex
