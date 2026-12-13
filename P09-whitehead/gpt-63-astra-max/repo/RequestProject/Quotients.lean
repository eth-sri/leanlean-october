module

public import RequestProject.CylinderCovers

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open scoped Classical

namespace FiniteChains.Davis

/-! Genuine finite fillings in actual lifted ordinary chambers. -/

open RACG Mirror Comb in
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X} {P : Type u} [PartialOrder P]
  {f : P → Zpos A X M att} in
/-- All strict two-cycles of the actual preimage of an ordinary chamber bound there,
even if that preimage has more than one connected component. -/
theorem strict_twoCycle_cover_unmarked_chamber (hf : IsPosetCover f)
    w (hw : ¬ M w)
    c
    (hc : Comb.bdry2 (strictOrderCx {p : P // InZChamber w (f p)}) c = 0) :
    ∃ y : StrictOrdTet {p : P // InZChamber w (f p)} →₀ ℤ,
      strictOrdBoundary3 y = c := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  have hfc := IsPosetCover.restriction f S hf
  let b : S := ⟨zApex hw,
    inZChamber_zApex (att := att) hw⟩
  have hb : ∀ q : S, b ≤ q := fun q => zApex_le hw q.2
  exact strict_twoCycle_cover_lower_cone hfc b hb c hc

section

open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [PartialOrder X]

section
variable {M : CayGroup A → Prop} {att : NeSpx A →o X} {P : Type u} [PartialOrder P]
  {f : P → Zpos A X M att}

/-! Local degree-two generation and degree-one intersection fillings on actual covers. -/

omit [Fintype V] in
theorem fillsDegreeIn_cover_unmarked_chamber (hf : IsPosetCover f)
    w (hw : ¬ M w) :
    FillsDegreeIn (fun p : P => InZChamber w (f p)) 3 := by
  have hne : ∃ p : P, InZChamber w (f p) := by
    obtain ⟨p, hp⟩ := hf.surj (zApex hw)
    refine ⟨p, ?_⟩
    rw [hp]
    exact inZChamber_zApex hw
  apply fillsDegreeIn_of_subtype hne
  intro c hi hd hc
  exact nerve_twoCycle_filling_of_strict
    (strict_twoCycle_cover_unmarked_chamber hf w hw) c hi hd hc

theorem fillsDegreeIn_cover_attaching_intersection (hf : IsPosetCover f)
    w (hw : w ≠ 1) :
    FillsDegreeIn (fun p : P => ZJSet w (f p)) 2 := by
  let q := (zJSetOrderIso (M := M) (att := att) w).symm (interTop hw)
  have hne : ∃ p : P, ZJSet w (f p) := by
    obtain ⟨p, hp⟩ := hf.surj q.1
    grind
  apply fillsDegreeIn_of_subtype hne
  intro c hi hd hc
  exact nerve_oneCycle_filling_of_strict
    (strict_oneCycle_cover_attaching_intersection hf w hw) c hi hd hc

omit [Fintype V] in
theorem generatesDegreeIn_cover_chamber [Nonempty X] (hf : IsPosetCover f)
    w :
    GeneratesDegreeIn (fun p : P => InZChamber w (f p))
      (fun p => InZBase (f p)) 3 := by
  by_cases hw : M w
  · exact generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_cover_marked_chamber hf w hw)
  · exact generatesDegreeIn_of_fillsDegreeIn (fillsDegreeIn_cover_unmarked_chamber hf w hw)

end

variable [Nonempty X] {M : CayGroup A → Prop} {att : NeSpx A →o X} {P : Type u} [PartialOrder P]
  {f : P → Zpos A X M att}

/-! Degree-two generation on actual poset covers of the modified chamber construction. -/

theorem generatesDegreeIn_cover_zupto (hf : IsPosetCover f) :
    ∀ n : ℕ, GeneratesDegreeIn (fun p : P => ZUpto n (f p))
      (fun p => InZBase (f p)) 3 := by
  refine chamber_induction (fun x p => InZChamber x (f p)) (fun x p => ZJSet x (f p))
    (fun h => inZChamber_of_le (hf.mono h)) (fun h => (mem_earlier_zchamber_iff h).mp)
    (fun h => ⟨zJSet_imp_inZChamber h, (mem_shorter_zchamber_iff (zJSet_imp_inZChamber h)).mpr h⟩)
    (fun _ U => GeneratesDegreeIn U (fun p => InZBase (f p)) 3) (generatesDegreeIn_cover_chamber hf 1) ?_
  intro x hx s U ih _ hinter hmix
  exact generatesDegreeIn_union_of_unmixed (fun _ => Iff.rfl) hmix ih (generatesDegreeIn_cover_chamber hf x)
    (fillsDegreeIn_congr (fun p => (hinter p).symm) (fillsDegreeIn_cover_attaching_intersection hf x hx))

def coverChainBound (c : Nerve.Ch P) :=
  c.support.sup fun l => (l.map (fun p => zlen (f p))).sum

omit [Fintype V] [Nonempty X] in
theorem mem_incOn_cover_bound {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    c ∈ IncOn fun p => ZUpto (coverChainBound (f := f) c) (f p) := by
  rw [mem_incOn_iff]
  intro l hl
  refine ⟨(mem_inc_iff c).1 hc l hl, ?_⟩
  intro p hp
  obtain ⟨y, hy, hyp⟩ := zUpto_zlen (f p)
  refine ⟨y, ?_, hyp⟩
  have h1 : zlen (f p) ≤ (l.map fun q => zlen (f q)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
  exact hy.trans (h1.trans (Finset.le_sup
    (f := fun l : List P => (l.map fun q => zlen (f q)).sum) hl))

/-- Every homogeneous two-cycle in an actual covering poset is a cycle on the
actual preimage of the inserted bases plus a genuine finite three-boundary. -/
theorem exists_cover_base_twoCycle (hf : IsPosetCover f) {c : Nerve.Ch P}
    (hc : c ∈ Nerve.Inc P) (hd : lengthProjection 3 c = c) (hcyc : Nerve.bdry c = 0) :
    ∃ d ∈ IncOn fun p => InZBase (f p), ∃ y ∈ Nerve.Inc P,
      Nerve.bdry d = 0 ∧ c = d + Nerve.bdry y := by
  obtain ⟨d, hdb, y, hy, hdd, he⟩ := generatesDegreeIn_cover_zupto hf
    (coverChainBound c) c (mem_incOn_cover_bound hc) hd hcyc
  exact ⟨d, hdb, y, incOn_le_inc _ hy, hdd, he⟩

/-! Genuine finite cellular two-cycle generation in the actual covering poset. -/

theorem exists_cover_base_cellular_cycle (hf : IsPosetCover f)
    z (hz : Comb.bdry2 (orderCx P) z = 0) :
    ∃ c : OrdTri P →₀ ℤ,
      c ∈ Finsupp.supported ℤ ℤ (ordTriOn fun p => InZBase (f p)) ∧
      Comb.bdry2 (orderCx P) c = 0 ∧
      ∃ y : OrdTet P →₀ ℤ, z = c + ordBoundary3 y := by
  obtain ⟨c₀, hc₀, y₀, hy₀, hdc₀, he₀⟩ := exists_cover_base_twoCycle hf
    (ordNerveChain2_mem_inc z) (ordNerveChain2_lengthProjection z)
    ((ordNerveChain2_cycle_iff z).mpr hz)
  let c := lengthProjection 3 c₀
  let y := lengthProjection 4 y₀
  have hc : c ∈ IncOn fun p => InZBase (f p) := lengthProjection_mem_incOn _ hc₀
  have hy : y ∈ Nerve.Inc P := lengthProjection_mem_inc _ hy₀
  have hdc : Nerve.bdry c = 0 := by
    dsimp only [c]
    rw [← lengthProjection_bdry, hdc₀, map_zero]
  have he : ordNerveChain2 z = c + Nerve.bdry y := by
    have h := congrArg (lengthProjection 3) he₀
    rw [ordNerveChain2_lengthProjection, map_add, lengthProjection_bdry] at h
    exact h
  have hec : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    rw [ordNerveChain2_decode (incOn_le_inc _ hc)]
    exact lengthProjection_idempotent ..
  have hey : ordNerveChain3 (decodeOrdNerve3 y) = y := by
    rw [ordNerveChain3_decode hy]
    exact lengthProjection_idempotent ..
  refine ⟨decodeOrdNerve2 c, decodeOrdNerve2_supported hc, ?_, decodeOrdNerve3 y, ?_⟩
  · apply (ordNerveChain2_cycle_iff _).mp
    rw [hec, hdc]
  · apply ordNerveChain2_injective
    rw [map_add, hec, ordNerveChain2_ordBoundary3, hey]
    exact he

end

section

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V]

section
variable [Fintype V] {A : CommRel V} {X : Type u}

/-! Base-cycle generation in the genuine path-class universal-cover cells. -/

variable [PartialOrder X] [Nonempty X] {M : CayGroup A → Prop} {att : NeSpx A →o X} in
/-- Every actual universal-cover two-cycle is a cycle supported on lifted base
triangles plus the actual alternating boundary of finite lifted tetrahedra. -/
theorem exists_uCover_base_cellular_cycle a
    (hconn : IsConnected (orderCx (Zpos A X M att)))
    z
    (hz : Comb.bdry2 (uCover (orderCx (Zpos A X M att)) a) z = 0) :
    ∃ c : UF (orderCx (Zpos A X M att)) a →₀ ℤ,
      (∀ t ∈ c.support, InZBase t.1.2.1.1 ∧ InZBase t.1.2.1.2.1 ∧
        InZBase t.1.2.1.2.2) ∧
      Comb.bdry2 (uCover (orderCx (Zpos A X M att)) a) c = 0 ∧
      ∃ y : UOrdTet (Zpos A X M att) a →₀ ℤ, z = c + uOrdBoundary3 y := by
  obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_uOrder_cycle z hz
  obtain ⟨c, hc, hcc, y, he⟩ := exists_cover_base_cellular_cycle
    (uOrderEnd_isPosetCover hconn) d hdc
  refine ⟨Finsupp.mapDomain uOrderFace c, ?_, ?_, Finsupp.mapDomain uOrderTet y, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    have hb := (Finsupp.mem_supported ℤ c).mp hc hs
    exact hb
  · exact (uOrderHom_cycle_iff c).mpr hcc
  · have h := congrArg (chain2 uOrderHom) he
    erw [hd, map_add, uOrderHom_ordBoundary3] at h
    exact h

section
variable [Preorder X] {att : NeSpx A →o X}

section

omit [Fintype V]

/-! ### The projection `Z → Q = Z/Γ` is a covering -/
/-! ### The unique element of `Γ` in a coset with vanishing outer signs -/

/-- **A coset whose signs outside its type vanish contains exactly one element of `Γ`.** -/
theorem existsUnique_isGamma_inChamber {p : Sph A}
    (h : ∀ v, v ∉ p.spx → phi A p.rep v = 0) :
    ∃! g : CayGroup A, IsGamma A g ∧ InChamber g p := by
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then phi A p.rep v else 0) fun v hv => by simp [hv]
  refine ⟨p.rep * u, ⟨?_, ?_⟩, ?_⟩
  · show phi A (p.rep * u) = 0
    funext v
    simp only [phi_mul, Pi.add_apply, Pi.zero_apply, hphiu]
    by_cases hv : v ∈ p.spx
    · rw [if_pos hv, zmod2_add_self]
    · rw [if_neg hv, add_zero, h v hv]
  · show p.rep⁻¹ * (p.rep * u) ∈ specialSub A p.spx
    rw [inv_mul_cancel_left]
    exact hu
  · rintro g ⟨hg, hgp⟩
    have hmem : (p.rep * u)⁻¹ * g ∈ specialSub A p.spx := by
      have h1 : (p.rep * u)⁻¹ * g = u⁻¹ * (p.rep⁻¹ * g) := by group
      rw [h1]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hgp
    have hzero : phi A ((p.rep * u)⁻¹ * g) = 0 := by
      funext v
      have hpu : phi A (p.rep * u) = 0 := by
        funext w
        simp only [phi_mul, Pi.add_apply, Pi.zero_apply, hphiu]
        by_cases hw : w ∈ p.spx
        · rw [if_pos hw, zmod2_add_self]
        · rw [if_neg hw, add_zero, h w hw]
      simp only [phi_mul, phi_inv, Pi.add_apply, Pi.zero_apply, hpu,
        show phi A g = 0 from hg]
      simp
    have := eq_one_of_mem_specialSub_of_phi_eq_zero A
      (commuting_of_isSimplex p.isSimplex) hmem hzero
    exact (inv_mul_eq_one.mp this).symm

/-! ### Unique lifts of the cofaces and the faces of an old cell -/

/-- **Unique lift of a coface of an old cell.** -/
theorem existsUnique_up_old {p : Sph A} {c : QCube A} (hle : qProjCube p ≤ c) :
    ∃! r : Sph A, p ≤ r ∧ qProjCube r = c := by
  refine ⟨chamberPt p.rep c.isSimplex, ⟨⟨hle.1, ?_⟩, ?_⟩, ?_⟩
  · have hin :=
      chamberPt_inChamber p.rep c.isSimplex
    exact Subgroup.inv_mem _ hin
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    have hv' : v ∉ (chamberPt p.rep c.isSimplex).spx := by assumption
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber p.rep c.isSimplex) hv']
    have hvp := fun hc => hv (hle.1 hc)
    rw [← qProjCube_sgn_of_not_mem hvp]
    exact hle.2 v hv
  · rintro r ⟨hpr, hrc⟩
    refine eq_of_inChamber_spx_eq (inChamber_rep_of_le hpr)
      (chamberPt_inChamber p.rep c.isSimplex) ?_
    simp [(qProjCube_eq_iff.1 hrc).1]

/-- **Unique lift of a cube inside a chamber**: a cube of the quotient with vanishing signs has
exactly one lift in the chamber of a given element of `Γ`. -/
theorem existsUnique_up_inChamber {w : CayGroup A} (hw : IsGamma A w) {c : QCube A}
    (hsgn : c.sgn = 0) :
    ∃! r : Sph A, InChamber w r ∧ qProjCube r = c := by
  refine ⟨chamberPt w c.isSimplex, ⟨chamberPt_inChamber w c.isSimplex, ?_⟩, ?_⟩
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    have hv' : v ∉ (chamberPt w c.isSimplex).spx := hv
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) hv']
    rw [show phi A w v = 0 from by exact congrFun (show phi A w = 0 from hw) v]
    exact (congrFun hsgn v).symm
  · rintro r ⟨hwr, hrc⟩
    refine eq_of_inChamber_spx_eq hwr (chamberPt_inChamber w c.isSimplex) ?_
    rw [(qProjCube_eq_iff.1 hrc).1]
    rfl

/-- **Unique lift of a face of an old cell.**  The face directions fix the element of `W_T`
modulo the special subgroup of the face, by the parity description of `W_T`. -/
theorem existsUnique_down_old {p : Sph A} {c : QCube A} (hle : c ≤ qProjCube p) :
    ∃! r : Sph A, r ≤ p ∧ qProjCube r = c := by
  have hUT := hle.1
  have hout : ∀ v, v ∉ p.spx → c.sgn v = phi A p.rep v := by
    intro v hv
    rw [hle.2 v hv, qProjCube_sgn_of_not_mem hv]
  -- the element of `W_T` correcting the parities inside `T`
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then c.sgn v + phi A p.rep v else 0) fun v hv => by simp [hv]
  set r : Sph A := chamberPt (p.rep * u) c.isSimplex with hrdef
  have hinr : InChamber (p.rep * u) r := chamberPt_inChamber _ _
  have hrspx : r.spx = c.spx := rfl
  have hrc : qProjCube r = c := by
    rw [qProjCube_eq_iff]
    refine ⟨hrspx, fun v hv => ?_⟩
    have hv' : v ∉ r.spx := hv
    rw [phi_rep_eq_of_inChamber hinr hv']
    simp only [phi_mul, Pi.add_apply, hphiu]
    by_cases hvT : v ∈ p.spx
    · rw [if_pos hvT]
      have hre : phi A p.rep v + (c.sgn v + phi A p.rep v)
          = c.sgn v + (phi A p.rep v + phi A p.rep v) := by ring
      rw [hre, zmod2_add_self, add_zero]
    · rw [if_neg hvT, add_zero, hout v hvT]
  have hrp : r ≤ p := by
    refine ⟨hUT, ?_⟩
    have h1 := hinr
    have h2 :=
      specialSub_mono (by exact_mod_cast (show r.spx ⊆ p.spx by exact hUT)) h1
    have h3 : r.rep⁻¹ * p.rep = (r.rep⁻¹ * (p.rep * u)) * u⁻¹ := by group
    rw [h3]
    exact Subgroup.mul_mem _ h2 (Subgroup.inv_mem _ hu)
  refine ⟨r, ⟨hrp, hrc⟩, ?_⟩
  rintro r' ⟨hr'p, hr'c⟩
  have hspx : r.spx = r'.spx := by rw [hrspx, (qProjCube_eq_iff.1 hr'c).1]
  -- the two lifts differ by an element of `W_T` with parity supported in the face
  set k : CayGroup A := r.rep⁻¹ * r'.rep with hkdef
  have hkT : k ∈ specialSub A p.spx := by
    have h1 := hrp.2
    have h2 : p.rep⁻¹ * r'.rep ∈ specialSub A p.spx := by
      have := Subgroup.inv_mem _ hr'p.2
      rwa [mul_inv_rev, inv_inv] at this
    have h3 : k = (r.rep⁻¹ * p.rep) * (p.rep⁻¹ * r'.rep) := by rw [hkdef]; group
    rw [h3]
    exact Subgroup.mul_mem _ h1 h2
  have hkout : ∀ v, v ∉ c.spx → phi A k v = 0 := by
    intro v hv
    have h1 := (qProjCube_eq_iff.1 hrc).2 v hv
    have h2 := (qProjCube_eq_iff.1 hr'c).2 v hv
    have : phi A k v = phi A r.rep v + phi A r'.rep v := by
      rw [hkdef]
      simp only [phi_mul, phi_inv, Pi.add_apply]
    rw [this, h1, h2, zmod2_add_self]
  obtain ⟨k0, hk0U, hk0⟩ := exists_mem_specialSub_phi_eq A c.spx (phi A k)
    fun v hv => hkout v hv
  have hk0T :=
    specialSub_mono (by exact_mod_cast hUT) hk0U
  have hkk0 :=
    phi_injOn_specialSub A (commuting_of_isSimplex p.isSimplex) hkT hk0T hk0.symm
  have hinr' : InChamber r'.rep r := by
    show r.rep⁻¹ * r'.rep ∈ specialSub A r.spx
    rw [← hkdef, hkk0, hrspx]
    exact hk0U
  exact (eq_of_inChamber_spx_eq hinr' (inChamber_rep r') hspx).symm

/-! ### The projection is a covering of posets -/

/-- **Unique lifting of the cells above a cell of `Z`.** -/
theorem zProj_up z q
    (h : zProj z ≤ q) : ∃! b : Zpos A X (IsGamma A) att, z ≤ b ∧ zProj b = q := by
  cases z with
  | inl p =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨r, ⟨hpr, hrc⟩, huniq⟩ := existsUnique_up_old h
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hpr, ?_⟩, ?_⟩
          · exact congrArg Sum.inl (Subtype.ext hrc)
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj fun hcon => by cases hcon
      | inr y => exact h.elim
  | inr wx =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨hsgn, hne, hx⟩ := h
          obtain ⟨r, ⟨hwr, hrc⟩, huniq⟩ :=
            existsUnique_up_inChamber wx.1.2 hsgn
          have hspx := (qProjCube_eq_iff.1 hrc).1
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨⟨hwr, ?_⟩, ?_⟩, ?_⟩
          · refine ⟨by rw [hspx]; exact hne, ?_⟩
            refine le_trans hx (le_of_eq (congrArg att (Subtype.ext ?_)))
            exact hspx.symm
          · exact congrArg Sum.inl (Subtype.ext hrc)
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle.1, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj fun hcon => by cases hcon
      | inr y =>
          refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj fun hcon => by cases hcon
          · have hy := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext ?_ hy)
            exact hle.1.symm

/-- **Unique lifting of the cells below a cell of `Z`.** -/
theorem zProj_down z q
    (h : q ≤ zProj z) : ∃! b : Zpos A X (IsGamma A) att, b ≤ z ∧ zProj b = q := by
  cases z with
  | inl p =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨r, ⟨hrp, hrc⟩, huniq⟩ := existsUnique_down_old h
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hrp, ?_⟩, ?_⟩
          · exact congrArg Sum.inl (Subtype.ext hrc)
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj fun hcon => by cases hcon
      | inr y =>
          obtain ⟨hsgn, hne, hy⟩ := h
          have hzero : ∀ v, v ∉ p.1.spx → phi A p.1.rep v = 0 := by
            intro v hv
            rw [← qProjCube_sgn_of_not_mem hv]
            exact congrFun hsgn v
          obtain ⟨g, ⟨hg, hgp⟩, huniq⟩ := existsUnique_isGamma_inChamber hzero
          refine ⟨zNew ⟨g, hg⟩ y, ⟨⟨hgp, hne, hy⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj fun hcon => by cases hcon
          · have hy' := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) hy')
            exact huniq v.1 ⟨v.2, hle.1⟩
  | inr wx =>
      cases q with
      | inl cc => exact h.elim
      | inr y =>
          refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj fun hcon => by cases hcon
          · have hy := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext ?_ hy)
            exact hle.1

end

/-- **The projection `Z → Q` is a covering of posets.** -/
theorem zProj_isPosetCover :
    Comb.IsPosetCover (zProj (att := att)) where
  mono := zProj_monotone
  surj := zProj_surjective
  up := zProj_up
  down := zProj_down

/-- **The projection induces a combinatorial covering of the order complexes.** -/
theorem isCovering_orderCxMap_zProj :
    Comb.IsCovering (orderCxMap (zProj (att := att)) zProj_monotone) :=
  Comb.isCovering_orderCxMap zProj_isPosetCover

section

omit [Fintype V]

/-! ### The copy of the base is injective in `π₁(Q)` -/

theorem mapPath_zProj_zNew w
    l :
    Comb.mapPath (orderCxMap zProj zProj_monotone)
        (Comb.mapPath (orderCxMap (zNew w)
          (zNew_monotone w)) l)
      = Comb.mapPath (orderCxMap (qNew (att := att)) qNew_monotone) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [Comb.mapPath, List.map_cons] at ih ⊢
      rw [ih]
      congr 1

/-- The inclusion of the base in the quotient factors as the inclusion of a copy of the base in
`Z` followed by the covering projection. -/
theorem pi1Map_qNew_eq_comp w x :
    Comb.pi1Map (orderCxMap qNew qNew_monotone) x
      = (Comb.pi1Map (orderCxMap zProj zProj_monotone)
          (zNew (att := att) w x)).comp
        (Comb.pi1Map (orderCxMap (zNew (att := att) w)
          (zNew_monotone w)) x) := by
  ext g
  induction g using Quotient.inductionOn with
  | h l =>
      refine Quotient.sound ?_
      simp [mapPath_zProj_zNew]

end

/-- **The inclusion of the base poset in the quotient is injective on fundamental groups.**
The covering datum comes from the construction: `Z → Q` is the covering
`isCovering_orderCxMap_zProj`, and a copy of the base is injective in `π₁(Z)` by
`pi1Map_zNew_injective_uncond`. -/
theorem pi1Map_qNew_injective (x : X) :
    Function.Injective
      (Comb.pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) x) := by
  rw [pi1Map_qNew_eq_comp]
  exact pi1Map_zNew_covering_injective
    (orderCxMap zProj zProj_monotone)
    isCovering_orderCxMap_zProj ⟨1, isGamma_one⟩ x

end

variable [PartialOrder X]

section
variable [Nonempty X] {att : NeSpx A →o X}

/-! Genuine universal-cover two-cycle generation in the quotient chamber model. -/

def InQBase q := ∃ x : X, qNew (att := att) x = q

omit [Fintype V] [Nonempty X] in
theorem inQBase_zProj {z : Zpos A X (IsGamma A) att} (hz : InZBase z) :
    InQBase (zProj z) := by
  cases z with
  | inl p => exact hz.elim
  | inr wx => exact ⟨wx.2, rfl⟩

/-- The quotient's actual universal-cover cycles are generated by cycles on the
actual inverse image of its inserted base, modulo genuine lifted three-boundaries. -/
theorem exists_qCover_base_cellular_cycle a
    (hconn : IsConnected (orderCx (Zpos A X (IsGamma A) att)))
    z
    (hz : Comb.bdry2 (uCover (orderCx (Qpos A X att)) (zProj a)) z = 0) :
    ∃ c : UF (orderCx (Qpos A X att)) (zProj a) →₀ ℤ,
      (∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
        InQBase t.1.2.1.2.2) ∧
      Comb.bdry2 (uCover (orderCx (Qpos A X att)) (zProj a)) c = 0 ∧
      ∃ y : UOrdTet (Qpos A X att) (zProj a) →₀ ℤ, z = c + uOrdBoundary3 y := by
  let p := orderCxMap (zProj (att := att)) zProj_monotone
  have hp : IsCovering p := isCovering_orderCxMap_zProj
  obtain ⟨d, ⟨hd, hdc⟩, _⟩ := exists_unique_cycle_lift_of_covering hp a z hz
  obtain ⟨c, hc, hcc, y, he⟩ := exists_uCover_base_cellular_cycle a hconn d hdc
  refine ⟨Finsupp.mapDomain (@univLiftF (orderCx (Zpos A X (IsGamma A) att))
    (orderCx (Qpos A X att)) a p) c, ?_, ?_,
    Finsupp.mapDomain (uOrdTetMap zProj zProj_monotone a) y, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    obtain ⟨h₀, h₁, h₂⟩ := hc s hs
    exact ⟨inQBase_zProj h₀, inQBase_zProj h₁, inQBase_zProj h₂⟩
  · exact (univLift_cycle_iff_of_covering hp a c).mpr hcc
  · have h := congrArg (chain2 (univLift (orderCx (Zpos A X (IsGamma A) att)) p a)) he
    rw [hd, map_add, univLift_uOrdBoundary3] at h
    exact h

end

variable {att : NeSpx A →o X}

/-! The actual lifted inserted base covers the original base poset. -/

def qBaseOrderIso : {q : Qpos A X att // InQBase q} ≃o X where
  toFun q := Classical.choose q.2
  invFun x := ⟨qNew x, ⟨x, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv x := Sum.inr.inj (Classical.choose_spec (show InQBase (qNew x) from ⟨x, rfl⟩))
  map_rel_iff' {q r} := by
    change Classical.choose q.2 ≤ Classical.choose r.2 ↔ q.1 ≤ r.1
    have h : qNew (Classical.choose q.2) ≤
        qNew (att := att) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      grind
    exact h

abbrev QLiftedBase a :=
  {p : UOrder (Qpos A X att) a // InQBase (uOrderEnd p)}

def qBaseCoverEnd (a : Qpos A X att) (p : QLiftedBase a) :=
  qBaseOrderIso ⟨uOrderEnd p.1, p.2⟩

section

omit [Fintype V]

theorem qBaseCoverEnd_isPosetCover (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att))) : IsPosetCover (qBaseCoverEnd a) := by
  let S : Set (Qpos A X att) := {q | InQBase q}
  have h := IsPosetCover.restriction (uOrderEnd (a := a)) S
    (uOrderEnd_isPosetCover hc)
  exact h.postcompose_orderIso qBaseOrderIso

theorem qBaseCoverEnd_spec (a : Qpos A X att) p :
    qNew (qBaseCoverEnd a p) = uOrderEnd p.1 := Classical.choose_spec p.2

end

/-! Actual quotient cycles are generated modulo genuine three-boundaries by
deck translates of genuine universal-cover cycles of the chosen base. -/

def qLiftedBaseTriangleMap a :
    OrdTri (QLiftedBase a) → OrdTri (UOrder (Qpos A X att) a) :=
  fun t => ⟨(t.1.1.1, t.1.2.1.1, t.1.2.2.1), t.2⟩

def qLiftedBaseFaceMap (a : Qpos A X att) :=
  uOrderFace ∘ qLiftedBaseTriangleMap a

theorem qpos_isConnected_of_zpos
    (hconn : IsConnected (orderCx (Zpos A X (IsGamma A) att))) :
    IsConnected (orderCx (Qpos A X att)) := by
  intro q r
  obtain ⟨v, hv⟩ := zProj_surjective q
  obtain ⟨w, hw⟩ := zProj_surjective r
  obtain ⟨l, hl⟩ := hconn v w
  let p := orderCxMap (zProj (att := att)) zProj_monotone
  have h := isPath_mapPath p hl
  change IsPath (orderCx (Qpos A X att)).src (orderCx (Qpos A X att)).tgt
    (mapPath p l) (zProj v) (zProj w) at h
  grind

section

omit [Fintype V]

theorem exists_qCover_base_cycle_preimage {a : Qpos A X att}
    c
    (hs : ∀ t ∈ c.support, InQBase t.1.2.1.1 ∧ InQBase t.1.2.1.2.1 ∧
      InQBase t.1.2.1.2.2)
    (hc : Comb.bdry2 (uCover (orderCx (Qpos A X att)) a) c = 0) :
    ∃ d : OrdTri (QLiftedBase a) →₀ ℤ,
      Comb.bdry2 (orderCx (QLiftedBase a)) d = 0 ∧
      Finsupp.mapDomain (qLiftedBaseFaceMap a) d = c := by
  obtain ⟨e, ⟨he, hecyc⟩, _⟩ := exists_unique_uOrder_cycle c hc
  have he' : Finsupp.mapDomain uOrderFace e = c := he
  let S : Set (UOrder (Qpos A X att) a) := {p | InQBase (uOrderEnd p)}
  have hes : ∀ t ∈ e.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have ht' : uOrderFace t ∈ c.support := by
      erw [← he', Finsupp.mapDomain_support_of_injective uOrderFace_injective]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact hs _ ht'
  obtain ⟨d, hd, hdcyc⟩ := exists_ordSubposet_cycle S e hes hecyc
  refine ⟨d, hdcyc, ?_⟩
  change Finsupp.mapDomain (uOrderFace ∘ (ordSubposetIncl S).onF) d = c
  erw [Finsupp.mapDomain_comp]
  change Finsupp.mapDomain uOrderFace (chain2 (ordSubposetIncl S) d) = c
  erw [hd, he']

/-! Each actual lifted base component is simply connected, proved from the
genuine covering and the proved injection of the base fundamental group. -/

theorem qBaseCover_path_projection a
    hc
    l :
    mapPath (orderCxMap (qNew (att := att)) qNew_monotone)
      (mapPath (orderCxMap (qBaseCoverEnd a) (qBaseCoverEnd_isPosetCover a hc).mono) l) =
    mapPath (orderCxMap uOrderEnd uOrderEnd_monotone)
      (mapPath (orderCxMap Subtype.val
        fun _ _ h => h) l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [mapPath, List.map_cons] at ih ⊢
    erw [ih]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (qBaseCoverEnd_spec a e.1.1.1) (qBaseCoverEnd_spec a e.1.1.2)
    · rfl

end

/-- All edge loops of the actual full lifted base are null-homotopic. Its
different components are not identified with one another. -/
theorem qLiftedBase_simplyConnected (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att))) :
    SimplyConnected (orderCx (QLiftedBase a)) := by
  let beta := orderCxMap (qBaseCoverEnd a) (qBaseCoverEnd_isPosetCover a hc).mono
  have hcov := isCovering_orderCxMap (qBaseCoverEnd_isPosetCover a hc)
  let incl := orderCxMap (Subtype.val : QLiftedBase a → UOrder (Qpos A X att) a)
    fun _ _ h => h
  let proj := orderCxMap (uOrderEnd (a := a)) uOrderEnd_monotone
  intro b p hp
  have hi := uOrder_complex_simplyConnected
    b.1 (mapPath incl p) (isPath_mapPath incl hp)
  have hnull := mapPath_htpy proj hi
  have hq : Htpy (orderCx (Qpos A X att)) (qNew (att := att) (qBaseCoverEnd a b))
      (qNew (att := att) (qBaseCoverEnd a b))
      (mapPath (orderCxMap qNew qNew_monotone)
        (mapPath beta p)) [] := by
    erw [qBaseCover_path_projection a hc, qBaseCoverEnd_spec]
    exact hnull
  let l : Loop (orderCx X) (qBaseCoverEnd (X := X) a b) := ⟨mapPath beta p, isPath_mapPath beta hp⟩
  have hcl : Pi1.mk l = 1 := by
    apply pi1Map_qNew_injective (att := att) (qBaseCoverEnd a b)
    exact Quotient.sound hq
  have hl := Quotient.exact hcl
  obtain ⟨m, _, hmap, hpm⟩ := lift_htpy hcov hp hl
  have hm := List.map_eq_nil_iff.mp hmap
  simp_all

end

section
variable {A : CommRel V} {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-! The quotient is an unmixed union of its actual old cells and the inserted-base star. -/

def InQOld : Qpos A X att → Prop
  | .inl _ => True
  | .inr _ => False

def InQBaseStar : Qpos A X att → Prop
  | .inl c => c.1.sgn = 0
  | .inr _ => True

omit [DecidableEq V] in
theorem inQBase_in_star {p : Qpos A X att} (hp : InQBase p) : InQBaseStar p := by
  obtain ⟨x, rfl⟩ := hp
  trivial

theorem qOld_baseStar_unmixed (p r : Qpos A X att) (h : p ≤ r) :
    (InQOld p ∧ InQOld r) ∨ (InQBaseStar p ∧ InQBaseStar r) := by
  cases p with
  | inl c =>
    cases r with
    | inl d => exact Or.inl ⟨trivial, trivial⟩
    | inr y => exact False.elim h
  | inr x =>
    cases r with
    | inl d => exact Or.inr ⟨trivial, h.1⟩
    | inr y => exact Or.inr ⟨trivial, trivial⟩

end

variable [Fintype V] {A : CommRel V}

/-! The full Davis nerve covers the quotient cube poset, including its three-cells. -/

omit [Fintype V] in
theorem qProjCube_monotone : Monotone (qProjCube (A := A)) := by
  intro p q h
  refine ⟨h.1, fun w hw => ?_⟩
  have hwp := fun hc => hw (h.1 hc)
  rw [qProjCube_sgn_of_not_mem hwp, qProjCube_sgn_of_not_mem hw]
  exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm

/-- The actual quotient projection is a poset covering, before removing any chambers. -/
theorem qProjCube_isPosetCover : IsPosetCover (qProjCube (A := A)) where
  mono := qProjCube_monotone
  surj c := exists_zOld_qProjCube c
  up _ _ h := existsUnique_up_old h
  down _ _ h := existsUnique_down_old h

end

section

open RACG Mirror Comb PresModel
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The one-way comparison over a model built on prescribed relator words -/

/-- **The comparison of the source presentation with the quotient**, over the model built on the
prescribed relator words. -/
def baseToQuotientW {α J : Type u} (ρ : J → FreeGroup α)
    w hw
    att :=
  (Comb.pi1Map (orderCxMap (qNew (A := A) (X := PresPos w) (att := att)) qNew_monotone)
      (ptBase w)).comp (alphaHomW ρ w hw)

/-- **The comparison is injective.** -/
theorem baseToQuotientW_injective {α J : Type u} (ρ : J → FreeGroup α)
    w hw
    att :
    Function.Injective (baseToQuotientW (A := A) ρ w hw att) := fun x y h => alphaHomW_injective ρ w hw
    (pi1Map_qNew_injective (ptBase w) h)

end

section

open RACG Mirror Comb

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Explicit finite barycentric subdivision in degrees one and two. -/

/-- Image of a finite nonempty chain under a monotone map. Repeated images
are removed from the simplex, without discarding their chain coefficients. -/
def barycentricMap (f : P → Q) (hf : Monotone f) (σ : NeSpx (cmpRel P)) :
    NeSpx (cmpRel Q) :=
  ⟨σ.1.image f, σ.2.1.image f, by
    apply isSimplex_cmpRel_iff.mpr
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact ((isSimplex_cmpRel_iff.mp σ.2.2) x hx y hy).imp (fun h => hf h) fun h => hf h⟩

theorem barycentricMap_monotone (f : P → Q) hf :
    Monotone (barycentricMap f hf) := fun _ _ h => Finset.image_mono f h

@[simp] theorem barycentricMap_spx1 (f : P → Q) hf a :
    barycentricMap f hf (spx1 a) = spx1 (f a) := rfl

@[simp] theorem barycentricMap_spx2 (f : P → Q) hf
    {a b : P} (hab : a ≤ b) :
    barycentricMap f hf (spx2 hab) = spx2 (hf hab) := by
  simp [barycentricMap, spx2]

@[simp] theorem chainMax_barycentricMap (f : P → Q) hf
    σ :
    chainMax (barycentricMap f hf σ) = f (chainMax σ) := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (chainMax_mem (barycentricMap f hf σ))
    rw [← he]
    exact hf (le_chainMax σ hx)
  · exact le_chainMax (barycentricMap f hf σ)
      (Finset.mem_image.mpr ⟨chainMax σ, chainMax_mem σ, rfl⟩)

def spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) : NeSpx (cmpRel P) :=
  ⟨{a, b, c}, by simp, by
    apply isSimplex_cmpRel_iff.mpr <;> grind⟩

theorem spx2_le_spx3_left {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hab ≤ spx3 hab hbc := by
  intro x hx
  grind [spx2_val, spx3]

theorem spx2_le_spx3_outer {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 (hab.trans hbc) ≤ spx3 hab hbc := by
  intro x hx
  grind [spx2_val, spx3]

theorem spx2_le_spx3_right {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hbc ≤ spx3 hab hbc := by
  intro x hx
  simp_all [spx3]

@[simp] theorem chainMax_spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    chainMax (spx3 hab hbc) = c := by
  apply le_antisymm
  · have h := chainMax_mem (spx3 hab hbc)
    grind [spx3]
  · exact le_chainMax (spx3 hab hbc) (by simp [spx3])

@[simp] theorem barycentricMap_spx3 (f : P → Q) hf
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    barycentricMap f hf (spx3 hab hbc) = spx3 (hf hab) (hf hbc) := by
  simp [barycentricMap, spx3]

def barycentricFlag (x : P) e t
    (hxe : spx1 x ≤ e) (het : e ≤ t) : OrdTri (NeSpx (cmpRel P)) :=
  ⟨(spx1 x, e, t), hxe, het⟩

def barycentricEdge (e : OrdEdge P) : OrdEdge (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single ⟨(spx1 e.1.1, spx2 e.2), spx1_le_spx2_left e.2⟩ 1 -
    Finsupp.single ⟨(spx1 e.1.2, spx2 e.2), spx1_le_spx2_right e.2⟩ 1

def barycentricTriangle (t : OrdTri P) : OrdTri (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.1 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_left t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_left t.2.1 t.2.2)) 1

def barycentricChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] (OrdEdge (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricEdge

def barycentricChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] (OrdTri (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricTriangle

theorem barycentricTriangle_boundary t :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricTriangle t) =
      barycentricChain1 (Comb.bdry2 (orderCx P) (Finsupp.single t 1)) := by
  simp only [barycentricTriangle, map_add, map_sub, map_smul, Comb.bdry2_single, one_smul]
  simp only [pathChain, orderCx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [map_add, map_neg, map_smul]
  simp [barycentricTriangle, barycentricFlag, barycentricChain1,
    barycentricEdge, Comb.bdry2, orderCx, pathChain]
  abel

theorem barycentricChain2_boundary c :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 c) =
      barycentricChain1 (Comb.bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simpa only [barycentricChain2, Finsupp.linearCombination_single, one_smul] using
      barycentricTriangle_boundary t

theorem barycentric_mapDomain_sub {I J : Type u} (f : I → J) (x y : I →₀ ℤ) :
    Finsupp.mapDomain f (x - y) = Finsupp.mapDomain f x - Finsupp.mapDomain f y :=
  (Finsupp.mapDomain.addMonoidHom f).map_sub x y

theorem barycentricChain2_natural (f : P → Q) hf c :
    chain2 (orderCxMap (barycentricMap f hf) (barycentricMap_monotone f hf))
      (barycentricChain2 c) = barycentricChain2 (chain2 (orderCxMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, chain2,
      orderCxMap, barycentric_mapDomain_sub, Finsupp.mapDomain_add,
      barycentricMap_spx1, barycentricMap_spx2, barycentricMap_spx3]

/-- Degenerate weak triangles have zero subdivision, so no artificial
diagonal cell survives the reverse map. -/
theorem barycentricTriangle_degenerate (t : OrdTri P)
    (ht : t.1.1 = t.1.2.1 ∨ t.1.2.1 = t.1.2.2) : barycentricTriangle t = 0 := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  rcases ht with h | h
  · simp_all [barycentricTriangle]
  · simp_all [barycentricTriangle]

theorem barycentricChain2_normalization (c : OrdTri P →₀ ℤ) :
    barycentricChain2 c = barycentricChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single t n =>
    by_cases hab : t.1.1 = t.1.2.1
    · simp [barycentricChain2, barycentricTriangle_degenerate,
        normalizeOrdChain2_single, normalizeOrdTriangle, hab]
    · by_cases hbc : t.1.2.1 = t.1.2.2
      · simp [barycentricChain2, barycentricTriangle_degenerate,
          normalizeOrdChain2_single, normalizeOrdTriangle, hbc]
      · have h1 := lt_of_le_of_ne t.2.1 hab
        have h2 := lt_of_le_of_ne t.2.2 hbc
        simp [normalizeOrdChain2_single, normalizeOrdTriangle, h1, h2,
          ordStrictInclusion2, strictOrderIncl]

/-- The last-vertex map recovers the original strict triangle with coefficient
one; the other five flags collapse and have zero normalized coefficient. -/
theorem barycentricChain2_lastVertex c :
    normalizeOrdChain2 (chain2 (orderCxMap (chainMax (P := P)) chainMax_monotone)
      (barycentricChain2 c)) = normalizeOrdChain2 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, chain2,
      orderCxMap, barycentric_mapDomain_sub, Finsupp.mapDomain_add,
      normalizeOrdChain2, normalizeOrdTriangle]

end

variable {P Q G : Type u} [PartialOrder P] [PartialOrder Q] [Group G] (f : NeSpx (cmpRel P) → Q)
  (hf : Monotone f) (c : OrdCocycle Q G) (a : Q) (hc : IsConnected (orderCx Q))
  (hm : Function.Bijective (c.monodromy a))

/-! The actual barycentric realization of a descended surface cover in the
original universal order cover. -/

def descendedSurfaceCocycle :=
  barycentricCocycle (c.comap f hf)

abbrev DescendedSurfaceCover := (descendedSurfaceCocycle f hf c).Cover

def descendedSurfaceProjection : DescendedSurfaceCover f hf c → P :=
  OrdCocycle.Cover.point

theorem descendedSurfaceProjection_isPosetCover :
    IsPosetCover (descendedSurfaceProjection f hf c) :=
  (descendedSurfaceCocycle f hf c).coverProjection_isPosetCover

def descendedSurfaceSimplex
    σ :=
  barycentricMap (descendedSurfaceProjection f hf c)
    (descendedSurfaceProjection_isPosetCover f hf c).mono σ

theorem descendedSurfaceSimplex_monotone : Monotone (descendedSurfaceSimplex f hf c) :=
  barycentricMap_monotone _ (descendedSurfaceProjection_isPosetCover f hf c).mono

theorem descendedSurfaceSimplex_top
    σ :
    (chainMax σ).point ∈ (descendedSurfaceSimplex f hf c σ).1 :=
  Finset.mem_image.mpr ⟨chainMax σ, chainMax_mem σ, rfl⟩

def barycentricCoverReading
    σ :=
  (chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
    (f (descendedSurfaceSimplex f hf c σ))

/-- The top of each lifted simplex fixes the sheet of the whole flag. -/
def barycentricCoverRealization
    σ :=
  c.pointReading a hc hm (f (descendedSurfaceSimplex f hf c σ))
    (barycentricCoverReading f hf c σ)

theorem barycentricCoverRealization_end
    σ :
    uOrderEnd (barycentricCoverRealization f hf c a hc hm σ) =
      f (descendedSurfaceSimplex f hf c σ) :=
  c.pointReading_end a hc hm ..

theorem barycentricCoverRealization_read
    σ :
    c.readVertex a (barycentricCoverRealization f hf c a hc hm σ) =
      barycentricCoverReading f hf c σ :=
  c.pointReading_read a hc hm ..

theorem barycentricCoverRealization_monotone :
    Monotone (barycentricCoverRealization f hf c a hc hm) := by
  intro σ τ hστ
  have htop := chainMax_monotone hστ
  have hσ : spx1 (chainMax σ).point ≤ descendedSurfaceSimplex f hf c σ := by
    intro p hp
    simp only [spx1_val, Finset.mem_singleton] at hp
    subst p
    exact descendedSurfaceSimplex_top f hf c σ
  have hτ :=
    descendedSurfaceSimplex_monotone f hf c hστ
  have hmσ :=
    hτ (descendedSurfaceSimplex_top f hf c σ)
  have hread := edgeHop_read_via (c.comap f hf) htop.1
    (descendedSurfaceSimplex f hf c τ) hmσ (descendedSurfaceSimplex_top f hf c τ)
  have hval : (descendedSurfaceCocycle f hf c).val (chainMax σ).point (chainMax τ).point =
      c.val (f (spx1 (chainMax σ).point)) (f (descendedSurfaceSimplex f hf c τ)) *
        (c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)))⁻¹ := by
    exact (barycentricCocycle_val (c.comap f hf) htop.1).trans hread
  apply c.pointReading_le a hc hm (hf hτ)
  change ((chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
      (f (descendedSurfaceSimplex f hf c σ))) *
      c.val (f (descendedSurfaceSimplex f hf c σ)) (f (descendedSurfaceSimplex f hf c τ)) =
    (chainMax τ).sheet * c.val (f (spx1 (chainMax τ).point))
      (f (descendedSurfaceSimplex f hf c τ))
  calc
    _ = (chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
        (f (descendedSurfaceSimplex f hf c τ)) := by rw [mul_assoc, c.comp (hf hσ) (hf hτ)]
    _ = ((chainMax σ).sheet *
        (descendedSurfaceCocycle f hf c).val (chainMax σ).point (chainMax τ).point) *
        c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)) := by
      rw [hval]
      group
    _ = _ := by rw [htop.2]

end

/-! Exactness in degree two of the full cellular nerve of the actual Davis poset. -/

open RACG Mirror Comb Nerve in
variable {V : Type u} [DecidableEq V] [Fintype V] in
/-- Every cellular two-cycle in the actual Davis complex is the boundary of a finitely
 supported cellular three-chain. This keeps the three-cells of the full nerve. -/
theorem exists_cellular_bdry3_of_cycle_davis (A : CommRel V)
    z (hz : Comb.bdry2 (orderCx (Sph A)) z = 0) :
    ∃ y : OrdTet (Sph A) →₀ ℤ, ordBoundary3 y = z := by
  obtain ⟨y, hy, hdy⟩ := exists_bdry_eq_of_cycle_davis A (ordNerveChain2_mem_inc z)
    ((ordNerveChain2_cycle_iff z).mpr hz)
  refine ⟨decodeOrdNerve3 y, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hy,
    ← lengthProjection_bdry, hdy, ordNerveChain2_lengthProjection]

section

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V]

section
variable [Fintype V]

/-! Full-nerve degree-two exactness for the actual path-class universal cover of the cube quotient. -/

/-- Degree-two exactness in the actual path-class universal cover, retaining its full
 three-cell boundary. No desired asphericity or homology premise is assumed. -/
theorem exists_universal_bdry3_of_cycle_davis (A : CommRel V) a
    z
    (hz : Comb.bdry2 (uCover (orderCx (QCube A)) (qProjCube a)) z = 0) :
    ∃ y : UOrdTet (QCube A) (qProjCube a) →₀ ℤ, uOrdBoundary3 y = z :=
  exists_uOrdBoundary3_of_cover_exact qProjCube_isPosetCover a
    (isConnected_davis A) (simplyConnected_davis A)
    (exists_cellular_bdry3_of_cycle_davis A) z hz

/-- The same exactness at every base vertex of the quotient. -/
theorem exists_universal_bdry3_of_cycle_qCube (A : CommRel V) b
    z
    (hz : Comb.bdry2 (uCover (orderCx (QCube A)) b) z = 0) :
    ∃ y : UOrdTet (QCube A) b →₀ ℤ, uOrdBoundary3 y = z := by
  obtain ⟨a, rfl⟩ := qProjCube_isPosetCover.surj b
  exact exists_universal_bdry3_of_cycle_davis A a z hz

/-! Independence of actual universal-cover fillings modulo three-boundaries. -/

/-- Two fillings of the same cover chain differ by an actual lifted three-boundary. -/
theorem fillings_difference_boundary3 (A : CommRel V) b
    c d
    (h : Comb.bdry2 (uCover (orderCx (QCube A)) b) c =
      Comb.bdry2 (uCover (orderCx (QCube A)) b) d) :
    ∃ y : UOrdTet (QCube A) b →₀ ℤ, uOrdBoundary3 y = c - d := by
  apply exists_universal_bdry3_of_cycle_qCube A b
  simp_all

/-- Projected fillings of the same lifted boundary differ by an ordinary three-boundary. -/
theorem projected_fillings_difference_boundary3 (A : CommRel V) b
    c d
    (h : Comb.bdry2 (uCover (orderCx (QCube A)) b) c =
      Comb.bdry2 (uCover (orderCx (QCube A)) b) d) :
    ∃ y : OrdTet (QCube A) →₀ ℤ,
      ordBoundary3 y = hurewicz (orderCx (QCube A)) b c -
        hurewicz (orderCx (QCube A)) b d := by
  obtain ⟨y, hy⟩ := fillings_difference_boundary3 A b c d h
  refine ⟨Finsupp.mapDomain (fun t : UOrdTet (QCube A) b => t.1.2) y, ?_⟩
  rw [← hurewicz_uOrdBoundary3, hy, map_sub]

variable {A : CommRel V} {X : Type u} [Preorder X] [Nonempty X] {M : CayGroup A → Prop}
  {att : NeSpx A →o X}

omit [Fintype V] [Nonempty X] in
theorem zChamber_reachable (hc : IsConnected (orderCx X)) w
    {p q : Zpos A X M att} (hp : InZChamber w p) (hq : InZChamber w q) :
    Reach (orderCx (Zpos A X M att)) p q := by
  apply (orderComponentLabel_eq_iff p q).mp
  by_cases hw : M w
  · let rp := zChamberRetr hw ⟨p, hp⟩
    let rq := zChamberRetr hw ⟨q, hq⟩
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw ⟨p, hp⟩
    obtain ⟨y, hy⟩ := zChamberRetr_mem hw ⟨q, hq⟩
    have hpx := orderComponentLabel_eq_of_le
      (show rp.1 ≤ p from zChamberRetr_le hw ⟨p, hp⟩)
    have hqy := orderComponentLabel_eq_of_le
      (show rq.1 ≤ q from zChamberRetr_le hw ⟨q, hq⟩)
    change orderComponentLabel _ rp.1 = orderComponentLabel _ p at hpx
    change orderComponentLabel _ rq.1 = orderComponentLabel _ q at hqy
    have hm : Monotone (zNew (A := A) (att := att) ⟨w, hw⟩) :=
      fun _ _ h => ⟨rfl, h⟩
    obtain ⟨l, hl⟩ := hc x y
    have hr : Reach (orderCx (Zpos A X M att))
        (zNew (att := att) ⟨w, hw⟩ x) (zNew (att := att) ⟨w, hw⟩ y) :=
      ⟨_, isPath_mapPath (orderCxMap _ hm) hl⟩
    have hxy := (orderComponentLabel_eq_iff ..).mpr hr
    grind
  · exact (orderComponentLabel_eq_of_le (zApex_le hw hp)).symm.trans
      (orderComponentLabel_eq_of_le (zApex_le hw hq))

omit [Fintype V] in
theorem exists_zChamber_vertex w :
    ∃ p : Zpos A X M att, InZChamber w p := by
  by_cases hw : M w
  · exact ⟨zNew ⟨w, hw⟩ (Classical.choice inferInstance), rfl⟩
  · exact ⟨zApex hw, inZChamber_zApex hw⟩

/-- Connectivity follows from the connected base and the actual nonempty attaching
intersections, by induction on chamber word length. -/
theorem zpos_isConnected (hc : IsConnected (orderCx X)) :
    IsConnected (orderCx (Zpos A X M att)) := by
  obtain ⟨b, hb⟩ := exists_zChamber_vertex (att := att) 1
  have hr : ∀ n w, RACG.clen A w = n → ∀ p : Zpos A X M att,
      InZChamber w p → orderComponentLabel _ p = orderComponentLabel _ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw p hp
      by_cases hw1 : w = 1
      · subst w
        exact (orderComponentLabel_eq_iff ..).mpr (zChamber_reachable hc 1 hp hb)
      · obtain ⟨j, hj⟩ := exists_zJSet (att := att) hw1
        have hjw := zJSet_imp_inZChamber hj
        obtain ⟨y, hy, hjy⟩ := (mem_shorter_zchamber_iff hjw).2 hj
        have hnj : RACG.clen A y < n := by omega
        exact ((orderComponentLabel_eq_iff ..).mpr
          (zChamber_reachable hc w hp hjw)).trans (ih _ hnj y rfl j hjy)
  intro p q
  obtain ⟨w, hw⟩ := exists_inZChamber p
  obtain ⟨v, hv⟩ := exists_inZChamber q
  exact (orderComponentLabel_eq_iff ..).mp
    ((hr _ w rfl p hw).trans (hr _ v rfl q hv).symm)

end

variable {A : CommRel V} {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-! The actual intersection cover is a cover of the original attaching simplex poset. -/

abbrev QPositiveOld := {p : Qpos A X att // InQOld p ∧ InQBaseStar p}

def qPositiveOldSimplex (p : QPositiveOld (att := att)) : NeSpx A := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨c.1.spx, Finset.nonempty_iff_ne_empty.mpr fun h => c.2 ⟨h, hp.2⟩, c.1.isSimplex⟩
  | inr x => exact False.elim hp.1

def qPositiveOldPoint (s : NeSpx A) : QPositiveOld (att := att) :=
  ⟨Sum.inl (posQCube s), trivial, rfl⟩

def qPositiveOldOrderIso : QPositiveOld (att := att) ≃o NeSpx A where
  toFun := qPositiveOldSimplex
  invFun := qPositiveOldPoint
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c =>
      apply Subtype.ext
      apply congrArg Sum.inl
      apply Subtype.ext
      apply QCube.ext'
      · rfl
      · intro v _
        exact (congrFun hp.2 v).symm
    | inr x => exact False.elim hp.1
  right_inv s := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => exact False.elim hp.1
    | inl c =>
      cases r with
      | inr x => exact False.elim hr.1
      | inl d =>
        constructor
        · intro h
          refine ⟨h, ?_⟩
          intro v _
          exact (congrFun hp.2 v).trans (congrFun hr.2 v).symm
        · exact fun h => h.1

abbrev QLiftedAttaching a :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)}

def qAttachingCoverEnd (a : Qpos A X att) (p : QLiftedAttaching a) :=
  qPositiveOldSimplex ⟨uOrderEnd p.1, p.2⟩

variable [Fintype V] in
/-- The cycles extracted by the old/star gluing lie on an actual covering of
the original attaching locus; no abstract surface identification is assumed. -/
theorem qAttachingCoverEnd_isPosetCover x (hx : IsConnected (orderCx X)) :
    IsPosetCover (qAttachingCoverEnd (qNew (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) := qpos_isConnected_of_zpos (zpos_isConnected hx)
  have hf := (uOrderEnd_isPosetCover hc).restriction
    (f := uOrderEnd (P := Qpos A X att) (a := qNew x))
    {p | InQOld p ∧ InQBaseStar p}
  exact hf.postcompose_orderIso qPositiveOldOrderIso

/-! The old-block part of the actual quotient universal cover is an actual poset cover. -/

def qOldPartOrderIso : {p : Qpos A X att // InQOld p} ≃o QOld A where
  toFun p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c => exact c
    | inr x => exact False.elim hp
  invFun c := ⟨Sum.inl c, trivial⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c => rfl
    | inr x => exact False.elim hp
  right_inv c := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => exact False.elim hp
    | inl c =>
      cases r with
      | inr x => exact False.elim hr
      | inl d => rfl

abbrev QLiftedOld a :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p)}

def qOldCoverEnd (a : Qpos A X att) (p : QLiftedOld a) :=
  qOldPartOrderIso ⟨uOrderEnd p.1, p.2⟩

theorem qOldCoverEnd_spec (a : Qpos A X att) p :
    (Sum.inl (qOldCoverEnd a p)) = uOrderEnd p.1 :=
  congrArg Subtype.val (qOldPartOrderIso.symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

variable [Fintype V] in
theorem qOldCoverEnd_isPosetCover x (hx : IsConnected (orderCx X)) :
    IsPosetCover (qOldCoverEnd (qNew (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) :=
    qpos_isConnected_of_zpos (zpos_isConnected hx)
  have hf := IsPosetCover.restriction
    (uOrderEnd (a := qNew x)) {p | InQOld p}
    (uOrderEnd_isPosetCover hc)
  exact hf.postcompose_orderIso qOldPartOrderIso

/-! The whole base star retracts down onto the actual inserted base. -/

abbrev QBaseStar := {p : Qpos A X att // InQBaseStar p}

def qBaseStarToBase : QBaseStar (att := att) → X
  | ⟨.inl c, hp⟩ => att (qPositiveOldSimplex ⟨.inl c, trivial, hp⟩)
  | ⟨.inr x, _⟩ => x

theorem qBaseStarToBase_monotone : Monotone (qBaseStarToBase (att := att)) := by
  rintro ⟨p, hp⟩ ⟨r, hr⟩ h
  cases p with
  | inl c =>
    cases r with
    | inl d => exact att.monotone h.1
    | inr y => exact False.elim h
  | inr x =>
    cases r with
    | inl d =>
      obtain ⟨_, hn, hh⟩ := h
      exact hh
    | inr y => exact h

def qBaseStarRetraction (p : QBaseStar (att := att)) : Qpos A X att :=
  qNew (qBaseStarToBase p)

theorem qBaseStarRetraction_monotone : Monotone (qBaseStarRetraction (att := att)) :=
  qNew_monotone.comp qBaseStarToBase_monotone

theorem qBaseStarRetraction_le (p : QBaseStar (att := att)) :
    qBaseStarRetraction p ≤ p.1 := by
  rcases p with ⟨p, hp⟩
  cases p with
  | inl c =>
    exact ⟨hp, Finset.nonempty_iff_ne_empty.mpr fun h => c.2 ⟨h, hp⟩, le_refl _⟩
  | inr x => exact le_refl _

omit [DecidableEq V] in
theorem qBaseStarRetraction_mem_base (p : QBaseStar (att := att)) :
    InQBase (qBaseStarRetraction p) := ⟨qBaseStarToBase p, rfl⟩

/-! Lift the actual downward star retraction in the chosen universal-cover sheet. -/

abbrev QLiftedBaseStar a :=
  {p : UOrder (Qpos A X att) a // InQBaseStar (uOrderEnd p)}

def qBaseIntoStar (a : Qpos A X att) (p : QLiftedBase a) : QLiftedBaseStar a :=
  ⟨p.1, inQBase_in_star p.2⟩

theorem qBaseIntoStar_monotone (a : Qpos A X att) : Monotone (qBaseIntoStar a) :=
  fun _ _ h => h

variable (a : Qpos A X att) (hc : IsConnected (orderCx (Qpos A X att)))

def qLiftedStarRetraction (p : QLiftedBaseStar a) : QLiftedBase a :=
  ⟨(uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p, by
      have h := (uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
        (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
        (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p
      rw [h.2]
      exact qBaseStarRetraction_mem_base _⟩

theorem qLiftedStarRetraction_monotone : Monotone (qLiftedStarRetraction a hc) := fun p r h => (uOrderEnd_isPosetCover hc).lowerMapLift_monotone Subtype.val
    (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    monotone_subtypeVal (fun _ _ h => qBaseStarRetraction_monotone (uOrderEnd_monotone h))
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) h

theorem qLiftedStarRetraction_le p :
    qBaseIntoStar a (qLiftedStarRetraction a hc p) ≤ p :=
  ((uOrderEnd_isPosetCover hc).lowerMapLift_spec Subtype.val
    (fun p : QLiftedBaseStar a => qBaseStarRetraction ⟨uOrderEnd p.1, p.2⟩)
    (fun p => qBaseStarRetraction_le ⟨uOrderEnd p.1, p.2⟩) p).1

end

/-! Genuine quotient universal-cover generation in the full homogeneous nerve. -/

open RACG Mirror Comb Nerve in
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {att : NeSpx A →o X} in
theorem qUniversal_generatesDegreeIn_base x (hx : IsConnected (orderCx X)) :
    GeneratesDegreeIn (fun _ : UOrder (Qpos A X att) (qNew x) => True)
      (fun p => InQBase (uOrderEnd p)) 3 := by
  letI : Nonempty X := ⟨x⟩
  let a : Zpos A X (IsGamma A) att := zNew ⟨1, isGamma_one⟩ x
  let S : Set (UOrder (Qpos A X att) (qNew x)) := {p | InQBase (uOrderEnd p)}
  intro c hc hd hcyc
  let z := decodeOrdNerve2 c
  have hz : ordNerveChain2 z = c := by
    erw [ordNerveChain2_decode (incOn_le_inc _ hc), hd]
  have hzc : Comb.bdry2 (orderCx (UOrder (Qpos A X att) (qNew x))) z = 0 :=
    (ordNerveChain2_cycle_iff z).mp (by erw [hz]; exact hcyc)
  have hgen := exists_qCover_base_cellular_cycle a
    (zpos_isConnected hx) (chain2 uOrderHom z) ((uOrderHom_cycle_iff z).mpr hzc)
  simp only [a, zProj_zNew] at hgen
  obtain ⟨d, hds, hdc, y, he⟩ := hgen
  obtain ⟨b, hbc, hbd⟩ := exists_qCover_base_cycle_preimage d hds hdc
  change (OrdTri S →₀ ℤ) at b
  have hbcN : Nerve.bdry (ordNerveChain2 (P := S) b) = 0 :=
    (ordNerveChain2_cycle_iff (P := S) b).mpr hbc
  obtain ⟨v, hv⟩ := exists_uOrder_three_chain y
  have hbd' : chain2 uOrderHom (chain2 (ordSubposetIncl S) b) = d := by
    change Finsupp.mapDomain uOrderFace (Finsupp.mapDomain (ordSubposetIncl S).onF b) = d
    erw [← Finsupp.mapDomain_comp]
    exact hbd
  let b' : OrdTri (UOrder (Qpos A X att) (qNew x)) →₀ ℤ :=
    chain2 (ordSubposetIncl S) b
  have hb' : chain2 uOrderHom b' = d := hbd'
  have hze : z = b' + ordBoundary3 v := by
    apply uOrderHom_chain2_injective
    erw [map_add, hb', uOrderHom_ordBoundary3, hv]
    exact he
  refine ⟨cmap (Subtype.val : S → UOrder (Qpos A X att) (qNew x)) (ordNerveChain2 b),
    cmap_val_mem_incOn _ (ordNerveChain2_mem_inc b), ordNerveChain3 v, ?_, ?_, ?_⟩
  · simpa only [cmap_id] using cmap_mem_incOn_of_maps (f := id) monotone_id
      (fun _ => True.intro) (ordNerveChain3_mem_inc v)
  · erw [← cmap_bdry, hbcN, map_zero]
  · erw [← hz, hze, map_add, ordNerveChain2_ordBoundary3]
    congr 1
    exact ordNerveChain2_chain2 Subtype.val monotone_subtypeVal b

open FreeAbelianGroup

/-! Explicit oriented chains of the polygon's triangulation, before identifying its sides. -/

def flagEdge {P : Type} (a b e : P) := of [a, e] - of [b, e]

def triangleFlagChain {P : Type} (a b c ab bc ca t : P) :=
  (of [a, ab, t] - of [b, ab, t]) +
  (of [b, bc, t] - of [c, bc, t]) +
  (of [c, ca, t] - of [a, ca, t])

theorem bdry_triangleFlagChain {P : Type} (a b c ab bc ca t : P) :
    Nerve.bdry (triangleFlagChain a b c ab bc ca t) =
      flagEdge a b ab + flagEdge b c bc + flagEdge c a ca := by
  simp only [triangleFlagChain, map_add, map_sub, Nerve.bdry_of,
    Nerve.bdryOn_cons, Nerve.bdryOn_nil, map_zero, sub_zero, Nerve.consMap_of]
  unfold flagEdge
  abel

theorem flagTriangle_mem_inc {P : Type} [Preorder P] {a e t : P}
    (hae : a ≤ e) (het : e ≤ t) : of [a, e, t] ∈ Nerve.Inc P :=
  Nerve.of_mem_inc (by simp_all)

theorem triangleFlagChain_mem_inc {P : Type} [Preorder P] {a b c ab bc ca t : P}
    (ha : a ≤ ab) (hb : b ≤ ab) (hb' : b ≤ bc) (hc : c ≤ bc)
    (hc' : c ≤ ca) (ha' : a ≤ ca) (hab : ab ≤ t) (hbc : bc ≤ t) (hca : ca ≤ t) :
    triangleFlagChain a b c ab bc ca t ∈ Nerve.Inc P := (Nerve.Inc P).add_mem
    ((Nerve.Inc P).add_mem
      ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc ha hab) (flagTriangle_mem_inc hb hab))
      ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc hb' hbc) (flagTriangle_mem_inc hc hbc)))
    ((Nerve.Inc P).sub_mem (flagTriangle_mem_inc hc' hca) (flagTriangle_mem_inc ha' hca))

end FiniteChains.Davis
