module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvAnchor

/-!
# The sweep (WP-D), stage 3: the invariant after a key with an anchored chord (main lemma)

`evInv_anchor`: at a key `K` of the `C₁` part carrying an anchored chord `Z` (attached also at a
position of the open right stretch), with no chord at `K` attached at offset `0` (no pocket), the
label set made of the side labels of the anchored chords at `K` satisfies `EvInv` at `K`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc)
open WalkEmbed

namespace Sweep

section Anchor2

variable {Q : Polygon} {S₂ Λ : Set (Set Point)} {pK pz pa qb qc p : ℕ} {tK tz s ta sb sc t : ℝ}
  {Z Ra c s' G : Set Point}

variable {J : Merge.Junction}

/-- `e` bounds the region faced just after `(pK, tK)`. -/
def AftChord (J : Merge.Junction) (S₂ : Set (Set Point)) (pK : ℕ) (tK : ℝ) (e : Set Point) :
    Prop :=
  ∀ R ∈ J.whole.model.regions (J.F₂plus S₂), AfterFaces J.whole.model pK tK R →
    ∃ ρ, (ρ = 1 ∨ ρ = -1) ∧ J.whole.model.SideOf ρ e R

/-- **Case A**: the position just after `K` is not enclosed: the region after `K` has a valid
label set. -/
theorem anchor_caseA (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hLst : (Lst J) ≤ J.oW (pK + tK)) (hZ : Z ∈ J.F₂plus S₂)
    (hZK : J.whole.model.W.SideAttach Z pK tK)
    (hZz : J.whole.model.W.SideAttach Z pz tz) (hzL : J.oW (pz + tz) < Lst J)
    (hlab : ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK → ¬ EvBrk J e →
      (AftChord J S₂ pK tK e ∨ ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e' pK tK →
        e' ≠ e → EvBrk J e') → EvSideLab J S₂ Λ e)
 (hRa : Ra ∈ J.whole.model.regions (J.F₂plus S₂))
    (hWa : AfterFaces J.whole.model pK tK Ra)
    (hncy : ¬ J.whole.model.IsCut (J.F₂plus S₂) (pK + (tK + s)))
    (hoy : J.oW (pK + (tK + s)) = J.oW (pK + tK) + s) (hs0 : 0 < s) (hs1 : tK + s < 1)
    (hgapy : ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x →
      x < J.whole.model.W.n →
        ¬ (J.oW (pK + tK) < J.oW x ∧ J.oW x < J.oW (pK + (tK + s))))
    (hEy : ¬ EvEncl J S₂ (J.oW (pK + (tK + s)))) : EvVal J S₂ Λ Ra := by
  have hS₂a := hS₂.2.1
  have hS₂f := hS₂.1
  have hC := auto corr_right0 J
  have hZnb : ¬ EvBrk J Z := fun h => by have := h pz tz hZz; linarith
  obtain ⟨X, Y, dX, dY, -, hY, hXK, hYK, hdX, hdY, hall, haft, hbef, -⟩ :=
    keyStruct (Or.inl ⟨J.whole, hP, rfl⟩) hF hZ hZK
  by_cases hYb : EvBrk J Y
  · exfalso
    obtain ⟨pb, tb, hB, hBne⟩ := hC.hM.other_attach (hC.hF hY) hYK
    have hBL := hYb pb tb hB
    rcases lt_or_gt_of_ne (by
        intro h
        obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hB.1 hpK hB.2.1 hB.2.2.1 htK0 htK1 h
        grind) with hlt | hgt
    · -- `Y` closes at `K`: the region before `K` is on a side of `Z`, faced inside `Y`'s arc
      obtain ⟨Rb, hRb, hWb, q, u, hq, hu, -, hfq, h1, h2, -⟩ := before_region_exists' hP hS₂a hS₂f
        hpK htK0 htK1 (by grind)
        (show 0 < J.oW (pK + tK) - J.oW (pb + tb) by linarith)
      have hRbZ := hbef Rb hRb hWb
      rw [show X = Z by
          grind] at hRbZ
      exact side_comp_off hP hS₂a hS₂f hY hZ hB hYK hlt hZz (by grind) hRb hRbZ hq hu
        (by linarith) h2 hfq
    · -- `Y` opens at `K`: the position just after `K` is enclosed
      exact hEy ⟨Y, hY, pK, pb, tK, tb, hYK, hB, hBne.symm, hLst, by grind,
        Or.inl (by
          rcases lt_or_ge (J.oW (pK + (tK + s))) (J.oW (pb + tb)) with h | h
          · omega
          · exfalso
            rcases h.lt_or_eq with h | h
            · obtain ⟨k0, k1⟩ := attach_key_mem hB
              exact hgapy _ ⟨Y, hY, pb, tb, hB, rfl⟩ k0 k1 (by grind)
            · obtain ⟨k0, k1⟩ := attach_key_mem hB
              have hk := Corr.key_mem hpK (by grind) hs1
              exact hncy ⟨Y, hY, pb, tb, hB, off_inj (Nat.cast_nonneg _) (by exact_mod_cast hC.hg) hk.1 hk.2 k0 k1 (by rw [← oW_eq, ← oW_eq]; grind)⟩)⟩
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = -dY := by grind
    have hρ : -dY = 1 ∨ -dY = -1 := by rcases hdY.cases with h | h <;> grind
    exact hlab Y hY hYK hYb (Or.inl fun R hR hW => by grind) Ra hRa (-dY) hρ (haft Ra hRa hWa)

/-- **The second piece is alone at its far end**: `c` and `s'` tie at `B`, `s'` is attached also at
`C`, both beyond the start, `C` not an attachment of `c`; then `s'` is the only chord at `C` (three
chords would be pieces of one chord of `S₂`). -/
theorem alone_far (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (hNTV : NoTieV J S₂) (hc : c ∈ J.F₂plus S₂)
    (hs' : s' ∈ J.F₂plus S₂) (hcs : c ≠ s')
    (hcA : J.whole.model.W.SideAttach c pa ta) (hcB : J.whole.model.W.SideAttach c qb sb)
    (hsB : J.whole.model.W.SideAttach s' qb sb)
    (hsC : J.whole.model.W.SideAttach s' qc sc) (hLB : (Lst J) < J.oW (qb + sb))
    (hLC : (Lst J) < J.oW (qc + sc)) (hCa : J.oW (qc + sc) ≠ J.oW (pa + ta))
    (hCb : J.oW (qc + sc) ≠ J.oW (qb + sb)) (hab : J.oW (pa + ta) ≠ J.oW (qb + sb)) :
    ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e qc sc → e = s' := by
  have hC := auto corr_right0 J
  intro e he hE
  by_contra hne
  have hout : ∀ {q : ℕ} {u : ℝ}, (Lst J) < J.oW (q + u) →
      ¬ (0 < J.oW (q + u) ∧ J.oW (q + u) < Lst J) := by grind
  have hDC : J.whole.model.W.sidePt qc sc ∈ J.right.dom := by
    rcases tie_dom hP hS₂ hS₂f hs' he (Ne.symm hne) hsC hE (hout hLC) with h | h
    · omega
    · exact (auto hNTV s' hs' e he (Ne.symm hne) qc sc).elim
  have hDB : J.whole.model.W.sidePt qb sb ∈ J.right.dom := by
    rcases tie_dom hP hS₂ hS₂f hc hs' hcs hcB hsB (hout hLB) with h | h
    · omega
    · exact (auto hNTV c hc s' hs' hcs qb sb).elim
  obtain ⟨p₁, hp₁, hs'1, he1⟩ := tie_parent J hP hS₂ hs' he hne hsC hE hDC
  obtain ⟨p₂, hp₂, hc2, hs'2⟩ := auto tie_parent J hP hS₂ hc hs' (Ne.symm hcs)
  have hpp := parent_unique hS₂ hp₁ hp₂
    (pt_ne_of_off_ne hP hS₂ hS₂f hs' hsB hsC (Ne.symm hCb)) (hs'1 hsB.2.2.2.1)
    (hs'1 hsC.2.2.2.1) (hs'2 hsB.2.2.2.1) (hs'2 hsC.2.2.2.1)
  subst hpp
  rcases pieces_le_two hP hS₂ hp₁ hc hs' he hc2 hs'1 he1 hcB hsB hE hDB hDB hDC with h | h | h
  · grind
  · subst h
    rcases key_of_two hC.hM (hC.hF hc) hcA hcB (pt_ne_of_off_ne hP hS₂ hS₂f hc hcA hcB hab) hE with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals grind
  grind

set_option hygiene false

local macro "intro_e" : tactic => `(tactic| (
    intro e he heZ q u hQ h1 h2 q' u' hQ'
    by_cases hec : e = Y
    · subst hec
      rcases hcatt q' u' hQ' with h | h <;> rw [h] <;> constructor <;> linarith
    by_cases hes : e = X''
    · subst hes
      rcases key_of_two hM hs'A hs'B hC' hC'ne.symm hQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        constructor <;> linarith
    rcases h1.lt_or_eq with h1 | h1))

local macro "obtain_Ra" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, Ra'', hRa'', hWa''⟩ := after_region_exists hM hC.hF hC.hfin hC.hg hC'.1
      hC'.2.1 hC'.2.2.1
    have hRa''s := haft'' Ra'' hRa'' hWa''
    rw [hdY''e, neg_neg, hY''s] at hRa''s))

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂)
  (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hNTV : NoTieV J S₂)
  (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1) (hLst : (Lst J) ≤ J.oW (pK + tK))
  (hZ : Z ∈ J.F₂plus S₂) (hZK : J.whole.model.W.SideAttach Z pK tK)
  (hZz : J.whole.model.W.SideAttach Z pz tz) (hzL : J.oW (pz + tz) < Lst J)
  (hnp : ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK → ∀ q s, J.whole.model.W.SideAttach e q s → J.oW (q + s) ≠ 0)
  (hlab : ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK → ¬ EvBrk J e → (AftChord J S₂ pK tK e ∨ ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e' pK tK → e' ≠ e → EvBrk J e') → EvSideLab J S₂ Λ e)
include hP hS₂ hF hNTV hpK htK0 htK1 hLst hZ hZK hZz hzL hnp hlab

/-- **Case B**: the position just after `K` is enclosed: a bracket `c` opens at `K` (with `Z`, a
tie) and closes before `x`; the region at `x` is the middle region of the tie at `K`, on a side of
`Z`. -/
theorem anchor_caseB
    (hp : p < J.whole.model.W.n) (ht : t ∈ Ioo 0 1)
    (hnc : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + t))
    (hbr : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      J.oW (pK + tK) < J.oW (q + s) → J.oW (q + s) < J.oW (p + t) → EvBrk J e)
    (hEx : ¬ EvEncl J S₂ (J.oW (p + t)))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) (hf : J.whole.model.Faces p t G)
 (hs0 : 0 < s) (hs1 : tK + s < 1)
    (hncy : ¬ J.whole.model.IsCut (J.F₂plus S₂) (pK + (tK + s)))
    (hoy : J.oW (pK + (tK + s)) = J.oW (pK + tK) + s) (hyx : J.oW (pK + (tK + s)) < J.oW (p + t))
    (hgapy : ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x →
      x < J.whole.model.W.n →
        ¬ (J.oW (pK + tK) < J.oW x ∧ J.oW x < J.oW (pK + (tK + s))))
 (hRa : Ra ∈ J.whole.model.regions (J.F₂plus S₂))
    (hWa : AfterFaces J.whole.model pK tK Ra)
    (hfy : J.whole.model.Faces pK (tK + s) Ra)
    (hEy : EvEncl J S₂ (J.oW (pK + (tK + s)))) : EvVal J S₂ Λ G := by
  have hS₂a := hS₂.2.1
  have hS₂f := hS₂.1
  have hC := auto corr_right0 J
  have hM := hC.hM
  have_hGM
  set o' := J.oW (pK + tK) with ho'
  set oy := J.oW (pK + (tK + s)) with hoydef
  set ox := J.oW (p + t) with hoxdef
  have hZnb : ¬ EvBrk J Z := fun h => by have := h pz tz hZz; linarith
  -- attachments are not at `y` nor at `x`, and offsets determine positions
  have hcg : ∀ e ∈ J.F₂plus S₂, ∀ q u, J.whole.model.W.SideAttach e q u →
      ¬ (o' < J.oW (q + u) ∧ J.oW (q + u) < oy) := fun e he q u hA => by
    obtain ⟨k0, k1⟩ := attach_key_mem hA
    exact hgapy _ ⟨e, he, q, u, hA, rfl⟩ k0 k1
  have hnex : ∀ e ∈ J.F₂plus S₂, ∀ q u, J.whole.model.W.SideAttach e q u →
      J.oW (q + u) ≠ ox := fun e he q u hA h => by
    obtain ⟨k0, k1⟩ := attach_key_mem hA
    obtain_x0
    exact hnc ⟨e, he, q, u, hA, off_inj (Nat.cast_nonneg _) (by exact_mod_cast hC.hg) x0 x1 k0 k1 (by exact h.symm)⟩
  have hposK : ∀ {q : ℕ} {u : ℝ}, q < J.whole.model.W.n → 0 ≤ u → u < 1 →
      J.oW (q + u) = o' → q = pK ∧ u = tK := fun hq hu0 hu1 h =>
    auto pos_eq_of_oW
  -- the enclosing chord of `y` is a bracket opening at `K`
  obtain ⟨c, hc, qa, qb, sa, sb, hA, hB, hAB, hLa, hay, hby⟩ := hEy
  have hqa : J.oW (qa + sa) ≤ o' := by
    by_contra h; push Not at h; exact hcg c hc qa sa hA ⟨h, hay⟩
  rcases hby with hby | hby
  swap
  · -- a pocket
    exfalso
    rcases hqa.lt_or_eq with h | h
    · exact hEx ⟨c, hc, qa, qb, sa, sb, hA, hB, hAB, hLa, by linarith, Or.inr hby⟩
    · obtain ⟨rfl, rfl⟩ := hposK hA.1 hA.2.1 hA.2.2.1 h
      exact hnp c hc hA qb sb hB hby
  have hcZ : c ≠ Z := by
    rintro rfl
    rcases key_of_two hM (hC.hF hc) hA hB hAB hZz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hqa' : J.oW (qa + sa) = o' := by
    rcases hqa.lt_or_eq with h | h
    · exact absurd (anchor_not_inside hP hS₂a hS₂f hZ hc hcZ.symm hZK hZz hA hB h (by linarith)
        (by linarith)) id
    · exact h
  obtain ⟨hq1, hq2⟩ := hposK hA.1 hA.2.1 hA.2.2.1 hqa'
  rw [hq1, hq2] at hA hAB
  clear hq1 hq2 hqa hqa' hay hLa
  -- `c` closes before `x`
  have hbx : J.oW (qb + sb) < ox := by
    rcases lt_or_ge (J.oW (qb + sb)) ox with h | h
    · exact h
    · rcases h.lt_or_eq with h | h
      · exact absurd ⟨c, hc, pK, qb, tK, sb, hA, hB, hAB, hLst, by linarith, Or.inl h⟩ hEx
      · exact absurd h.symm (hnex c hc qb sb hB)
  have hKqb : o' < J.oW (qb + sb) := by linarith
  -- the structure at `K`: `X = Z`, `Y = c`
  obtain ⟨X, Y, dX, dY, hX, hY, hXK, hYK, hdX, hdY, hall, haft, hbef, hmid, hXY⟩ :=
    keyStruct hGM hF hZ hZK
  have hXZ : X = Z := by
    rcases hall Z hZ hZK with h | h
    · exact h.symm
    · exact absurd h.symm (by
          rintro rfl
          exact side_comp_off hP hS₂a hS₂f hc hY hA hB hKqb hZz (Or.inl (by linarith)) hRa (haft Ra hRa hWa) hpK
            ⟨by linarith, hs1⟩ (by linarith) (by linarith) hfy)
  have hYc : Y = c := by
    rcases hall c hc hA with h | h
    · exact absurd (h.trans hXZ) hcZ
    · exact h.symm
  subst hXZ hYc
  obtain ⟨Mk, hMk, hMks⟩ := side_region_exists hM hC.hF hC.hfin hc
    (show dY = 1 ∨ dY = -1 from hdY.cases)
  suffices hGM' : G = Mk by rw [hGM']; exact hlab X hX hXK hZnb (Or.inr fun e' he' hA' hne => by
                                             rcases hall e' he' hA' with h | h
                                             · exact absurd h hne
                                             · rw [h]; exact fun q u hQ => by
                                                           rcases key_of_two hM (hC.hF hc) hA hB hAB hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) Mk hMk (-dX) (by rcases hdX.cases with h | h <;> simp [h]) ((hmid (fun h => hcZ h.symm) Mk hMk).1 hMks)
  -- `c` at `qb`
  have hcA := F₂plus_subset J hS₂a hc
  have hdq := dirAt_other hP hcA hA hB hAB hdY
  obtain ⟨X', Y', dX', dY', hX', hY', hXq, hYq, hdX', hdY', hall', haft', hbef', hmid', hXY'⟩ :=
    auto keyStruct
  obtain ⟨zc, hzc, hzcD⟩ := auto exists_mem_dom
  obtain ⟨-, -, -, -, Ra', hRa', hWa'⟩ := after_region_exists hM hC.hF hC.hfin hC.hg hB.1 hB.2.1
    hB.2.2.1
  obtain ⟨s₁, hs₁0, hs₁ε, hs₁1, hfy₁, hncy₁, hoy₁, hgapy₁⟩ := after_pos_eps hP hS₂a hS₂f hB.1
    hB.2.1 hB.2.2.1 hWa' (show 0 < ox - J.oW (qb + sb) by linarith)
  have hy₁x : J.oW (qb + (sb + s₁)) < ox := by linarith
  -- the region at `x` from a non-enclosed position before it
  have hGfrom : ∀ {q : ℕ} {u : ℝ} {R : Set Point}, q < J.whole.model.W.n →
      u ∈ Ioo 0 1 → ¬ J.whole.model.IsCut (J.F₂plus S₂) (q + u) →
      o' < J.oW (q + u) → J.oW (q + u) < ox → ¬ EvEncl J S₂ (J.oW (q + u)) →
      R ∈ J.whole.model.regions (J.F₂plus S₂) → J.whole.model.Faces q u R → R = G :=
    fun hq hu hncq h1 h2 hE hR hfq => auto evGL hP hS₂a hS₂f hq hp hu ht hncq hnc h2 hE hEx
      fun e he q' u' hQ h3 h4 => hbr e he q' u' hQ (by linarith) h4
  -- chords at `K` other than `Z` and `c`
  have hatK : ∀ e ∈ J.F₂plus S₂, ∀ q u, J.whole.model.W.SideAttach e q u →
      J.oW (q + u) = o' → e = X ∨ e = Y := fun e he q u hQ h => by
    obtain ⟨rfl, rfl⟩ := hposK hQ.1 hQ.2.1 hQ.2.2.1 h
    exact hall e he hQ
  -- chords at `qb`
  have hatB : ∀ e ∈ J.F₂plus S₂, ∀ q u, J.whole.model.W.SideAttach e q u →
      J.oW (q + u) = J.oW (qb + sb) → e = X' ∨ e = Y' := fun e he q u hQ h => by
    obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hQ.1 hB.1 hQ.2.1 hQ.2.2.1 hB.2.1 hB.2.2.1 h
    exact hall' e he hQ
  -- the attachments of `c`
  have hcatt : ∀ q u, J.whole.model.W.SideAttach Y q u →
      J.oW (q + u) = o' ∨ J.oW (q + u) = J.oW (qb + sb) := fun q u hQ => by
    rcases key_of_two hM hcA hA hB hAB hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases htie : X' = Y'
  · -- `c` alone at `qb`
    subst htie
    have hYX' : Y = X' := by rcases hall' Y hY hB with h | h <;> exact h
    have hdY' : dY' = -dY := by
      have := hdY'
      rw [← hYX'] at this
      exact auto dirAt_unique
    rw [← (fun R hR hRs => sideOf_eq hR hMk hRs hMks hzc hzcD) Ra' hRa' (by
        have := haft' Ra' hRa' hWa'
        rw [hdY', neg_neg, ← hYX'] at this
        exact this)]
    exact (hGfrom hB.1 ⟨by linarith [hB.2.1], hs₁1⟩ hncy₁ (by linarith) hy₁x (by
        refine noEncl_of_closed hP hS₂a hS₂f hZ hZK hZz hzL hLst hKqb.le ?_ (by linarith)
          hy₁x (fun e he q u hQ h => hgapy₁ _ ⟨e, he, q, u, hQ, rfl⟩ (attach_key_mem hQ).1
            (attach_key_mem hQ).2 h) hEx
        intro e he heZ q u hQ h1 h2 q' u' hQ'
        by_cases hec : e = Y
        · subst hec
          rcases hcatt q' u' hQ' with h | h <;> rw [h] <;> constructor <;> linarith
        rcases h1.lt_or_eq with h1 | h1
        · rcases h2.lt_or_eq with h2 | h2
          · exact closed_nested hP hS₂a hS₂f hc he (Ne.symm hec) hA hB hKqb hQ h1 h2 hQ'
          · rcases hatB e he q u hQ h2 with h | h <;> exact absurd (h.trans hYX'.symm) hec
        · rcases hatK e he q u hQ h1.symm with h | h
          · exact absurd h heZ
          · exact absurd h hec) hRa'
      hfy₁).symm
  · -- a tie at `qb`: `c` and the other chord `s'`
    obtain ⟨s', hs', hs'B, hs'c, hcase⟩ : ∃ s' ∈ J.F₂plus S₂,
        J.whole.model.W.SideAttach s' qb sb ∧ s' ≠ Y ∧
        ((Y = X' ∧ s' = Y') ∨ (Y = Y' ∧ s' = X')) := by
      rcases hall' Y hY hB with h | h
      · exact ⟨Y', hY', hYq, fun h' => htie (h.symm.trans h'.symm), Or.inl ⟨h, rfl⟩⟩
      · exact ⟨X', hX', hXq, fun h' => htie (h'.trans h), Or.inr ⟨h, rfl⟩⟩
    have hs'brk := hbr s' hs' qb sb hs'B hKqb hbx
    have hs'Z : s' ≠ X := fun h => hZnb (h ▸ hs'brk)
    -- the direction of `s'` at `qb` is `dY`
    have hs'A := F₂plus_subset J hS₂a hs'
    have hds : DirAt J.whole.model.W s' qb sb dY := by
      rcases hM.tie_pair hC.hF hc hs' (Ne.symm hs'c) hB hs'B with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := dirAt_unique hP hcA (Or.inl ⟨rfl, h1⟩) hdq
        exact Or.inr ⟨by linarith, h2⟩
      · have := dirAt_unique hP hcA (Or.inr ⟨rfl, h1⟩) hdq
        exact Or.inl ⟨by linarith, h2⟩
    -- the other attachment of `s'`
    obtain ⟨qc, sc, hC', hC'ne⟩ := hM.other_attach (hC.hF hs') hs'B
    have hLc := hs'brk qc sc hC'
    have hcb : J.oW (qc + sc) ≠ J.oW (qb + sb) := by
      intro h
      obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hC'.1 hB.1 hC'.2.1 hC'.2.2.1 hB.2.1 hB.2.2.1 h
      exact hC'ne rfl
    have hcK : o' < J.oW (qc + sc) := by
      rcases lt_or_ge o' (J.oW (qc + sc)) with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h | h
        · exact anchor_not_inside hP hS₂a hS₂f hZ hs' (Ne.symm hs'Z) hZK hZz hC' hs'B h hKqb
            (by linarith)
        · rcases hatK s' hs' qc sc hC' h with h' | h'
          · exact hs'Z h'
          · exact hs'c h'
    have hcx : J.oW (qc + sc) < ox := by
      rcases lt_or_ge (J.oW (qc + sc)) ox with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h | h
        · exact hEx ⟨s', hs', qb, qc, sb, sc, hs'B, hC', hC'ne.symm, by linarith, hbx, Or.inl h⟩
        · exact hnex s' hs' qc sc hC' h.symm
    -- `s'` is alone at `qc`
    have halone :=
      alone_far hP hS₂a hS₂f hNTV hc hs' (Ne.symm hs'c) hA hB hs'B hC' (by linarith) (by linarith)
        (by linarith) hcb (by linarith)
    have hdsC :=
      dirAt_other hP hs'A hs'B hC' hC'ne.symm hds
    obtain ⟨X'', Y'', dX'', dY'', hX'', hY'', hXc, hYc, hdX'', hdY'', hall'', haft'', hbef'', -,
      -⟩ := auto keyStruct
    have hX''s := halone X'' hX'' hXc
    have hY''s := halone Y'' hY'' hYc
    subst hX''s
    have hdY''e := dirAt_unique hP hs'A (hY''s ▸ hdY'') hdsC
    obtain ⟨zs, hzs, hzsD⟩ := auto exists_mem_dom
    rcases hcase with ⟨hYX', hs'Y'⟩ | ⟨hYY', hs'X'⟩
    · -- (a) `c` bounds the region before `qb`, `s'` the one after
      have hdY'e : dY' = dY := by
        rw [← hs'Y'] at hdY'; exact dirAt_unique hP hs'A hdY' hds
      rcases lt_or_gt_of_ne hcb with hlt | hgt
      · -- (iii) `qc` before `qb`: the region before `qc` is the region after `qb`: impossible
        exfalso
        obtain ⟨Rb', hRb', hWb', w, u, hw, hu, -, hfw, h1, h2, -⟩ := before_region_exists' hP hS₂a
          hS₂f hC'.1 hC'.2.1 hC'.2.2.1 (by linarith) (show 0 < J.oW (qc + sc) - o' by linarith)
        have hRb's := hbef'' Rb' hRb' hWb'
        rw [dirAt_unique hP hs'A hdX'' hdsC] at hRb's
        have heq := (fun hR hR' h h' => sideOf_eq hR hR' h h' hzs hzsD) hRb' hRa' hRb's (by
            have := haft' Ra' hRa' hWa'
            rw [hdY'e, ← hs'Y'] at this; exact this)
        subst heq
        exact faced_both_off hP hS₂a hS₂f hc hA hB hKqb hRb' hw hB.1 hu
          ⟨by linarith [hB.2.1], hs₁1⟩ (by linarith) (by linarith) (Or.inr (by linarith))
          hfw hfy₁
      · -- (iv) `qc` after `qb`: the region after `qc` is the middle region at `K`
        obtain_Ra
        obtain ⟨s₂, hs₂0, hs₂ε, hs₂1, hfy₂, hncy₂, hoy₂, hgapy₂⟩ := after_pos_eps hP hS₂a hS₂f hC'.1
          hC'.2.1 hC'.2.2.1 hWa'' (show 0 < ox - J.oW (qc + sc) by linarith)
        rw [← (fun hR hR' h h' => sideOf_eq hR hR' h h' hzs hzsD) hRa'' hMk hRa''s (by
              have := (hmid' (by rw [← hYX', ← hs'Y']; exact hs'c.symm) Mk hMk).2
              rw [hdY'e, show dX' = -dY by
                  rw [← hYX'] at hdX'; exact dirAt_unique hP hcA hdX' hdq, neg_neg, ← hYX', ← hs'Y'] at this
              exact this hMks)]
        exact (hGfrom hC'.1 ⟨by linarith [hC'.2.1], hs₂1⟩ hncy₂ (by linarith)
          (by linarith) (by
            refine noEncl_of_closed hP hS₂a hS₂f hZ hZK hZz hzL hLst (by linarith) ?_
              (by linarith) (by linarith)
              (fun e he q u hQ h => hgapy₂ _ ⟨e, he, q, u, hQ, rfl⟩ (attach_key_mem hQ).1
                (attach_key_mem hQ).2 h) hEx
            intro_e
            · rcases lt_trichotomy (J.oW (q + u)) (J.oW (qb + sb)) with h3 | h3 | h3
              · have := closed_nested hP hS₂a hS₂f hc he (Ne.symm hec) hA hB hKqb hQ h1 h3 hQ'
                constructor <;> linarith [this.1, this.2]
              · rcases hatB e he q u hQ h3 with h | h
                · exact absurd (h.trans hYX'.symm) hec
                · exact absurd (h.trans hs'Y'.symm) hes
              · rcases h2.lt_or_eq with h2 | h2
                · have := closed_nested hP hS₂a hS₂f hs' he (Ne.symm hes) hs'B hC' hgt hQ h3 h2 hQ'
                  constructor <;> linarith [this.1, this.2]
                · obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hQ.1 hC'.1 hQ.2.1 hQ.2.2.1 hC'.2.1
                    hC'.2.2.1 h2
                  exact absurd (halone e he hQ) hes
            · rcases hatK e he q u hQ h1.symm with h | h
              · exact absurd h heZ
              · exact absurd h hec) hRa'' hfy₂).symm
    · -- (b) `s'` bounds the region before `qb`, `c` the one after
      rcases lt_or_gt_of_ne hcb with hlt | hgt
      · -- (iii) `qc` before `qb`: the position after `qb` is not enclosed
        rw [← (fun R hR hRs => sideOf_eq hR hMk hRs hMks hzc hzcD) Ra' hRa' (by
              have := haft' Ra' hRa' hWa'
              rw [show dY' = -dY by
                  rw [← hYY'] at hdY'; exact dirAt_unique hP hcA hdY' hdq, neg_neg, ← hYY'] at this; exact this)]
        exact (hGfrom hB.1 ⟨by linarith [hB.2.1], hs₁1⟩ hncy₁ (by linarith) hy₁x (by
            refine noEncl_of_closed hP hS₂a hS₂f hZ hZK hZz hzL hLst hKqb.le ?_
              (by linarith) hy₁x (fun e he q u hQ h => hgapy₁ _ ⟨e, he, q, u, hQ, rfl⟩
                (attach_key_mem hQ).1 (attach_key_mem hQ).2 h) hEx
            intro_e
            · rcases h2.lt_or_eq with h2 | h2
              · exact closed_nested hP hS₂a hS₂f hc he (Ne.symm hec) hA hB hKqb hQ h1 h2 hQ'
              · rcases hatB e he q u hQ h2 with h | h
                · exact absurd (h.trans hs'X'.symm) hes
                · exact absurd (h.trans hYY'.symm) hec
            · rcases hatK e he q u hQ h1.symm with h | h
              · exact absurd h heZ
              · exact absurd h hec)
          hRa' hfy₁).symm
      · -- (iv) `qc` after `qb`: the region after `qc` is the region before `qb`: impossible
        exfalso
        obtain ⟨Rb, hRb, hWb, w, u, hw, hu, -, hfw, h1, h2, -⟩ := before_region_exists' hP hS₂a
          hS₂f hB.1 hB.2.1 hB.2.2.1 (by linarith) (show 0 < J.oW (qb + sb) - o' by linarith)
        have hRbs := hbef' Rb hRb hWb
        rw [show dX' = dY by
            rw [← hs'X'] at hdX'; exact dirAt_unique hP hs'A hdX' hds, ← hs'X'] at hRbs
        obtain_Ra
        have heq := (fun hR hR' h h' => sideOf_eq hR hR' h h' hzs hzsD) hRa'' hRb hRa''s hRbs
        subst heq
        obtain ⟨s₂, hs₂0, hs₂ε, hs₂1, hfy₂, -, hoy₂, -⟩ := after_pos_eps hP hS₂a hS₂f hC'.1
          hC'.2.1 hC'.2.2.1 hWa'' (show 0 < 1 by norm_num)
        exact faced_both_off hP hS₂a hS₂f hc hA hB hKqb hRa'' hw hC'.1 hu
          ⟨by linarith [hC'.2.1], hs₂1⟩ (by linarith) (by linarith)
          (Or.inr (by linarith)) hfw hfy₂

/-- **The invariant after a key with an anchored chord.**  At a key `K` of the `C₁` part carrying an
anchored chord `Z` (attached also at offset in `(0, Lst)`) and no chord attached at offset `0`, a
label set containing the side labels of every non-bracket chord at `K` satisfies `EvInv` at `K`. -/
theorem evInv_anchor :
    EvInv J S₂ (J.oW (pK + tK)) Λ := by
  intro_p_2
  have_hC
  obtain ⟨-, -, -, -, Ra, hRa, hWa⟩ := after_region_exists hC.hM hC.hF hC.hfin hC.hg hpK htK0 htK1
  obtain ⟨s, hs0, hsε, hs1, hfy, hncy, hoy, hgapy⟩ := after_pos_eps hP hS₂.2.1 hS₂.1 hpK htK0 htK1 hWa
    (show 0 < J.oW (p + t) - J.oW (pK + tK) by linarith)
  by_cases hEy : EvEncl J S₂ (J.oW (pK + (tK + s)))
  · exact auto anchor_caseB hP hS₂ hF hNTV hpK htK0 htK1 hLst hZ hZK hZz hzL hnp hlab hp ht hnc hbr hEx
      hG hf hs0 hs1 hncy hoy _ hgapy hRa hWa hfy hEy
  · have hRaG := auto evGL hP hS₂.2.1 hS₂.1 hpK hp _ ht hncy hnc _ hEy hEx
      _ hRa hG hfy hf
    grind [anchor_caseA]
