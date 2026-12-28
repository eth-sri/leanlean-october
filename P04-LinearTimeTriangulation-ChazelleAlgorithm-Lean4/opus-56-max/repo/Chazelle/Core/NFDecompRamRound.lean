module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamRP

/-!
# Tree decomposition (WP-C), part 19: one round on the RAM realises `next`

* `round_mem`: the memory after the four passes of a round holds `next` of the memory before it
  (read through `rsOf`), with `top`, `best` the fields written by the top pass.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

section nowr

variable {x k : ℕ} {c c' : Config}

/-- The numeric register written by an instruction, if any. -/
def ndst : Instr → Option ℕ
  | .inputSize r => some r
  | .constN r _ => some r
  | .copyN r _ => some r
  | .addN r _ _ => some r
  | .subN r _ _ => some r
  | .loadN r _ => some r
  | _ => none

/-- The statement never writes the numeric register `x`. -/
def NoWr (x : ℕ) : Stmt → Bool
  | .skip => true
  | .instr i => ndst i != some x
  | .seq s t => NoWr x s && NoWr x t
  | .ifLtN _ _ t e => NoWr x t && NoWr x e
  | .ifLtR _ _ t e => NoWr x t && NoWr x e
  | .whileLtN _ _ b => NoWr x b
  | .whileLtR _ _ b => NoWr x b

variable {P : Polygon} {W : ℕ}

/-- An instruction not writing the numeric register `x` keeps it. -/
theorem nreg_effect {ins : Instr} (he : ins.effect P c = some c')
    (hx : ndst ins ≠ some x) : c'.nreg x = c.nreg x := by
  cases ins <;> simp only [ndst, ne_eq, Option.some.injEq] at hx <;> simp [Instr.effect] at he
  all_goals first
    | (subst he; rfl)
    | (subst he; grind)
    | (obtain ⟨-, rfl⟩ := he; rfl)

/-- A register a statement never writes keeps its value. -/
theorem nreg_of_noWr {s : Stmt} (h : Exec P W s c c' k)
    (hs : NoWr x s = true) : c'.nreg x = c.nreg x := by
  induction h with
  | skip _ => rfl
  | instr _ he _ _ =>
    grind [NoWr, nreg_effect]
  | seq _ _ ih1 ih2 =>
    grind [NoWr]
  | ifLtN_true _ _ ih => grind [NoWr]
  | ifLtN_false _ _ ih => grind [NoWr]
  | ifLtR_true _ _ ih => grind [NoWr]
  | ifLtR_false _ _ ih => grind [NoWr]
  | whileLtN_false _ _ => rfl
  | whileLtN_true _ _ _ ih1 ih2 => rw [ih2 hs, ih1 hs]
  | whileLtR_false _ _ => rfl
  | whileLtR_true _ _ _ ih1 ih2 => rw [ih2 hs, ih1 hs]

/-- The round counters are written only where intended. -/
theorem noWr_passes : NoWr 60022 p1S = true ∧ NoWr 60023 p1S = true ∧ NoWr 60024 p1S = true ∧
    NoWr 60022 p2S = true ∧ NoWr 60023 p2S = true ∧ NoWr 60024 p2S = true ∧
    NoWr 60022 cpS = true ∧ NoWr 60023 cpS = true ∧ NoWr 60024 cpS = true ∧
    NoWr 60022 rootS = true ∧ NoWr 60023 rootS = true ∧
    NoWr 60022 rpS = true ∧ NoWr 60024 rpS = true := by decide

end nowr


section facts

variable {R K D : ℕ} {up dn ord pos prg pch isdn chOf : ℕ → ℕ} {σ : RS} {top best bestv : ℕ → ℕ}
variable {j : ℕ} {gc : ℕ → Finset ℕ} {cr : ℕ → ℕ}

/-- The facts on the top pass the chord and region passes rely on. -/
theorem round_facts (h : Rooted R K up dn ord pos prg pch)
    (hch : ∀ e, e < K → chOf e < R ∧ chOf e ≠ 0 ∧ pch (chOf e) = e)
    (hT : ∀ u, u < R → top u < R ∧ IsTop pch σ.rem (top u) ∧ AncX R prg pch σ.rem (top u) u)
    (hB : ∀ t, t < R → IsTop pch σ.rem t →
      (∀ c, c < R → AncX R prg pch σ.rem t c → c ≠ t → cval R prg pch σ.rem t c ≤ bestv t) ∧
      ((best t = t ∧ ∀ c, c < R → AncX R prg pch σ.rem t c → c = t) ∨
        (best t < R ∧ AncX R prg pch σ.rem t (best t) ∧ best t ≠ t ∧
          bestv t = cval R prg pch σ.rem t (best t))))
    (hI : RInv R K D prg pch isdn chOf j σ gc cr) :
    (∀ u, u < R → top (top u) = top u) ∧
    (∀ x, x < R → top x = x → best x < R ∧ (best x ≠ x → pch (best x) < R)) ∧
    (∀ t, t < R → top t = t → σ.act t = 1 → σ.side t ≠ 2 → σ.cpar t < R) ∧
    (∀ e, e < K → σ.pend e = 1 → top (chOf e) = chOf e) ∧
    (∀ r, r < R → top r ≠ r → pch r < R) ∧ top 0 = 0 := by
  have_hKR
  have top0 := auto top_self h hch hT hB hI _ (Or.inl rfl)
  refine ⟨fun u hu => auto top_self, fun x hx htx => ?_,
    fun t ht htt ha hs => ?_, fun e he hp => ?_, fun r hr htr => ?_, top0⟩
  · rcases (hB x hx ((auto top_iff).1 htx)).2 with ⟨b1, -⟩ | ⟨b1, b2, b3, -⟩
    · omega
    · refine ⟨b1, fun _ => ?_⟩
      have hnt := AncX.not_top b2 (Ne.symm b3)
      have := auto h.pch_lt
      omega
  · rcases hI.i4 t ht ((auto top_iff).1 htt) ha with ⟨h2, -⟩ | ⟨-, h2, -⟩
    all_goals omega
  · have hr := hI.i0 e he hp
    obtain ⟨c1, -, c3⟩ := hch e he
    exact top_self h hch hT hB hI c1 (auto Or.inr)
  · have := auto h.pch_lt r
    omega

end facts

section roundmem

variable {A R K : ℕ}

/-- The chord-pass and region-pass fields are disjoint. -/
theorem cpf_not_rpf {f : ℕ} (h : CPF f) : ¬ RPF f := by grind

set_option hygiene false

local macro "simp_next" : tactic => `(tactic| (
    simp only [next, rsOf, ite_eq_left hr]
    grind))

local macro "unfold_rpv" : tactic => `(tactic| (
    unfold rpv
    rw [a8 r hr, a13 r hr, a9 r hr, a14 r hr, a15 r hr, hN]
    by_cases ht : tv m2 A R 8 r = r))

local macro "rw_hN" : tactic => `(tactic| (
    rw [hN]; simp only [next, rsOf, ite_eq_right (show ¬ r < R by omega), tv]))

local macro "rw_a4" : tactic => `(tactic| (
    rw [a4 r hr, a5 r hr, a12 _ (hp' r hr ht), hN]))

local macro "have_hbr" : tactic => `(tactic| (
    have hbr := auto hb' r
    rw [a4 _ hbr, a5 _ hbr]))

local macro "by_cases_ha" : tactic => `(tactic| (
    by_cases ha : tv m0 A R 13 r = 1))

/-- **The memory of a round.** -/
theorem round_mem {m0 m2 m3 m4 : ℕ → ℕ} {root fin root' fin' : ℕ} (hK : K < R)
    (h02 : ∀ f u, f < 19 → f ≠ 7 → f ≠ 8 → f ≠ 9 → f ≠ 10 → u < R →
      fv m2 A R f u = fv m0 A R f u)
    (h23 : ∀ f u, f < 19 → u < R → fv m3 A R f u =
      if u < K ∧ CPF f then cpv m2 A R K f u else fv m2 A R f u)
    (h34 : ∀ f u, f < 19 → u < R → fv m4 A R f u =
      if RPF f then rpv m3 A R f u else fv m3 A R f u)
    (hb : ∀ r, r < R → fv m2 A R 8 r = r → fv m2 A R 13 r = 1 → fv m2 A R 9 r < R)
    (hp : ∀ r, r < R → fv m2 A R 8 r ≠ r → fv m2 A R 4 r < R)
    (hroot : root' = if fv m0 A R 13 0 = 1 then (if fv m0 A R 15 0 = 2 then
      code (tv m2 A R 9) (tv m2 A R 4) 0 else root) else root)
    (hfin : fin' = fin + ((Finset.range R).filter fun r => SingAt m3 A R r).card) :
    rsOf m4 A R root' fin' = next R K (tv m0 A R 3) (tv m0 A R 4) (tv m0 A R 5) (tv m0 A R 6)
      (tv m2 A R 8) (tv m2 A R 9) (rsOf m0 A R root fin) := by
  have t02 : ∀ f, f < 19 → f ≠ 7 → f ≠ 8 → f ≠ 9 → f ≠ 10 → tv m2 A R f = tv m0 A R f :=
    fun f hf h7 h8 h9 h10 => auto tv_congr
  have hnxt : nxt m2 A R K = next R K (tv m0 A R 3) (tv m0 A R 4) (tv m0 A R 5) (tv m0 A R 6)
      (tv m2 A R 8) (tv m2 A R 9) (rsOf m0 A R 0 0) := by
    grind [rsOf, nxt]
  set N := next R K (tv m0 A R 3) (tv m0 A R 4) (tv m0 A R 5) (tv m0 A R 6)
      (tv m2 A R 8) (tv m2 A R 9) (rsOf m0 A R root fin) with hN
  -- the chord fields
  have chord : ∀ f, CPF f → ∀ F : ℕ → ℕ, (∀ e, e < K → cpv m2 A R K f e = F e) →
      (∀ e, K ≤ e → F e = tv m0 A R f e) → tv m4 A R f = F := by
    intro f hc F hF1 hF2
    have hf : f < 19 := by unfold CPF at hc; omega
    funext e
    unfold tv
    by_cases he : e < R
    · rw [ite_eq_left he, h34 f e hf he, ite_eq_right (cpf_not_rpf hc), h23 f e hf he]
      by_cases heK : e < K
      · grind
      · rwd [ite_eq_right, hF2, tv_lt he,
          h02 f e hf (by unfold CPF at hc; omega) (by unfold CPF at hc; omega)
            (by unfold CPF at hc; omega) (by unfold CPF at hc; omega) he]
    grind [tv]
  -- the facts read by the region pass
  have a8 : ∀ x, x < R → fv m3 A R 8 x = tv m2 A R 8 x := by grind [tv]
  have a9 : ∀ x, x < R → fv m3 A R 9 x = tv m2 A R 9 x := by grind [tv]
  have a4 : ∀ x, x < R → fv m3 A R 4 x = tv m0 A R 4 x := by grind [tv]
  have a5 : ∀ x, x < R → fv m3 A R 5 x = tv m0 A R 5 x := by grind [tv]
  have a13 : ∀ x, x < R → fv m3 A R 13 x = tv m0 A R 13 x := by grind [tv]
  have a14 : ∀ x, x < R → fv m3 A R 14 x = tv m0 A R 14 x := by grind [tv]
  have a15 : ∀ x, x < R → fv m3 A R 15 x = tv m0 A R 15 x := by grind [tv]
  have a0 : ∀ x, x < R → fv m3 A R 0 x = tv m0 A R 0 x := by grind [tv]
  have a12 : ∀ e, e < R → fv m3 A R 12 e = N.pend e := fun e he => by
    rwd [h23]
    by_cases heK : e < K
    · rw [auto ite_eq_left]
      unfold cpv; rw [hnxt]; rfl
    · rwd [ite_eq_right, h02, hN]
      simp only [next, nPend, ite_eq_right heK, rsOf, tv_lt he]
  have hb' : ∀ r, r < R → tv m2 A R 8 r = r → tv m0 A R 13 r = 1 → tv m2 A R 9 r < R :=
    by grind [tv]
  have hp' : ∀ r, r < R → tv m2 A R 8 r ≠ r → tv m0 A R 4 r < R := by grind [tv]
  -- the region fields
  have region : ∀ f, RPF f → f ≠ 7 → ∀ F : ℕ → ℕ, (∀ r, r < R → rpv m3 A R f r = F r) →
      (∀ r, R ≤ r → F r = 0) → tv m4 A R f = F := by
    intro f hc hf7 F hF1 hF2
    have hf : f < 19 := by unfold RPF at hc; omega
    funext r
    unfold tv
    by_cases hr : r < R
    all_goals grind
  have eta : N = ⟨N.rem, N.pend, N.act, N.cpar, N.side, N.dpar, N.dlo, N.dhi, N.lpar, N.root,
      N.fin⟩ := rfl
  rw [eta]
  unfold rsOf
  congr 1
  · exact auto chord 11 _ _ (fun e he => by unfold cpv; rw [hnxt]; rfl)
      fun e he => by rw [hN]; simp only [next, ite_eq_right (show ¬ e < K by omega), rsOf]
  · exact auto chord 12 _ _ (fun e he => by grind)
      fun e he => by rw [hN]; simp only [next, nPend, ite_eq_right (show ¬ e < K by omega), rsOf]
  · refine region 13 (by grind) (by norm_num) _ (fun r hr => ?_) fun r hr => ?_
    · unfold_rpv
      · by_cases_ha
        · have_hbr
          simp_next
        · simp_next
      · rw_a4
        simp_next
    · rw_hN
  · refine region 14 (by grind) (by norm_num) _ (fun r hr => ?_) fun r hr => ?_
    · unfold_rpv
      · by_cases_ha
        · have_hbr
          simp_next
        · simp_next
      · rw_a4
        simp_next
    · rw_hN
  · refine region 15 (by grind) (by norm_num) _ (fun r hr => ?_) fun r hr => ?_
    · unfold_rpv
      · by_cases_ha
        · have_hbr
          simp_next
        · simp_next
      · rw_a4
        simp_next
    · rw_hN
  · exact auto chord 16 _ _ (fun e he => by unfold cpv; rw [hnxt]; rfl)
      fun e he => by rw [hN]; simp only [next, ite_eq_right (show ¬ e < K by omega), rsOf]
  · exact auto chord 17 _ _ (fun e he => by unfold cpv; rw [hnxt]; rfl)
      fun e he => by rw [hN]; simp only [next, ite_eq_right (show ¬ e < K by omega), rsOf]
  · exact auto chord 18 _ _ (fun e he => by unfold cpv; rw [hnxt]; rfl)
      fun e he => by rw [hN]; simp only [next, ite_eq_right (show ¬ e < K by omega), rsOf]
  · refine region 0 (by grind) (by norm_num) _ (fun r hr => ?_) fun r hr => ?_
    · unfold rpv
      rw [a8 r hr, a13 r hr, a9 r hr, a14 r hr, a15 r hr, a0 r hr, hN]
      by_cases ht : tv m2 A R 8 r = r
      · by_cases_ha
        · have_hbr
          simp_next
        · simp_next
      · rw_a4
        simp_next
    · rw_hN
  · rw [hroot, hN]
    have_hR0
    simp only [next, rsOf, tv_lt hR0]
    rw [auto t02 4]
  · rw [hfin, hN]
    simp only [next, rsOf]
    congr 1
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_range] at hr
    unfold SingAt
    rw [a8 r hr, a13 r hr, a9 r hr]

end roundmem

section roundram

variable {P : Polygon} {W : ℕ} {A R K D CB RB LB : ℕ}

/-- `CPFacts` only reads fields outside the chord pass. -/
theorem CPFacts.congr {m m' : ℕ → ℕ} (hF : CPFacts m A R K)
    (hs : ∀ f u, f < 19 → ¬ CPF f → u < R → fv m' A R f u = fv m A R f u) : CPFacts m' A R K := by
  have hKR := hF.hKR
  have h8 := fun u => hs 8 u (by norm_num) (by unfold CPF; omega)
  refine_hKR
  · obtain ⟨a1⟩ := hF.chOf e' he'
    grind
  · rw [h8 _ hu]; exact hF.topR u hu
  · rw [h8 _ hu, h8 _ (hF.topR u hu)]; exact hF.topTop u hu
  · rw [h8 _ hx] at htx
    obtain ⟨b1⟩ := hF.best x hx htx
    grind
  · rw [h8 _ ht] at htt; rw [(fun u => hs 13 u (by norm_num) (by unfold CPF; omega)) _ ht] at ha; rw [(fun u => hs 15 u (by norm_num) (by unfold CPF; omega)) _ ht] at hs2
    rw [(fun u => hs 14 u (by norm_num) (by unfold CPF; omega)) _ ht]; exact auto hF.cpar t

/-- The static fields (order, parent, parent chord, low flag, child endpoint) are those of `mB`. -/
def Stat (mB m : ℕ → ℕ) (A R : ℕ) : Prop :=
  ∀ f u, (f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6) → u < R → fv m A R f u = fv mB A R f u

/-- **One round on the RAM** preserves the round invariant, one round further. -/
theorem roundBody_exec {c : Config} (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) {up dn pos : ℕ → ℕ} {mB : ℕ → ℕ}
    (h : Rooted R K up dn (tv mB A R 1) pos (tv mB A R 3) (tv mB A R 4))
    (hch : ∀ e, e < K → tv mB A R 6 e < R ∧ tv mB A R 6 e ≠ 0 ∧ tv mB A R 4 (tv mB A R 6 e) = e)
    (hdeg : ∀ v, v < R →
      (kids R (tv mB A R 3) (tv mB A R 4) rem0 v).card + (if v = 0 then 0 else 1) ≤ D)
    (hst : Stat mB c.nmem A R) (h7 : ∀ u, u < R → fv c.nmem A R 7 u = 1)
    {j : ℕ} {gc : ℕ → Finset ℕ} {cr : ℕ → ℕ}
    (hI : RInv R K D (tv mB A R 3) (tv mB A R 4) (tv mB A R 5) (tv mB A R 6) j
      (rsOf c.nmem A R (c.nreg 60024) (c.nreg 60023)) gc cr)
    (hj : c.nreg 60022 = j) (hjW : j + 1 ≤ W) (hfin : c.nreg 60023 < R) :
    runs P W roundBody c (175 * R + 43) c', WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧ Stat mB c'.nmem A R ∧
      (∀ u, u < R → fv c'.nmem A R 7 u = 1) ∧ c'.nreg 60022 = j + 1 ∧
      ∃ gc' cr', RInv R K D (tv mB A R 3) (tv mB A R 4) (tv mB A R 5) (tv mB A R 6) (j + 1)
        (rsOf c'.nmem A R (c'.nreg 60024) (c'.nreg 60023)) gc' cr' := by
  have_hKR
  have_hR0
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := noWr_passes
  have sv : ∀ f u, (f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6) → u < R →
      fv c.nmem A R f u = tv mB A R f u := fun f u hf hu => by rw [hst f u hf hu, tv_lt hu]
  -- pass 1
  obtain ⟨c1, k1, e1, hk1, hw1, hf1, hv1⟩ := auto p1S_exec (P := P) hw hR hAW h _ _
    _ fun u hu => (tv_lt hu).symm
  have hR1 := hR.frame hf1
  obtain ⟨c2, k2, e2, hk2, hw2, hf2, hag, hv2⟩ := auto p2S_exec (P := P) hw1 hR1 hAW h
    (rem := tv c.nmem A R 11)
    _
    _
    _
    fun u hu => by grind [tv]
  have hR2 := hR1.frame hf2
  have f02 : ∀ f u, f < 19 → f ≠ 7 → f ≠ 8 → f ≠ 9 → f ≠ 10 → u < R →
      fv c2.nmem A R f u = fv c.nmem A R f u :=
    by grind
  -- the top pass, characterised
  set σ := rsOf c.nmem A R (c.nreg 60024) (c.nreg 60023) with hσ
  set prg := tv mB A R 3 with hprg
  set pch := tv mB A R 4 with hpch
  set top := tv c2.nmem A R 8 with htop
  set best := tv c2.nmem A R 9 with hbest
  set bestv := tv c2.nmem A R 10 with hbestv
  obtain ⟨hT', hB'⟩ := p2_full h (S := sz R prg pch σ.rem) (fun u hu => rfl) (t3Of c1.nmem A R)
  have hT : ∀ u, u < R → top u < R ∧ IsTop pch σ.rem (top u) ∧ AncX R prg pch σ.rem (top u) u :=
    fun u hu => by
      have := (hag u hu).1
      simp only [t3Of] at this
      rw [htop, tv_lt hu, this]; exact hT' u hu
  have hB : ∀ t, t < R → IsTop pch σ.rem t →
      (∀ c, c < R → AncX R prg pch σ.rem t c → c ≠ t → cval R prg pch σ.rem t c ≤ bestv t) ∧
      ((best t = t ∧ ∀ c, c < R → AncX R prg pch σ.rem t c → c = t) ∨
        (best t < R ∧ AncX R prg pch σ.rem t (best t) ∧ best t ≠ t ∧
          bestv t = cval R prg pch σ.rem t (best t))) := fun t ht htt => by
    have a2 := (hag t ht).2.1
    have a3 := (hag t ht).2.2
    simp only [t3Of] at a2 a3
    rw [hbest, hbestv, tv_lt ht, tv_lt ht, a2, a3]; exact hB' t ht htt
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := auto round_facts
  -- conversions at `c2`
  have T8 : ∀ u, u < R → fv c2.nmem A R 8 u = top u := fun u hu => by grind [tv]
  have T9 : ∀ u, u < R → fv c2.nmem A R 9 u = best u := fun u hu => by grind [tv]
  have S2 : ∀ f u, (f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6) → u < R →
      fv c2.nmem A R f u = tv mB A R f u := fun f u hf hu => by
    rwd [f02]; grind
  have Q2 : ∀ f u, f < 19 → 11 ≤ f ∨ f = 0 → u < R → fv c2.nmem A R f u = tv c.nmem A R f u :=
    fun f u hf hf' hu => by
      rwd [f02, tv_lt hu]
  have hF2 : CPFacts c2.nmem A R K := by
    refine ⟨hKR, fun e he => ?_, fun u hu => ?_, fun u hu => ?_, fun x hx htx => ?_,
      fun t ht htt ha hs => ?_⟩
    · obtain ⟨a1, a2, -⟩ := hch e he
      rwd [S2, S2]
      exact ⟨a1, a2, auto h.prg_lt⟩
    · grind
    · grind
    · grind
    · rw [T8 t ht] at htt; rwd [Q2] at ha
      rwd [Q2] at hs
      rwd [Q2]; exact auto F3 t
  -- the chord pass
  obtain ⟨c3, k3, e3, hk3, hw3, hf3, hv3⟩ := cpS_exec (P := P) hw2 hR2 hAW hF2
    fun e he hp => by
      have he' : e < R := by omega
      rwd [Q2] at hp
      obtain ⟨a1, -⟩ := hch e he
      rw [S2 6 e (by simp) he', T8 _ a1]; exact F4 e he hp
  have hR3 := hR2.frame hf3
  have f23 : ∀ f u, f < 19 → ¬ CPF f → u < R → fv c3.nmem A R f u = fv c2.nmem A R f u :=
    fun f u hf hc hu => by rw [hv3 f u hf hu, ite_eq_right fun hh => hc hh.2]
  obtain ⟨c4, k4, e4, hk4, m4, s4, r24⟩ := rootS_exec (P := P) hw3 hR3 hAW (hF2.congr f23)
    (by rw [auto f23 8 0, T8 0 hR0]; omega)
  have hR4 := hR3.of_same s4 (by simp [Prot])
  -- the region pass
  have n23' : c4.nreg 60023 = c.nreg 60023 := by rw [nreg_of_noWr e4 w11, show c3.nreg 60023 = c.nreg 60023 by
                                                     rw [nreg_of_noWr e3 w8, nreg_of_noWr e2 w5, nreg_of_noWr e1 w2]]
  have g8 : ∀ u, u < R → fv c4.nmem A R 8 u = top u := fun u hu => by
    rw [m4, auto f23 8 u _ (by unfold CPF; omega), T8 u hu]
  have g9 : ∀ u, u < R → fv c4.nmem A R 9 u = best u := fun u hu => by
    rw [m4, auto f23 9 u _ (by unfold CPF; omega), T9 u hu]
  have gQ : ∀ f u, f < 19 → ¬ CPF f → 11 ≤ f → u < R → fv c4.nmem A R f u = tv c.nmem A R f u :=
    fun f u hf hc hf' hu => by rwd [m4, auto f23 f u, Q2]
  have g4 : ∀ u, u < R → fv c4.nmem A R 4 u = pch u := fun u hu => by
    rwd [m4, auto f23 4 u _ (by unfold CPF; omega), S2]
  obtain ⟨c5, k5, e5, hk5, hw5, hf5, r23, hv5⟩ := auto rpS_exec (P := P) e4.wb_right hR4 hAW
    (fun r hr htr ha => by
      rw [g8 r hr] at htr; rw [g9 r hr]; exact (F2 r hr htr).1)
    (fun r hr htr ha hbr hs => by
      rw [g8 r hr] at htr
      rw [auto gQ 13 r _ (by unfold CPF; omega)] at ha
      rw [auto gQ 15 r _ (by unfold CPF; omega)] at hs
      rw [auto gQ 14 r _ (by unfold CPF; omega)]
      exact auto F3 r)
    fun r hr htr => by rw [g8 r hr] at htr; rw [g4 r hr]; exact F5 r hr htr
  have hR5 := hR4.frame hf5
  -- the round counter
  have n22' : c5.nreg 60022 = j := by rw [nreg_of_noWr e5 w12, show c4.nreg 60022 = c.nreg 60022 by
                                          rw [nreg_of_noWr e4 w10, nreg_of_noWr e3 w7, nreg_of_noWr e2 w4, nreg_of_noWr e1 w1], hj]
  have e6 := Exec.addN (P := P) e5.wb_right 60022 60022 60011 (by rw [n22', hR5.one]; omega)
  set c6 := { c5 with nreg := upd c5.nreg 60022 (c5.nreg 60022 + c5.nreg 60011) } with hc6
  have h45 : ∀ f u, f < 19 → u < R → fv c6.nmem A R f u =
      if RPF f then rpv c3.nmem A R f u else fv c3.nmem A R f u := fun f u hf hu => by
    rw [show c6.nmem = c5.nmem from rfl, hv5 f u hf hu, m4]
  have hmem := auto round_mem (fin := c.nreg 60023) (root' := c6.nreg 60024)
    (fin' := c6.nreg 60023) hKR f02 hv3 h45
    (fun r hr htr ha => by
      rw [T8 r hr] at htr; rw [T9 r hr]; exact (F2 r hr htr).1)
    (fun r hr htr => by rw [T8 r hr] at htr; rwd [S2]; exact F5 r hr htr)
    (by
      rwd [show c6.nreg 60024 = c4.nreg 60024 by
          rw [hc6]; config_simp; rw [nreg_of_noWr e5 w13], r24, show c3.nreg 60024 = c.nreg 60024 by
          rw [nreg_of_noWr e3 w9, nreg_of_noWr e2 w6, nreg_of_noWr e1 w3], auto f23 13 0 _ (by unfold CPF; omega),
        auto f23 15 0 _ (by unfold CPF; omega),
        f02,
        f02,
        tv_congr fun u hu => auto f23 9 u _ (by unfold CPF; omega),
        tv_congr fun u hu => auto f23 4 u _ (by unfold CPF; omega)])
  have tS : ∀ f, (f = 1 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6) → tv c.nmem A R f = tv mB A R f :=
    fun f hf => tv_congr fun u hu => hst f u hf hu
  rwd [tS, tS, tS, tS] at hmem
  -- conclusion
  have hS6 : ∀ f u, f < 19 → ¬ RPF f → ¬ CPF f → f ≠ 7 → f ≠ 8 → f ≠ 9 → f ≠ 10 → u < R →
      fv c6.nmem A R f u = fv c.nmem A R f u := fun f u hf hr hc h7 h8 h9 h10 hu => by
    rw [h45 f u hf hu, ite_eq_right hr, auto f23 f u, auto f02 f u]
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + 1)))), e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6,
    by omega, e6.wb_right, ?_, fun f u hf hu => ?_, fun u hu => ?_, ?_,
    gcNext R K prg pch (tv mB A R 6) top best σ gc,
    crNext K (tv mB A R 6) top best σ j cr, ?_⟩
  · refine ((((hf1.trans hf2).trans hf3).trans ?_).trans hf5).trans (DFr.nreg _ fun r hr _ => by rw [auto Machine.upd_other])
    exact DFr.of_same s4 (by simp [Prot]) fun a _ => by grind
  · rw [auto hS6 f u _ (by unfold RPF; omega) (by unfold CPF; omega)]
    exact hst f u hf hu
  · rwd [h45, ite_eq_left (by unfold RPF; omega)]; simp [rpv]
  · rw [hc6]; config_simp; rw [n22', hR5.one]
  · rw [hmem]
    exact auto rinv_next
