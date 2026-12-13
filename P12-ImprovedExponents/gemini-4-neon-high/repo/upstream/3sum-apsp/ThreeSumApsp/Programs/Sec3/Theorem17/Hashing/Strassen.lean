module

public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.SizeTable
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.StrassenFacts

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

structure StrNums : Type where
  (pVlin pCconv pFill pPhase pStr : ℕ)

def phaseBody (ν : StrNums) : Stmt :=
  (.call ν.pVlin [v 13, v 0, v 1, v 14, v 2] 15 ;;
   .call ν.pVlin [v 13 +' v 14, v 3, v 4, v 14, v 5] 15) ;;
  .call ν.pStr [v 13 +' v 14 +' v 14, v 13, v 13 +' v 14, v 10, v 11, v 12,
    v 13 +' v 14 +' v 14 +' v 14] 15 ;;
  .call ν.pVlin [v 6, v 6, v 13 +' v 14 +' v 14, v 14, v 7] 15 ;;
  .call ν.pVlin [v 8, v 8, v 13 +' v 14 +' v 14, v 14, v 9] 15

@[simp] def qAddr (x : ℕ) : ℕ → Expr
  | 0 => v x | 1 => v x +' v 7 | 2 => v x +' v 8 | _ => v x +' v 9

def pCall (ν : StrNums) (a1 a2 : ℕ) (sA : Expr) (b1 b2 : ℕ) (sB : Expr) (c1 : ℕ) (s1 : Expr)
    (c2 : ℕ) (s2 : Expr) : Stmt :=
  .call ν.pPhase [qAddr 1 a1, qAddr 1 a2, sA, qAddr 2 b1, qAddr 2 b2, sB, qAddr 0 c1,
    s1, qAddr 0 c2, s2, v 10, v 4, v 5, v 6, v 7] 12

def strBody (ν : StrNums) : Stmt :=
  .ite (v 3 =' k 0)
    (.call ν.pCconv [v 0, v 1, v 2, v 5] 12)
    (.set 10 (v 3 -' k 1) ;; .set 7 (M (v 4 +' v 10)) ;; .set 8 (v 7 +' v 7) ;; .set 9 (v 8 +' v 7) ;;
     .call ν.pFill [v 0, v 9 +' v 7, k 0] 12 ;;
     pCall ν 0 3 (k 1) 0 3 (k 1) 0 (k 1) 3 (k 1) ;;
     pCall ν 2 3 (k 1) 0 0 (k 0) 2 (k 1) 3 (k 0 -' k 1) ;;
     pCall ν 0 0 (k 0) 1 3 (k 0 -' k 1) 1 (k 1) 3 (k 1) ;;
     pCall ν 3 3 (k 0) 2 0 (k 0 -' k 1) 0 (k 1) 2 (k 1) ;;
     pCall ν 0 1 (k 1) 3 3 (k 0) 0 (k 0 -' k 1) 1 (k 1) ;;
     pCall ν 2 0 (k 0 -' k 1) 0 1 (k 1) 3 (k 1) 0 (k 0) ;;
     pCall ν 1 3 (k 0 -' k 1) 2 3 (k 1) 0 (k 1) 3 (k 0))

structure StrProg (P : Program) (ν : StrNums) : Prop where
  vlin : P[ν.pVlin]? = some vlinBody
  cconv : P[ν.pCconv]? = some cconvBody
  fill : P[ν.pFill]? = some fillBody
  phase : P[ν.pPhase]? = some (phaseBody ν)
  str : P[ν.pStr]? = some (strBody ν)

def strScr (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 * (4 ^ j * p) + strScr p j

def strSteps (p : ℕ) : ℕ → ℕ
  | 0 => 32 * p * p + 21 * p + 16
  | j + 1 => 7 * strSteps p j + 696 * (4 ^ j * p) + 900

variable {lim : Limits} {P : Program} {d : ℕ}

structure StrArgs : Type where
  (dst a b szt p scr len J : ℕ)
  (A B : List ℤ)
  (α β : ℤ)

abbrev StrArgs.vals (x : StrArgs) (j : ℕ) : List ℤ := [x.dst, x.a, x.b, j, x.szt, x.p, x.scr]

structure StrPre (lim : Limits) (μ : ℕ → ℤ) (j : ℕ) (x : StrArgs) : Prop where
  size : x.len = 4 ^ j * x.p
  prime : 1 ≤ x.p
  opA : ArrayAt μ x.a x.A x.len x.α x.dst
  opB : ArrayAt μ x.b x.B x.len x.β x.dst
  table : ListAt μ x.szt (szList x.p x.J) (x.J + 1) x.dst
  oneA : 1 ≤ x.α := by light_arith
  oneB : 1 ≤ x.β := by light_arith
  word : 4 * strassenBound x.p j x.α x.β ≤ lim.word := by light_arith
  level : j ≤ x.J := by light_arith
  dstBelow : x.dst + x.len ≤ x.scr := by light_arith
  space : x.scr + strScr x.p j ≤ lim.space := by light_arith
  room : 8 * x.len < lim.space := by light_arith

def StrSpec (lim : Limits) (P : Program) (ν : StrNums) (j : ℕ) : Prop :=
  ∀ (x : StrArgs) (μ : ℕ → ℤ), StrPre lim μ j x → ∀ d, d + 2 * j + 1 ≤ lim.depth →
    Meets lim P ν.pStr d (x.vals j) μ (strSteps x.p j) fun _ μ' =>
      Seg μ' x.dst (strassenList x.p j x.A x.B) ∧ SameOutside2 μ μ' x.dst x.len x.scr (strScr x.p j)

private theorem qApart {t t' : ℕ} (q : ℕ) (h : t ≠ t') : t * q + q ≤ t' * q ∨ t' * q + q ≤ t * q :=
  (Nat.lt_or_gt_of_ne h).imp (fun h' => Nat.mul_add_le_mul h' le_rfl) fun h' => Nat.mul_add_le_mul h' le_rfl

private structure StrInv (lim : Limits) (μ : ℕ → ℤ) (j q : ℕ) (x : StrArgs) (L : ℕ → List ℤ) (κ : ℕ) : Prop
    extends StrPre lim μ (j + 1) x where
  qLen : q = 4 ^ j * x.p
  out : ∀ t < 4, ArrayAt μ (x.dst + t * q) (L t) q (κ * strassenBound x.p j (2 * x.α) (2 * x.β)) x.scr

private theorem phaseOpnds {ν : StrNums} {μ : ℕ → ℤ} {a1 a2 b1 b2 c1 c2 j szt p scr q : ℕ}
    {sA sB s1 s2 α β : ℤ} {A1 A2 B1 B2 : List ℤ}
    (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (opA1 : ArrayAt μ a1 A1 q α scr) (opA2 : ArrayAt μ a2 A2 q α scr)
    (opB1 : ArrayAt μ b1 B1 q β scr) (opB2 : ArrayAt μ b2 B2 q β scr)
    (hsA : |sA| ≤ 1) (hsB : |sB| ≤ 1) (hsp : scr + 2 * q ≤ lim.space)
    (hα : 2 * α ≤ lim.word) (hβ : 2 * β ≤ lim.word) :
    Ends lim P d
      (.call ν.pVlin [v 13, v 0, v 1, v 14, v 2] 15 ;;
       .call ν.pVlin [v 13 +' v 14, v 3, v 4, v 14, v 5] 15)
      ⟨frame [(a1 : ℤ), a2, sA, b1, b2, sB, c1, s1, c2, s2, j, szt, p, scr, q], μ⟩ (46 * q + 28)
      fun σ' => ∃ (r : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame [(a1 : ℤ), a2, sA, b1, b2, sB, c1, s1, c2, s2, j, szt, p, scr, q, r], μ'⟩ ∧
        Seg μ' scr (vlinList sA A1 A2) ∧ Seg μ' (scr + q) (vlinList sB B1 B2) ∧
        SameOutside μ μ' scr (2 * q) := by
  have lenS := length_vlinList sA opA1.len opA2.len
  light_facts opA1 opA2 opB1 opB2
  light_call (vlin_meets prog.vlin hw (dst := scr) (V := α) { opA := opA1.mono, opB := opA2.mono, sign := hsA, space := by omega, word := hα })
    with _ μ₁ ⟨segS, rest₁⟩
  light_call (vlin_meets prog.vlin hw (dst := scr + q) (V := β)
    { opA := (opB1.keep fun a ha => rest₁ a (Or.inl ha.2)).mono,
      opB := (opB2.keep fun a ha => rest₁ a (Or.inl ha.2)).mono, sign := hsB, space := by omega, word := hβ })
    with r μ₂ ⟨segT, rest₂⟩
  exact ⟨r, μ₂, rfl, segS.congr fun i hi => rest₂ _ (by rw [lenS] at hi; omega), segT,
    fun a ha => by rw [rest₂ a (by omega), rest₁ a (by omega)]⟩

private theorem phaseAccum {ν : StrNums} {μ : ℕ → ℤ} {a1 a2 b1 b2 c1 c2 j szt p scr q : ℕ}
    {sA sB s1 s2 r : ℤ} {C1 C2 M : List ℤ} {V : ℤ}
    (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (out1 : ArrayAt μ c1 C1 q V scr) (out2 : ArrayAt μ c2 C2 q V scr)
    (opM : ArrayAt μ (scr + q + q) M q V lim.space)
    (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1) (hsp : scr + 3 * q ≤ lim.space) (hap : Apart c1 q c2 q)
    (hV : 2 * V ≤ lim.word) :
    Ends lim P d
      (.call ν.pVlin [v 6, v 6, v 13 +' v 14 +' v 14, v 14, v 7] 15 ;;
       .call ν.pVlin [v 8, v 8, v 13 +' v 14 +' v 14, v 14, v 9] 15)
      ⟨frame [(a1 : ℤ), a2, sA, b1, b2, sB, c1, s1, c2, s2, j, szt, p, scr, q, r], μ⟩ (46 * q + 34)
      fun σ' => Seg σ'.mem c1 (vlinList s1 C1 M) ∧ Seg σ'.mem c2 (vlinList s2 C2 M) ∧
        SameOutside2 μ σ'.mem c1 q c2 q := by
  have len1 := length_vlinList s1 out1.len opM.len
  light_facts out1 out2 opM
  light_call (vlin_meets prog.vlin hw (dst := c1) { opA := out1.mono, opB := opM, sign := hs1, space := by omega, word := hV })
    with _ μ₁ ⟨seg1, rest₁⟩
  light_call (vlin_meets prog.vlin hw (dst := c2) { opA := out2.keep.mono, opB := opM.keep, sign := hs2, space := by omega, word := hV })
    with _ μ₂ ⟨seg2, rest₂⟩
  exact ⟨seg1.keep, seg2, by light_keep⟩

private theorem phaseStep {ν : StrNums} {μ : ℕ → ℤ} {j q κ : ℕ} {x : StrArgs} {L : ℕ → List ℤ}
    (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word) (H : StrSpec lim P ν j)
    (inv : StrInv lim μ j q x L κ) (hd : d + 2 * j + 2 ≤ lim.depth)
    (a1 a2 : ℕ) (sA : ℤ) (b1 b2 : ℕ) (sB : ℤ) (c1 : ℕ) (s1 : ℤ) (c2 : ℕ) (s2 : ℤ)
    (hκ : κ ≤ 7 := by omega)
    (ha1 : a1 < 4 := by omega) (ha2 : a2 < 4 := by omega) (hb1 : b1 < 4 := by omega) (hb2 : b2 < 4 := by omega)
    (hc1 : c1 < 4 := by omega) (hc2 : c2 < 4 := by omega) (hne : c1 ≠ c2 := by omega)
    (hsA : |sA| ≤ 1 := by simp) (hsB : |sB| ≤ 1 := by simp) (hs1 : |s1| ≤ 1 := by simp) (hs2 : |s2| ≤ 1 := by simp) :
    Meets lim P ν.pPhase d
      [(x.a + a1 * q : ℕ), (x.a + a2 * q : ℕ), sA, (x.b + b1 * q : ℕ), (x.b + b2 * q : ℕ), sB,
       (x.dst + c1 * q : ℕ), s1, (x.dst + c2 * q : ℕ), s2, j, x.szt, x.p, x.scr, q] μ
      (92 * q + 83 + strSteps x.p j) fun _ μ' =>
      let M := phaseM x.p j sA (quarter q a1 x.A) (quarter q a2 x.A) sB (quarter q b1 x.B) (quarter q b2 x.B)
      StrInv lim μ' j q x (Function.update (Function.update L c1 (vlinList s1 (L c1) M)) c2 (vlinList s2 (L c2) M)) (κ + 1) ∧
      SameOutside2 μ μ' x.dst (4 * q) x.scr (strScr x.p (j + 1)) := by
  have hB0 : 0 ≤ strassenBound x.p j (2 * x.α) (2 * x.β) :=
    strassenBound_nonneg (by have := inv.oneA; omega) (by have := inv.oneB; omega)
  have hB4 := strassenBound_succ x.p j x.α x.β
  have hbound : (κ : ℤ) * strassenBound x.p j (2 * x.α) (2 * x.β) ≤ 2 * strassenBound x.p (j + 1) x.α x.β := by
    rw [hB4]
    calc (κ : ℤ) * _ ≤ 8 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hκ.trans (by norm_num)) hB0
      _ = _ := by ring
  have hq4 : x.len = 4 * q := by rw [inv.size, inv.qLen]; ring
  have hscr : strScr x.p (j + 1) = 3 * q + strScr x.p j := by rw [strScr, inv.qLen]
  have space : x.scr + (3 * q + strScr x.p j) ≤ lim.space := hscr ▸ inv.space
  have opA := (hq4 ▸ inv.opA).mono le_rfl (Nat.le_of_add_right_le inv.dstBelow)
  have opB := (hq4 ▸ inv.opB).mono le_rfl (Nat.le_of_add_right_le inv.dstBelow)
  have opA1 := opA.quarter ha1; have opA2 := opA.quarter ha2
  have opB1 := opB.quarter hb1; have opB2 := opB.quarter hb2
  have out1 := (inv.out c1 hc1).mono hbound le_rfl; have out2 := (inv.out c2 hc2).mono hbound le_rfl
  have hap := qApart q hne
  have hin1 := Nat.mul_add_le_mul hc1 (le_refl q); have hin2 := Nat.mul_add_le_mul hc2 (le_refl q)
  have hleα := le_strassenBound_left (j := j + 1) inv.prime inv.oneA inv.oneB
  have hleβ := le_strassenBound_right (j := j + 1) inv.prime inv.oneA inv.oneB
  have word := inv.word
  have := inv.dstBelow; have := inv.level; have := inv.oneA; have := inv.oneB
  have := inv.prime; have := opA.below; have := opB.below; have := inv.table.below
  have := opA1.below; have := opA2.below; have := opB1.below; have := opB2.below; have := out1.below; have := out2.below
  let S := vlinList sA (quarter q a1 x.A) (quarter q a2 x.A)
  let T := vlinList sB (quarter q b1 x.B) (quarter q b2 x.B)
  let M := phaseM x.p j sA (quarter q a1 x.A) (quarter q a2 x.A) sB (quarter q b1 x.B) (quarter q b2 x.B)
  have lenS := length_vlinList sA opA1.len opA2.len
  have lenT := length_vlinList sB opB1.len opB2.len
  have lenM : M.length = q := inv.qLen ▸ length_strassenList x.p j S T (inv.qLen ▸ lenS) (inv.qLen ▸ lenT)
  have absM : AbsLe M (strassenBound x.p j (2 * x.α) (2 * x.β)) :=
    absLe_strassenList x.p j S T (2 * x.α) (2 * x.β)
      ((opA1.bound.vlinList opA2.bound hsA).trans_le (by omega))
      ((opB1.bound.vlinList opB2.bound hsB).trans_le (by omega)) (by omega) (by omega)
  refine Meets.of_body prog.phase ?_
  unfold phaseBody
  refine Ends.next (46 * q + 28) ((phaseOpnds prog hw (by omega) opA1 opA2 opB1 opB2 hsA hsB (by omega) (by omega) (by omega)).mono le_rfl ?_)
  rintro _ ⟨r₀, μ₂, rfl, segS, segT, rest12⟩
  have hk2 : Kept μ μ₂ x.scr := fun a ha => rest12 a (by omega)
  refine Ends.callToThen (H ⟨x.scr + q + q, x.scr, x.scr + q, x.szt, x.p, x.scr + q + q + q, q, x.J, S, T, 2 * x.α, 2 * x.β⟩ μ₂
    { size := inv.qLen, prime := inv.prime, room := by have := inv.room; dsimp; omega,
      table := (inv.table.keep fun a ha => hk2 a (by omega)).mono (by dsimp; omega),
      opA := (opA1.keep fun a ha => hk2 a ha.2).vlinList opA2.len opA2.bound hsA segS (by dsimp; omega) (by dsimp; omega),
      opB := (opB1.keep fun a ha => hk2 a ha.2).vlinList opB2.len opB2.bound hsB segT (by dsimp; omega) (by dsimp; omega),
      oneA := by dsimp; omega, oneB := by dsimp; omega, level := by dsimp; omega, dstBelow := by dsimp; omega,
      space := by dsimp; omega, word := by dsimp; omega } (d + 1) (by omega)) ?_ (by light_side)
  rintro r' μ₃ ⟨segM, rest₃⟩
  dsimp only at segM rest₃
  have opM : ArrayAt μ₃ (x.scr + q + q) M q (2 * strassenBound x.p (j + 1) x.α x.β) lim.space :=
    { len := lenM, seg := segM, bound := absM.trans_le (by omega), below := by omega }
  have hk3 : Kept μ μ₃ x.scr := fun a ha => by rw [rest₃ a ⟨Or.inl (by omega), Or.inl (by omega)⟩, rest12 a (by omega)]
  refine (phaseAccum prog hw (by omega) (out1.keep fun a ha => hk3 a ha.2) (out2.keep fun a ha => hk3 a ha.2) opM hs1 hs2 (by omega) (by omega) (by omega)).mono (by light_time) ?_
  rintro σ' ⟨seg1, seg2, rest₄⟩
  have hsame : SameOutside3 μ σ'.mem (x.dst + c1 * q) q (x.dst + c2 * q) q x.scr (strScr x.p (j + 1)) := fun a ⟨h1, h2, h3⟩ => by
    rw [rest₄ a ⟨h1, h2⟩, rest₃ a ⟨by omega, by omega⟩, rest12 a (by omega)]
  have hsucc : ((κ + 1 : ℕ) : ℤ) * strassenBound x.p j (2 * x.α) (2 * x.β) =
      κ * strassenBound x.p j (2 * x.α) (2 * x.β) + strassenBound x.p j (2 * x.α) (2 * x.β) := by push_cast; ring
  have hkept : Kept μ σ'.mem x.dst := fun a ha => hsame a ⟨by omega, by omega, by omega⟩
  refine ⟨⟨{ inv.toStrPre with opA := inv.opA.keep (fun a ha => hkept a ha.2), opB := inv.opB.keep (fun a ha => hkept a ha.2), table := inv.table.keep (fun a ha => hkept a ha.2) }, inv.qLen, fun t ht => ?_⟩,
    fun a ⟨h1, h2⟩ => hsame a ⟨by omega, by omega, h2⟩⟩
  by_cases e2 : t = c2
  · rw [e2, Function.update_self]; exact (inv.out c2 hc2).vlinList lenM absM hs2 seg2 hsucc.ge out2.below
  by_cases e1 : t = c1
  · rw [Function.update_of_ne e2, e1, Function.update_self]
    exact (inv.out c1 hc1).vlinList lenM absM hs1 seg1 hsucc.ge out1.below
  · rw [Function.update_of_ne e2, Function.update_of_ne e1]
    have h1 := qApart q e1; have h2 := qApart q e2; have hin := Nat.mul_add_le_mul ht (le_refl q)
    exact ((inv.out t ht).keep (fun a ha => hsame a ⟨by omega, by omega, by omega⟩)).mono

private theorem seg_quarters {μ : ℕ → ℤ} {dst q : ℕ} {L : ℕ → List ℤ}
    (seg : ∀ t < 4, Seg μ (dst + t * q) (L t)) (len : ∀ t < 4, (L t).length = q) :
    Seg μ dst (L 0 ++ L 1 ++ L 2 ++ L 3) := by
  rw [seg_append, seg_append, seg_append]
  simp only [List.length_append, len 0 (by omega), len 1 (by omega), len 2 (by omega)]
  exact ⟨⟨⟨by simpa using seg 0 (by omega), by simpa using seg 1 (by omega)⟩,
    by rw [show dst + (q + q) = dst + 2 * q by ring]; exact seg 2 (by omega)⟩,
    by rw [show dst + (q + q + q) = dst + 3 * q by ring]; exact seg 3 (by omega)⟩

theorem strassen_spec {ν : StrNums} (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word) :
    ∀ j, StrSpec lim P ν j
  | 0 => fun x μ pre d hd => by
    have hq : x.len = x.p := by simpa using pre.size
    have hword : (x.p : ℤ) * (x.α * x.β) ≤ lim.word := by
      have h := pre.word; have h0 : (0 : ℤ) ≤ x.p * (x.α * x.β) := by have := pre.oneA; have := pre.oneB; positivity
      rw [strassenBound, pow_zero, one_mul, mul_assoc] at h; omega
    light_facts pre pre.opA pre.opB
    refine Meets.of_body prog.str (Ends.iteLast (fun _ =>
      Ends.callTo (cconv_meets prog.cconv hw (dst := x.dst)
        { opA := (hq ▸ pre.opA).mono, opB := (hq ▸ pre.opB).mono, word := hword })
        (fun _ _ ⟨seg, rest⟩ => ⟨seg, by light_keep⟩) (hT := by simp [strSteps]; omega))
      (fun hc => absurd (by simp) hc) (hT := by simp [strSteps]))
  | j + 1 => fun x μ pre d hd => by
    have H := strassen_spec prog hw j
    obtain ⟨q, hq⟩ : ∃ q, q = 4 ^ j * x.p := ⟨_, rfl⟩
    have hsize : x.len = 4 * q := by rw [pre.size, hq]; ring
    light_facts pre pre.opA pre.opB pre.table
    have hread : μ (x.szt + j) = q := by rw [pre.table.read (by omega), hq]; simp [szList, show j < x.J + 1 by omega]
    refine Meets.of_body prog.str ?_
    rw [show strSteps x.p (j + 1) = 7 * strSteps x.p j + 696 * q + 900 by rw [strSteps, hq]]
    refine Ends.iteLast (fun hc => absurd hc (by simp; omega)) fun _ => ?_
    light_set j; light_set q using hread; light_set (2 * q : ℕ); light_set (3 * q : ℕ)
    light_call (fill_meets prog.fill (dst := x.dst) (n := 4 * q) (x := 0) hw (by omega)) with r μ₁ ⟨segF, rest⟩
    have inv0 : StrInv lim μ₁ j q x (fun _ => zeros q) 0 :=
      ⟨{ pre with opA := pre.opA.keep, opB := pre.opB.keep, table := pre.table.keep }, hq, fun t ht =>
        { len := by simp [zeros], bound := by simpa using absLe_zeros q
          below := by have := Nat.mul_add_le_mul ht (le_refl q); omega
          seg := fun i hi => by
            have hi' : i < q := by simpa [zeros] using hi
            have hin := Nat.mul_add_le_mul ht (le_refl q)
            have hc := segF (t * q + i) (by simp; omega)
            rw [List.getElem_replicate, ← Nat.add_assoc] at hc; simpa [zeros] using hc }⟩
    have hd' : d + 1 + 2 * j + 2 ≤ lim.depth := by omega
    refine Ends.callToThen (phaseStep prog hw H inv0 hd' 0 3 1 0 3 1 0 1 3 1) (fun _ μ₁ ⟨inv₁, rest₁⟩ =>
      Ends.callToThen (phaseStep prog hw H inv₁ hd' 2 3 1 0 0 0 2 1 3 (-1)) (fun _ μ₂ ⟨inv₂, rest₂⟩ =>
        Ends.callToThen (phaseStep prog hw H inv₂ hd' 0 0 0 1 3 (-1) 1 1 3 1) (fun _ μ₃ ⟨inv₃, rest₃⟩ =>
          Ends.callToThen (phaseStep prog hw H inv₃ hd' 3 3 0 2 0 (-1) 0 1 2 1) (fun _ μ₄ ⟨inv₄, rest₄⟩ =>
            Ends.callToThen (phaseStep prog hw H inv₄ hd' 0 1 1 3 3 0 0 (-1) 1 1) (fun _ μ₅ ⟨inv₅, rest₅⟩ =>
              Ends.callToThen (phaseStep prog hw H inv₅ hd' 2 0 (-1) 0 1 1 3 1 0 0) (fun _ μ₆ ⟨inv₆, rest₆⟩ =>
                Ends.callTo (phaseStep prog hw H inv₆ hd' 1 3 (-1) 2 3 1 0 1 3 0) (fun _ μ₇ ⟨inv₇, rest₇⟩ => by
                  have hseg := seg_quarters (fun t ht => (inv₇.out t ht).seg) fun t ht => (inv₇.out t ht).len
                  simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte, OfNat.zero_ne_ofNat,
                    OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero] at hseg
                  have key := strassenList_succ_eq_phases x.p j x.A x.B (pre.opA.len.trans pre.size) (pre.opB.len.trans pre.size)
                  simp only [← hq] at key
                  exact ⟨key ▸ hseg, by light_keep⟩)
                (hT := by simp; omega)) (hT := by simp; omega)) (hT := by simp; omega))
            (hT := by simp; omega)) (hT := by simp; omega)) (hT := by simp; omega)) (hT := by simp; omega)

end Light.Sec3
