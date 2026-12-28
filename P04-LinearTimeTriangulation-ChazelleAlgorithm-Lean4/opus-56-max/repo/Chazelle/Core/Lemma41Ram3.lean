module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Ram2

/-!
# WP-J, part 8: the cover loop, executed

`coverS_exec`: from `x = a < b`, the records of `cover λ b a` are written at `R₀`, six words each,
with `160014` their number and `160010 = b` at the end; the tables are read below `R₀`.
-/

namespace Chazelle.Core.L41

open Machine Programs

@[expose] public section

section proofs

variable {c c' : Config} {lam b D PW T hp R0 x cnt a : ℕ}

variable {P : Polygon} {W : ℕ}

/-- The fixed registers of the cover loop. -/
structure CovRegs (c : Config) (lam b D PW T hp : ℕ) : Prop where
  r11 : c.nreg 160011 = b
  r26 : c.nreg 160026 = lam
  r24 : c.nreg 160024 = 1
  r20 : c.nreg 160020 = D
  r21 : c.nreg 160021 = PW
  r22 : c.nreg 160022 = T
  r27 : c.nreg 160027 = hp

theorem CovRegs.frame (h : CovRegs c lam b D PW T hp)
    (hr : agreesOn r c' c, ¬ CovRG r) : CovRegs c' lam b D PW T hp := by
  obtain ⟨h1⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    grind

/-- The table facts read by the cover loop (in the memory `m0`, below `R₀`). -/
structure CovTab (m0 : ℕ → ℕ) (lam b D PW T R0 W : ℕ) : Prop where
  half : ∀ y, y ≤ b → m0 (D + y) = y / 2
  pow : ∀ i, i ≤ lam → m0 (PW + i) = 2 ^ i
  hD : D + b < R0
  hP : PW + lam < R0
  hT : T + lam ≤ R0
  ent : ∀ g, g ≤ lam - 1 → ∀ i, (i + 1) * 2 ^ g ≤ b →
    m0 (T + g) + 3 * i + 1 < R0 ∧ m0 (m0 (T + g) + 3 * i) + 4 < R0
  wb : b + 2 ^ lam ≤ W
  wR : R0 + 12 * lam + 6 ≤ W

section
variable (hw : WordsBounded W c) (hR : CovRegs c lam b D PW T hp)
include hw hR

set_option maxHeartbeats 8000000 in
/-- **One piece of the cover.** -/
theorem coverBody_exec
    {m0 : ℕ → ℕ} (hT : CovTab m0 lam b D PW T R0 W)
    (hl : 1 ≤ lam) (h10 : c.nreg 160010 = x) (hx : x < b) (h14 : c.nreg 160014 = cnt)
    (h15 : c.nreg 160015 = R0 + 6 * cnt) (hcnt : cnt + 1 ≤ 2 * lam)
    (hm : sameBelow R0 c.nmem m0) :
    runs P W coverBody c (20 * lam + 70) c', WordsBounded W c' ∧
      c'.nreg 160010 = x + 2 ^ nextG lam b x ∧ c'.nreg 160014 = cnt + 1 ∧
      c'.nreg 160015 = R0 + 6 * (cnt + 1) ∧
      RecAt c'.nmem m0 R0 hp T (nextG lam b x, x) cnt ∧
      (∀ a, (a < R0 + 6 * cnt ∨ R0 + 6 * (cnt + 1) ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ CovRG r) ∧
      sameRest c' c := by
  obtain ⟨r11, r26, r24, r20, r21, r22⟩ := hR
  obtain ⟨c1, k1, e1, hk1, hw1, h12, h13, fr1, hm1, hrr1⟩ := ascS_exec (P := P) hw
    h10 r11 r26 r24 r20 r21 hl hx (fun y hy => by rw [hm _ (by have := hT.hD; omega)]; exact hT.half y hy)
    (fun i hi => by rw [hm _ (by have := hT.hP; omega)]; exact hT.pow i hi)
    (by have := hT.hD; have := hT.wR; omega) (by have := hT.hP; have := hT.wR; omega) hT.wb
  set g := nextG lam b x with hg
  have hok := nextG_spec (lam := lam) hx
  rw [← hg] at hok
  have hgl : g ≤ lam - 1 := nextG_le _ _ _
  obtain ⟨i, hi⟩ := hok.1
  have hq : x / 2 ^ g = i := by rw [hi, Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨he1⟩ := auto hT.ent g hgl i
  obtain ⟨c2, k2, e2, hk2, hw2, h17, h18, fr2, hm2, hrr2⟩ := auto entB_exec (P := P) hw1
    (T := T) (q := i)
    _ h12 _
    _
    (by have := hT.hT; have := hT.wR; omega)
    (by rw [hm1, hm _ (by have := hT.hT; omega)]; have := hT.wR; omega)
  have eT : c1.nmem (T + g) = m0 (T + g) := by rw [hm1]; exact hm _ (by have := hT.hT; omega)
  have eE : c1.nmem (m0 (T + g) + 3 * i) = m0 (m0 (T + g) + 3 * i) := by
    grind
  have eF : c1.nmem (m0 (T + g) + 3 * i + 1) = m0 (m0 (T + g) + 3 * i + 1) := by
    grind
  rw [eT, eE] at h17; rw [eT, eF] at h18
  -- the record
  obtain ⟨c3, k3, e3, hk3, hw3, s0, sj, s5, sout, h19, fr3⟩ := auto recB_exec (P := P)
    hw2 (rp := R0 + 6 * cnt) (hp := hp)
    _ h17 h18
    _
    _
    _ (by have := hT.wR; omega)
  -- the advance
  obtain ⟨c4, k4, e4, hk4, hw4, a15, a14, a10, fr4⟩ := auto advB_exec (P := P)
    hw3 (cnt := cnt) (PW := PW) (g := g) (x := x) h19
    _
    _
    _
    _
    _
    (by rw [sout _ (by have := hT.hP; omega), hm2, hm1, hm _ (by have := hT.hP; omega)]
        exact auto hT.pow g)
    (by have := hT.wR; omega) (by have := hT.wR; omega) (by have := hT.hP; have := hT.wR; omega)
    (by have := hT.wb; grind)
  refine ⟨c4, k1 + (k2 + (k3 + k4)), e1 ;; e2 ;; e3 ;; e4, by omega, hw4, a10, a14,
    by omega, ⟨?_, fun j h1 h2 => ?_, ?_⟩, by grind, fun r hr => ?_,
    by grind⟩
  all_goals grind

/-- **The cover loop.** -/
theorem coverS_exec
    (hT : CovTab c.nmem lam b D PW T R0 W)
    (hl : 1 ≤ lam) (h10 : c.nreg 160010 = a) (hb : b - a ≤ 2 ^ lam)
    (h14 : c.nreg 160014 = 0) (h15 : c.nreg 160015 = R0) :
    ∃ c' k, Exec P W coverS c c' k ∧ k ≤ (20 * lam + 80) * (2 * lam) + 2 ∧
      WordsBounded W c' ∧ c'.nreg 160014 = (cover lam b a).length ∧
      c'.nreg 160015 = R0 + 6 * (cover lam b a).length ∧
      (∀ k, k < (cover lam b a).length →
        RecAt c'.nmem c.nmem R0 hp T ((cover lam b a).getD k (0, 0)) k) ∧
      (∀ x, (x < R0 ∨ R0 + 6 * (cover lam b a).length ≤ x) → c'.nmem x = c.nmem x) ∧
      (agreesOn r c' c, ¬ CovRG r) ∧
      sameRest c' c := by
  have hlen := cover_length_le hl hb
  set L := cover lam b a with hL
  let I : Config → Prop := fun c' => WordsBounded W c' ∧ (agreesOn r c' c, ¬ CovRG r) ∧
    c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
    ∃ x Wd, c'.nreg 160010 = x ∧ Wd ++ cover lam b x = L ∧ c'.nreg 160014 = Wd.length ∧
      c'.nreg 160015 = R0 + 6 * Wd.length ∧
      (∀ k, k < Wd.length → RecAt c'.nmem c.nmem R0 hp T (Wd.getD k (0, 0)) k) ∧
      (∀ y, (y < R0 ∨ R0 + 6 * Wd.length ≤ y) → c'.nmem y = c.nmem y)
  obtain ⟨c', k, e, ⟨hw', hr', hrr', hrm', ho', x, Wd, hx, hWd, h14', h15', hrec, hout⟩, htest,
      hk⟩ := auto Exec.whileLtN_potential (W := W) (b := 160011) I
    (fun c' => (20 * lam + 80) * (cover lam b (c'.nreg 160010)).length) _
    (fun c2 ⟨hw2, hr2, hrr2, hrm2, ho2, x, Wd, hx, hWd, h14, h15, hrec, hout⟩ htest => by
      have hR2 := hR.frame hr2
      rw [hx, hR2.r11] at htest
      obtain ⟨c3, k3, e3, hk3, hw3, a10, a14, a15, hr3, hout3, fr3⟩ :=
        auto coverBody_exec (P := P) hw2 hR2 hT hl hx htest h14 h15 (by grind [cover])
      refine ⟨c3, k3, e3, ⟨hw3, by grind, by grind,
        by grind, by grind, x + 2 ^ nextG lam b x,
        Wd ++ [(nextG lam b x, x)], a10, ?_, by grind, by grind,
        fun k hk => ?_, fun y hy => ?_⟩, ?_⟩
      · grind [cover]
      · simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_ge k Wd.length with h | h
        · obtain ⟨b0⟩ := hrec k h
          rw [auto List.getD_append]
          refine ⟨by grind, by grind, ?_⟩
          all_goals grind
        · have hk' : k = Wd.length := by omega
          subst hk'
          grind
      · simp only [List.length_append, List.length_singleton] at hy
        grind
      · rw [a10, hx]
        have e := cover_of_lt (lam := lam) htest
        rw [show (cover lam b x).length = (cover lam b (x + 2 ^ nextG lam b x)).length + 1 by
            grind, Nat.mul_add, Nat.mul_one]
        omega)
    ⟨hw, by omega, rfl, rfl, rfl, a, [], h10, by grind⟩
  have hR' := hR.frame hr'
  rw [hx, hR'.r11] at htest
  have hWL : Wd = L := by grind [cover]
  subst hWL
  refine ⟨c', k, e, ?_, hw', h14', h15', hrec, hout, hr', hrr', hrm', ho'⟩
  have : (20 * lam + 80) * (cover lam b a).length ≤ (20 * lam + 80) * (2 * lam) :=
    Nat.mul_le_mul_left _ hlen
  grind
