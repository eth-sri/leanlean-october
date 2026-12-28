module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvXRamB

/-!
# Down phase, extraction (D6), RAM part 3: classifying a chord end, its interior edge

* `clsS_exec`: for the end at walk edge `p` of a chord at height `h`, the regular-inner bit
  `[RegIn …]` and the symbolic host point at the start of walk edge `p`;
* `peS_exec`: the interior walk edge `pEdge li n s` of an encoded host point `s`.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK
open DrvR (ivB qE)

@[expose] public section

variable {d d' : Config} {r v r' m T x M n HB h p : ℕ} {β li : Bool}

theorem NRegs.same (h : NRegs d d' (upd d.nreg r v)) : d'.nreg r = v := by
  rw [h.1, Machine.upd_same]

theorem NRegs.other (h : NRegs d d' (upd d.nreg r v))
    (hr : r' ≠ r) : d'.nreg r' = d.nreg r' := by
  rw [h.1, auto Machine.upd_other]

theorem seqs_one (s : Stmt) : seqs [s] = s := rfl

theorem tS_le (β : Bool) (hT : T ≤ m) : tS m T β ≤ 2 * m := by
  grind [tS]

theorem red_red (_hM : 0 < M) (hx : x < 3 * M) :
    (if (if x < M then x else x - M) < M then (if x < M then x else x - M)
      else (if x < M then x else x - M) - M) = x % M := by
  by_cases h1 : x < M
  · rw [ite_eq_left h1, ite_eq_left h1, Nat.mod_eq_of_lt h1]
  · rw [ite_eq_right h1]
    by_cases h2 : x - M < M
    · rwd [ite_eq_left h2, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt h2]
    · rwd [ite_eq_right h2, Nat.mod_eq_sub_mod, Nat.mod_eq_sub_mod,
        Nat.mod_eq_of_lt]

/-- The registers `clsS` writes. -/
def Bcls (r : ℕ) : Bool :=
  decide ((217061 ≤ r ∧ r ≤ 217067) ∨ r = 217070 ∨ r = 217071 ∨ r = 217072 ∨
    (217090 ≤ r ∧ r ≤ 217097))

attribute [grind =] Bcls

section cls

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`clsS`: the end at walk edge `p = 217060`** of the chord at height `h = 217050`. -/
theorem clsS_exec (d : Config) (hw : WordsBounded W d)
    {H : Host} (hH : HostAt d.nmem HB H) (hwf : HostWF n H) (hlen : H.length ≤ 64)
    (hHB : HB + 3 * H.length + 1 ≤ W) (hW : 256 * n + 16 ≤ W)
    (hm1 : 1 ≤ m) (hmp : m + 1 = (H.pts n).length) (hT : T ≤ m) (hp : p ≤ 2 * m + 6)
    (h20 : d.nreg 217020 = n) (h21 : d.nreg 217021 = m) (h22 : d.nreg 217022 = 2 * m)
    (h25 : d.nreg 217025 = tS m T β) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (h34 : d.nreg 217034 = H.length) (h35 : d.nreg 217035 = HB + 1) (h41 : d.nreg 217041 = 6)
    (h42 : d.nreg 217042 = 2 * m + 6) (h44 : d.nreg 217044 = 2) (h50 : d.nreg 217050 = h)
    (h60 : d.nreg 217060 = p) :
    runs P W clsS d 2200 d', d'.nreg 217064 = (if RegIn n H li m T β h p then 1 else 0) ∧
      Enc d' (hpt n H (tK m T β p)) ∧ FrameB Bcls d d' := by
  have hptsW : (H.pts n).length ≤ 64 * n :=
    (Host.pts_length_le hwf).trans (Nat.mul_le_mul_right _ hlen)
  have htS := tS_le β hT
  -- `u := tS + (p - 6)`
  obtain ⟨d1, k1, e1, hk1, n1⟩ : runs P W (block [.subN 217061 217060 217041,
      .addN 217061 217025 217061]) d 2 d1,
    NRegs d d1 (upd d.nreg 217061 (tS m T β + (p - 6))) := by
    exec_block
    all_goals grind [NRegs]
  have f1 : FrameB Bcls d d1 := auto exec_frameB
  -- reduce twice
  obtain ⟨d2, k2, e2, hk2, n2⟩ := x_ifR (P := P) (a := 217061) (b := 217022)
    (fun _ => x_skipR d1 e1.wb_right 217061) fun _ => x_sub d1 e1.wb_right 217061 217061 217022
  obtain ⟨d3, k3, e3, hk3, n3⟩ := x_ifR (P := P) (a := 217061) (b := 217022)
    (fun _ => x_skipR d2 e2.wb_right 217061) fun _ => x_sub d2 e2.wb_right 217061 217061 217022
  have f3 := (f1.trans (auto exec_frameB)).trans (auto exec_frameB)
  have v3 : d3.nreg 217061 = tU m T β p := by
    rwd [n3.same, n2.same, n2.other, n1.same, (show ∀ {c : Config}, FrameB Bcls d c → c.nreg 217022 = 2 * m by grind) f1]
    exact auto red_red
  -- side bit
  obtain ⟨d4, k4, e4, hk4, n4⟩ := x_ifR (P := P) (a := 217061) (b := 217021) (fun _ => auto x_const d3 e3.wb_right 217063 1)
    fun _ => auto x_const d3 e3.wb_right 217063 0
  have f4 := f3.trans (auto exec_frameB)
  obtain ⟨d5, k5, e5, hk5, n5⟩ := x_ifR (P := P) (a := 217021) (b := 217061) (fun _ => x_sub d4 e4.wb_right 217062 217022 217061)
    fun _ => x_copy d4 e4.wb_right 217062 217061
  have u4 : d4.nreg 217061 = tU m T β p := by grind [NRegs.other]
  have v5 : d5.nreg 217062 = tK m T β p := by
    grind [tK, NRegs.same]
  -- lookup
  obtain ⟨d6, k6, e6, hk6, n6⟩ := x_copy (P := P) d5 e5.wb_right 217090 217062
  have f6 := (f4.trans (auto exec_frameB)).trans (auto exec_frameB)
  obtain ⟨d7, k7, e7, hk7, enc7, f7'⟩ := auto lookS_exec (P := P) d6 e6.wb_right _ hwf hlen
    hHB
  have hw7 := e7.wb_right
  have f7 : FrameB Bcls d d7 := by grind
  rw [show d6.nreg 217090 = tK m T β p by grind [NRegs.same]] at enc7
  have enc7' := enc7 (by have := tK_le (T := T) β hm1 p; omega)
  -- height vertex
  obtain ⟨d8, k8, e8, hk8, n8⟩ := x_ifR (P := P) (a := 217070) (b := 217044) (fun _ => x_copy d7 hw7 217066 217071) fun _ => x_copy d7 hw7 217066 217072
  have f8 := f7.trans (auto exec_frameB)
  obtain ⟨d9, k9, e9, hk9, n9⟩ := x_ifR (P := P) (a := 217050) (b := 217066)
    (e := .ifLtN 217066 217050 (block [.constN 217065 0]) (block [.constN 217065 1]))
    (K := 3) (fun _ => auto x_mono (auto x_const d8 e8.wb_right 217065 0))
    fun _ => x_ifR (fun _ => auto x_const d8 e8.wb_right 217065 0)
      fun _ => auto x_const d8 e8.wb_right 217065 1
  have v9 : d9.nreg 217065 =
      if tZ n H m T β h p then 1 else 0 := by
    rw [n9.same, show d8.nreg 217066 = hidx (hpt n H (tK m T β p)) by
        rw [n8.same, (f7.1 _ (by decide)).trans h44]
        revert enc7'
        cases hpt n H (tK m T β p) with
        | vtx j => grind [Enc, hidx]
        | onEdge e h' => grind [Enc, hidx], (f8.1 _ (by decide)).trans h50]
    unfold tZ
    split_ifs <;> omega
  -- the regular-inner bit
  obtain ⟨d10, k10, e10, hk10, n10⟩ := auto x_const (P := P) d9 e9.wb_right 217064 1
  obtain ⟨d11, k11, e11, hk11, n11⟩ := x_ifR (P := P) (a := 217060) (b := 217041)
    (fun _ => auto x_const d10 e10.wb_right 217064 0) fun _ => x_skipR d10 e10.wb_right 217064
  obtain ⟨d12, k12, e12, hk12, n12⟩ := x_ifR (P := P) (a := 217042) (b := 217060)
    (fun _ => auto x_const d11 e11.wb_right 217064 0) fun _ => x_skipR d11 e11.wb_right 217064
  have hw12 := e12.wb_right
  obtain ⟨d13, k13, e13, hk13, n13⟩ := x_ifR (P := P) (a := 217060) (b := 217042)
    (e := .ifLtN 217042 217060 .skip
      (.ifLtN 217065 217027 (block [.constN 217064 0]) .skip)) (K := 5)
    (fun _ => auto x_mono (x_skipR d12 hw12 217064))
    fun _ => x_ifR (fun _ => auto x_mono (x_skipR d12 hw12 217064))
      fun _ => x_ifR (fun _ => auto x_const d12 hw12 217064 0)
        fun _ => x_skipR d12 hw12 217064
  have hw13 := e13.wb_right
  obtain ⟨d14, k14, e14, hk14, n14⟩ := x_ifR (P := P) (a := 217065) (b := 217027)
    (e := .ifLtN 217062 217027 (block [.constN 217064 0])
      (.ifLtN 217062 217021 .skip (.ifLtN 217021 217062 .skip (block [.constN 217064 0])))) (K := 7)
    (fun _ => auto x_mono (x_skipR d13 hw13 217064))
    fun _ => x_ifR (fun _ => auto x_mono (auto x_const d13 hw13 217064 0))
      fun _ => x_ifR (fun _ => auto x_mono (x_skipR d13 hw13 217064))
        fun _ => x_ifR (fun _ => x_skipR d13 hw13 217064)
          fun _ => auto x_const d13 hw13 217064 0
  obtain ⟨d15, k15, e15, hk15, n15⟩ := x_ifR (P := P) (a := 217063) (b := 217026)
    (e := .ifLtN 217026 217063 (block [.constN 217064 0]) .skip) (K := 3)
    (fun _ => auto x_mono (auto x_const d14 e14.wb_right 217064 0))
    fun _ => x_ifR (fun _ => auto x_const d14 e14.wb_right 217064 0)
      fun _ => x_skipR d14 e14.wb_right 217064
  -- frames of the last steps
  have f10 := (f8.trans (auto exec_frameB)).trans (auto exec_frameB)
  have f11 := f10.trans (auto exec_frameB)
  have f12 := f11.trans (auto exec_frameB)
  have f13 := f12.trans (auto exec_frameB)
  have f14 := f13.trans (auto exec_frameB)
  have f15 := f14.trans (auto exec_frameB)
  -- the inputs of the bit
  have q60 : ∀ {c : Config}, FrameB Bcls d c → c.nreg 217060 = p := fun hc =>
    (hc.1 _ (by decide)).trans h60
  have q27 : ∀ {c : Config}, FrameB Bcls d c → c.nreg 217027 = 1 := fun hc =>
    (hc.1 _ (by decide)).trans h27
  obtain ⟨zb, hzb⟩ : ∃ zb : ℕ, zb = if tZ n H m T β h p then 1 else 0 := by grind
  have hz1 : zb ≤ 1 := by rw [hzb]; split_ifs <;> omega
  have t65 : d12.nreg 217065 = zb := by
    rwd [n12.other, n11.other, n10.other, v9, hzb]
  have t65' : d13.nreg 217065 = zb := by
    grind [NRegs.other]
  have t62 : d13.nreg 217062 = tK m T β p := by
    rwd [n13.other, n12.other, n11.other,
      n10.other, n9.other, n8.other,
      f7'.1, n6.other, v5]
  have w11 : d11.nreg 217064 = if 6 ≤ p then 1 else 0 := by
    rw [n11.same, q60 f10, (fun hc =>
        (hc.1 _ (by decide)).trans h41) f10, n10.same]
    split_ifs <;> omega
  have w14 : d14.nreg 217064 =
      if 6 ≤ p ∧ (p = 2 * m + 6 → zb = 1) ∧
        ¬ (zb = 1 ∧ (tK m T β p = 0 ∨ tK m T β p = m)) then 1 else 0 := by
    rw [n14.same, t65', q27 f13, t62, (f13.1 _ (by decide)).trans h21, show d13.nreg 217064 = if 6 ≤ p ∧ (p = 2 * m + 6 → zb = 1) then 1 else 0 by
        rw [n13.same, q60 f12, (fun hc =>
            (hc.1 _ (by decide)).trans h42) f12, show d12.nreg 217064 = if 6 ≤ p then 1 else 0 by
            grind [NRegs.same], t65, q27 f12]
        split_ifs <;> omega]
    split_ifs <;> omega
  have w15' : d15.nreg 217064 =
      if (6 ≤ p ∧ (p = 2 * m + 6 → zb = 1) ∧
        ¬ (zb = 1 ∧ (tK m T β p = 0 ∨ tK m T β p = m))) ∧
          (tU m T β p < m ↔ liV li = 1) then 1 else 0 := by
    rw [n15.same, show d14.nreg 217063 = if tU m T β p < m then 1 else 0 by
        rwd [n14.other, n13.other, n12.other,
          n11.other, n10.other, n9.other, n8.other,
          f7'.1, n6.other, n5.other, show d4.nreg 217063 = if tU m T β p < m then 1 else 0 by
            grind [NRegs.same]], (fun hc =>
        (hc.1 _ (by decide)).trans h26) f14, w14]
    have := liV_le li
    split_ifs <;> omega
  have w15 : d15.nreg 217064 = if RegIn n H li m T β h p then 1 else 0 := by
    rw [w15']; exact if_congr (by
                   unfold RegIn
                   rw [show liV li = 1 ↔ li = true by cases li <;> simp [liV], ← show tZ n H m T β h p ↔ zb = 1 by
                       rw [hzb]; constructor
                       all_goals grind]
                   constructor
                   · rintro ⟨⟨h6, hlast, hirr⟩, hside⟩; exact ⟨h6, hp, hlast, hirr, hside⟩
                   · rintro ⟨h6, -, hlast, hirr, hside⟩; exact ⟨by grind, hside⟩) rfl rfl
  simp only [clsS, seqs_cons₂, seqs_one]
  refine ⟨d15, _, e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7 ;; e8 ;; e9 ;;
      e10 ;; e11 ;; e12 ;; e13 ;; e14 ;; e15, by omega, w15, ?_, f15⟩
  · exact enc7'.congr (by
        rwd [n15.other, n14.other, n13.other,
          n12.other, n11.other, n10.other,
          n9.other, n8.other]) (by
        rwd [n15.other, n14.other, n13.other,
          n12.other, n11.other, n10.other,
          n9.other, n8.other]) (by
        rwd [n15.other, n14.other, n13.other,
          n12.other, n11.other, n10.other,
          n9.other, n8.other])

end cls

/-! ## The interior edge of a host point -/

/-- The registers `peS` writes. -/
def Bpe (r : ℕ) : Bool := decide (217100 ≤ r ∧ r ≤ 217104)

attribute [grind =] Bpe

theorem wr_pe : wr Bpe peS = true := by decide

section pe

variable {P : Polygon} {W : ℕ}

/-- **`peS`**: `217100 := pEdge li n s` for the encoded host point `s`. -/
theorem peS_exec (d : Config) (hw : WordsBounded W d) {s : SymPt}
    (hs : s.Lt n) (henc : Enc d s) (hnW : n ≤ W)
    (h20 : d.nreg 217020 = n) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (h44 : d.nreg 217044 = 2) :
    runs P W peS d 40 d', d'.nreg 217100 = pEdge li n s ∧ FrameB Bpe d d' := by
  obtain ⟨d', k, ex, hk, hv⟩ : runs P W peS d 40 d', d'.nreg 217100 = pEdge li n s := by
    cases s with
    | vtx j =>
      simp only [Enc] at henc
      refine spec_ifLtN_true (by omega) ?_
      obtain ⟨d1, k1, e1, hk1, n1, -⟩ := auto ivBS_exec (P := P) d hw (src := 217071) (dst := 217100)
      exact ⟨d1, k1, e1, by omega, by rw [n1, Machine.upd_same, henc.2]; rfl⟩
    | onEdge e h =>
      simp only [Enc] at henc
      simp only [SymPt.Lt] at hs
      refine spec_ifLtN_false (by omega) ?_
      obtain ⟨d1, k1, e1, hk1, a1, o1, -, m1, -⟩ := auto qES_exec (P := P) d hw (src := 217071)
        (dst := 217101)
      have hq := DownMath.qE_lt li hs.1
      rw [henc.2.1] at a1
      obtain ⟨d2, k2, e2, hk2, n2, -⟩ := auto succS_exec (P := P) d1 e1.wb_right (src := 217101)
        (dst := 217102) _
        _ _ hnW
      have b2 : d2.nreg 217102 = (DrvR.qE li n e + 1) % n := by rw [n2, Machine.upd_same, a1]
      have o2 : keeps d2 d1 [217102] := fun r hr => by
        rw [n2, auto Machine.upd_other]
      obtain ⟨d3, k3, e3, hk3, n3, -⟩ := auto ivBS_exec (P := P) d2 e2.wb_right (src := 217102)
        (dst := 217103) (n := n) (li := li)
      have b3 : d3.nreg 217103 = DrvR.ivB li n ((DrvR.qE li n e + 1) % n) := by
        rw [n3, Machine.upd_same, b2]
      have o3 : keeps d3 d2 [217103] := fun r hr => by
        rw [n3, auto Machine.upd_other]
      obtain ⟨d4, k4, e4, hk4⟩ := x_ifR (P := P) (a := 217072) (b := 217103)
        (e := .ifLtN 217103 217072 (block [.copyN 217100 217101]) (block [.copyN 217100 217102])) (K := 3) (fun _ => auto x_mono (x_copy d3 e3.wb_right 217100 217101))
        fun _ => x_ifR (fun _ => x_copy d3 e3.wb_right 217100 217101)
          fun _ => x_copy d3 e3.wb_right 217100 217102
      refine ⟨d4, k1 + (k2 + (k3 + k4)), e1 ;; e2 ;; e3 ;; e4, by omega, ?_⟩
      grind [pEdge, NRegs.same]
  exact ⟨d', k, ex, hk, hv, exec_frameB ex wr_pe⟩
