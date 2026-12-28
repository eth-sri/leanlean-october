module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvHPart

/-!
# Down-phase driver, host RAM (D3a), part 6: one arc

* `HEnv`: the static environment of the arc loop (constants, region data, the normal form
  readable below the buffer `T`, word bounds); it survives the loop's writes (`HEnv.keep`);
* `ldS_exec`: the arcs `arcs[t]`, `arcs[(t + 1) mod A]` and their ends;
* `junS_exec`, `cpEm_exec`: the junction point and the copied points;
* `arcBody_exec`: one iteration appends `arcIt li n N r t` to the buffer.
-/

namespace Chazelle.Core.DrvH

open Machine Machine.Stmt Programs BuildRam DrvR

@[expose] public section

variable {n r T t A e h : ℕ} {N : NF} {li : Bool} {d d' c c' : Config} {xs : List HostItem}
  {p s x : WPos}

/-- **The static environment of the arc loop**: constants, region data, the normal form readable
below `T`, the word bounds. -/
structure HEnv (W n : ℕ) (N : NF) (r : ℕ) (li : Bool) (T : ℕ) (d : Config) : Prop where
  K : Kst n li d
  F : HFacts n N r
  aR : d.nreg 215030 = (N.region r).arcs.length
  kR : d.nreg 215031 = (N.region r).chords.length
  tR : d.nreg 215032 = T
  arcs : ∀ t, t < (N.region r).arcs.length →
    d.nmem (d.nreg 215027 + (d.nreg 215028 + t)) = (N.region r).arcs.getD t 0 ∧
    d.nreg 215027 + (d.nreg 215028 + t) < T
  chs : ∀ v, v < (N.region r).chords.length →
    d.nmem (d.nreg 215027 + (d.nreg 215029 + v)) = (N.region r).chords.getD v 0 ∧
    d.nreg 215027 + (d.nreg 215029 + v) < T
  arcR : ∀ j, j < N.arcs.length →
    d.nmem (d.nreg 215026 + 5 * j + 1) = (N.arc j).s.edge ∧
    d.nmem (d.nreg 215026 + 5 * j + 2) = (N.arc j).s.hgt ∧
    d.nmem (d.nreg 215026 + 5 * j + 3) = (N.arc j).e.edge ∧
    d.nmem (d.nreg 215026 + 5 * j + 4) = (N.arc j).e.hgt ∧ d.nreg 215026 + 5 * j + 4 < T
  chR : ∀ i, i < N.nChords → d.nmem (d.nreg 215025 + 5 * i) = (N.chord i).h ∧
    d.nmem (d.nreg 215025 + 5 * i + 1) = (N.chord i).lp ∧
    d.nmem (d.nreg 215025 + 5 * i + 2) = (N.chord i).rp ∧ d.nreg 215025 + 5 * i + 2 < T
  hT : T + 200 ≤ W
  hn : 8 * n + 32 ≤ W
  hn0 : 0 < n

/-- The environment survives the arc loop's writes. -/
theorem HEnv.keep {W : ℕ}
    (h : HEnv W n N r li T d) (hf : FrameM Bdyn d d') (hm : sameBelow T d'.nmem d.nmem) :
    HEnv W n N r li T d' := by
  have g := hf.1
  refine ⟨auto h.K.frame, h.F, by grind [aR],
    by grind [kR], by grind [tR], fun t ht => ?_, fun v hv => ?_,
    fun j hj => ?_, fun i hi => ?_, h.hT, h.hn, h.hn0⟩
  all_goals grind [chs, arcR, chR, arcs]

theorem add_1_1 (a : ℕ) : a + 1 + 1 = a + 2 := rfl
theorem add_5 (a b : ℕ) : a + (b + b + (b + b) + b) = a + 5 * b := by ring

theorem mod_succ_of_lt (ht : t < A) : (t + 1) % A = if t + 1 < A then t + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show t + 1 = A by omega, Nat.mod_self]

section exec

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "have_hmem_3" : tactic => `(tactic| (
    have hmem : ∀ t', t' < (N.region r).arcs.length → (N.region r).arcs.getD t' 0 ∈ (N.region r).arcs :=
      by grind))

set_option maxHeartbeats 1000000 in
/-- **Loading the arcs of iteration `t`** and their ends. -/
theorem ldS_exec (d : Config) (hw : WordsBounded W d)
    (hE : HEnv W n N r li T d) (h41 : d.nreg 215041 = t) (ht : t < (N.region r).arcs.length) :
    runs P W ldS d 30 d', d'.nreg 215046 = (N.arc ((N.region r).arcs.getD t 0)).e.edge ∧
      d'.nreg 215047 = (N.arc ((N.region r).arcs.getD t 0)).e.hgt ∧
      d'.nreg 215048 = (N.arc ((N.region r).arcs.getD ((t + 1) % (N.region r).arcs.length) 0)).s.edge ∧
      d'.nreg 215049 = (N.arc ((N.region r).arcs.getD ((t + 1) % (N.region r).arcs.length) 0)).s.hgt ∧
      d'.nreg 215050 = (N.arc ((N.region r).arcs.getD ((t + 1) % (N.region r).arcs.length) 0)).e.edge ∧
      d'.nreg 215051 = (N.arc ((N.region r).arcs.getD ((t + 1) % (N.region r).arcs.length) 0)).e.hgt ∧
      d'.nmem = d.nmem ∧ FrameM Bld d d' := by
  have_hmem_3
  have K := hE.K
  have hT := hE.hT
  obtain ⟨b1, b2⟩ := hE.arcs t ht
  obtain ⟨p1, p2, p3, p4, p5⟩ := hE.arcR _ (hE.F.harc _ (hmem t ht)).1
  rw [mod_succ_of_lt ht]
  by_cases hlt : t + 1 < (N.region r).arcs.length
  · simp only [hlt, ↓reduceIte]
    obtain ⟨c1, c2⟩ := hE.arcs (t + 1) hlt
    obtain ⟨q1, q2, q3, q4, q5⟩ := hE.arcR _ (hE.F.harc _ (hmem _ hlt)).1
    obtain ⟨d', k, ex, hk, h1, h2, h3, h4, h5, h6, hm⟩ : runs P W ldS d 30 d',
      d'.nreg 215046 = (N.arc ((N.region r).arcs.getD t 0)).e.edge ∧
        d'.nreg 215047 = (N.arc ((N.region r).arcs.getD t 0)).e.hgt ∧
        d'.nreg 215048 = (N.arc ((N.region r).arcs.getD (t + 1) 0)).s.edge ∧
        d'.nreg 215049 = (N.arc ((N.region r).arcs.getD (t + 1) 0)).s.hgt ∧
        d'.nreg 215050 = (N.arc ((N.region r).arcs.getD (t + 1) 0)).e.edge ∧
        d'.nreg 215051 = (N.arc ((N.region r).arcs.getD (t + 1) 0)).e.hgt ∧
        d'.nmem = d.nmem := by
      refine spec_seq ?_
      exec_block
      all_goals try (config_simp; (try simp only [h41, K.one]); omega)
      refine spec_seq ?_
      refine spec_ifLtN_true (by config_simp; simp only [h41, K.one, hE.aR]; omega) ?_
      refine spec_skip ‹_› ?_
      exec_block
      all_goals try (config_simp; (try simp only [h41, K.one, K.three, b1, c1, add_5, add_1_1]); omega)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
        simp only [h41, K.one, K.three, b1, c1, add_5, add_1_1, p3, p4, q1, q2,
          q3, q4]
    exact ⟨d', k, ex, hk, h1, h2, h3, h4, h5, h6, hm, exec_frameM ex wrM_ldS⟩
  · simp only [hlt, ↓reduceIte]
    have h0 : 0 < (N.region r).arcs.length := by omega
    obtain ⟨c1, c2⟩ := hE.arcs 0 h0
    rw [Nat.add_zero] at c1 c2
    obtain ⟨q1, q2, q3, q4, q5⟩ := hE.arcR _ (hE.F.harc _ (hmem _ h0)).1
    obtain ⟨d', k, ex, hk, h1, h2, h3, h4, h5, h6, hm⟩ : runs P W ldS d 30 d',
      d'.nreg 215046 = (N.arc ((N.region r).arcs.getD t 0)).e.edge ∧
        d'.nreg 215047 = (N.arc ((N.region r).arcs.getD t 0)).e.hgt ∧
        d'.nreg 215048 = (N.arc ((N.region r).arcs.getD 0 0)).s.edge ∧
        d'.nreg 215049 = (N.arc ((N.region r).arcs.getD 0 0)).s.hgt ∧
        d'.nreg 215050 = (N.arc ((N.region r).arcs.getD 0 0)).e.edge ∧
        d'.nreg 215051 = (N.arc ((N.region r).arcs.getD 0 0)).e.hgt ∧
        d'.nmem = d.nmem := by
      refine spec_seq ?_
      exec_block
      all_goals try (config_simp; (try simp only [h41, K.one]); omega)
      refine spec_seq ?_
      refine spec_ifLtN_false (by config_simp; simp only [h41, K.one, hE.aR]; omega) ?_
      exec_block
      all_goals try (config_simp; (try simp only [h41, K.one, K.three, b1, c1, add_5, add_1_1,
        Nat.add_zero]); omega)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
        simp only [h41, K.one, K.three, b1, c1, add_5, add_1_1, p3, p4, q1, q2,
          q3, q4, Nat.add_zero]
    exact ⟨d', k, ex, hk, h1, h2, h3, h4, h5, h6, hm, exec_frameM ex wrM_ldS⟩

/-- **Copy a point into the emit registers and emit it.** -/
theorem cpEm_exec (a b : ℕ) (hb : b ≠ 215064) (d : Config)
    (hw : WordsBounded W d)
 (hK : Kst n li d) (h1 : d.nreg a = e) (h2 : d.nreg b = h)
    (hB : Buf n T xs d) (hW1 : T + 3 * xs.length + 3 ≤ W) (hW2 : ptsLen n xs + 1 ≤ W)
    (hW3 : e + 1 ≤ W) :
    runs P W (block [.copyN 215064 a, .copyN 215065 b] ;; emitS) d 17 d',
      Buf n T (xs ++ [ptE li n e h]) d' ∧
      sameBelow (T + 3 * xs.length) d'.nmem d.nmem ∧
      FrameM (fun q => Bem q || decide (q = 215064) || decide (q = 215065)) d d' := by
  have e₁ := Exec.copyN (P := P) hw 215064 a
  have e₂ := Exec.copyN (P := P) e₁.wb_right 215065 b
  set d₁ := { d with nreg := upd d.nreg 215064 (d.nreg a) } with hd₁
  set d₂ := { d₁ with nreg := upd d₁.nreg 215065 (d₁.nreg b) } with hd₂
  have g : keeps d₂ d [215064, 215065] := by grind
  obtain ⟨d₃, k₃, e₃, hk₃, B₃, m₃, f₃⟩ := auto emitS_exec (P := P) d₂ e₂.wb_right ⟨by rwd [g, hK.one],
      by rwd [g, hK.nn], by rwd [g, hK.zero],
      by rwd [g, hK.three], by rwd [g, hK.two],
      by rwd [g, hK.li]⟩ _ (show d₂.nreg 215065 = h by
      grind) ⟨hB.1, by rwd [g, hB.2.1],
      by rwd [g, hB.2.2.1], by rwd [g, hB.2.2.2]⟩
  refine ⟨d₃, 2 + k₃, (e₁ ;; e₂ ;; .skip e₂.wb_right) ;; e₃, by omega, B₃, by omega, ?_⟩
  grind

theorem wpos_ne (h : p ≠ s) : ¬ (p.edge = s.edge ∧ p.hgt = s.hgt) := by
  rintro ⟨h1⟩; apply h; cases p; cases s; simp_all

/-- **The junction point.** -/
theorem junS_exec (d : Config) (hw : WordsBounded W d)
 (hK : Kst n li d) (h52 : d.nreg 215052 = p.edge) (h53 : d.nreg 215053 = p.hgt)
    (h48 : d.nreg 215048 = s.edge) (h49 : d.nreg 215049 = s.hgt) (hp : p.edge < n)
    (hph : p.hgt ≤ n) (hs : s.edge < n) (hsh : s.hgt ≤ n) (hB : Buf n T xs d)
    (hW1 : T + 3 * xs.length + 3 ≤ W) (hW2 : ptsLen n xs + 1 ≤ W) (hW3 : 2 * n + 1 ≤ W) :
    runs P W junS d 30 d', Buf n T (xs ++ (if p = s then [] else [ptI li n p false])) d' ∧
      sameBelow (T + 3 * xs.length) d'.nmem d.nmem ∧ FrameM Bjun d d' := by
  obtain ⟨d₁, k₁, e₁, hk₁, v60, m₁⟩ : runsEq P W (block [.subN 215060 215052 215048,
      .subN 215063 215048 215052, .addN 215060 215060 215063, .subN 215061 215053 215049,
      .subN 215063 215049 215053, .addN 215061 215061 215063, .addN 215060 215060 215061]) d 7 d₁,
    d₁.nreg 215060 = p.edge - s.edge + (s.edge - p.edge) + (p.hgt - s.hgt + (s.hgt - p.hgt)) ∧
      d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  have f₁ : FrameM (fun q => decide (q = 215060) || decide (q = 215061) || decide (q = 215063))
    d d₁ := auto exec_frameM
  have K₁ := auto hK.frame
  have B₁ := auto hB.frame
  by_cases hps : p = s
  · refine ⟨d₁, 7 + (0 + 1), auto (Exec.seq e₁ (.ifLtN_true (by rw [show d₁.nreg 215060 = 0 by grind, K₁.one]; omega)
      (.skip e₁.wb_right))).cast, by omega, ?_, by grind, auto f₁.mono⟩
    grind
  · have hne := wpos_ne hps
    have h1 : 1 ≤ d₁.nreg 215060 := by omega
    obtain ⟨d₂, k₂, e₂, hk₂, B₂, m₂, f₂⟩ := auto cpEm_exec (P := P) 215052 215053 _ d₁
      e₁.wb_right K₁ (by rwd [f₁.1, h52]) (by rwd [f₁.1, h53])
    refine ⟨d₂, k₁ + (k₂ + 2), e₁ ;; .ifLtN_false (by rw [K₁.one]; omega) e₂, by omega, ?_,
      by grind, (f₁.mono (by grind)).trans (f₂.mono fun q hq => ?_)⟩
    · simp only [hps, ↓reduceIte]; exact B₂
    · simp only [Bjun, Bool.or_eq_true, decide_eq_true_eq] at hq ⊢
      rcases hq with (h | h) | h
      · exact Or.inl h
      · right; omega
      · right; omega

theorem partner_bounds (hF : HFacts n N r)
    (hx : x.edge < n) (hxh : x.hgt ≤ n) :
    (N.partner r x).edge < n ∧ (N.partner r x).hgt ≤ n := by
  rw [partner_eq]
  cases hf : (N.region r).chords.find? (pmatch N x) with
  | none => grind [resOf]
  | some i =>
    obtain ⟨-, hl⟩ := hF.hch i (List.mem_of_find?_eq_some hf)
    grind [CRec.rpos, CRec.lpos, resOf]

theorem sub_Bdyn {B : ℕ → Bool} (h : ∀ q, B q = true → q = 215011 ∨ q = 215012 ∨
    (215040 ≤ q ∧ q < 216000)) (hf : FrameM B c c') : FrameM Bdyn c c' :=
  by grind

set_option maxHeartbeats 2000000 in
/-- **One iteration of the arc loop**: appends `arcIt li n N r t`. -/
theorem arcBody_exec (d : Config) (hw : WordsBounded W d)
 (hE : HEnv W n N r li T d) (h41 : d.nreg 215041 = t)
    (ht : t < (N.region r).arcs.length) (hB : Buf n T (pre li n N r t) d) :
    runs P W arcBody d 300 d', d'.nreg 215041 = t + 1 ∧
      Buf n T (pre li n N r (t + 1)) d' ∧ sameBelow T d'.nmem d.nmem ∧
      FrameM Bdyn d d' := by
  have_hmem_3
  set jp := (N.region r).arcs.getD t 0 with hjp
  set j := (N.region r).arcs.getD ((t + 1) % (N.region r).arcs.length) 0 with hj
  obtain ⟨-, -, -, hxe, hxh⟩ := hE.F.harc jp (hmem t ht)
  obtain ⟨-, hse, hsh, hee, heh⟩ := hE.F.harc j (hmem _ (auto Nat.mod_lt))
  have hn := hE.hn
  have hT := hE.hT
  set xs := pre li n N r t with hxs
  have hxl : xs.length ≤ 4 * t := pre_length_le li n N r t
  have hxp : ptsLen n xs ≤ (n + 3) * t := ptsLen_pre_le li hE.hn0 N r t
  have hA5 := hE.F.hA
  have hxp' : ptsLen n xs ≤ 4 * n + 12 := by
    have : (n + 3) * t ≤ (n + 3) * 4 := auto Nat.mul_le_mul_left
    omega
  -- loading
  obtain ⟨d₁, k₁, e₁, hk₁, v46, v47, v48, v49, v50, v51, m₁, f₁⟩ := auto ldS_exec (P := P) d
  have K₁ := auto hE.K.frame
  obtain ⟨d₂, k₂, e₂, hk₂, v52, v53, m₂, f₂⟩ := auto partS_exec (P := P) d₁ e₁.wb_right K₁ hE.F v46 v47
    hxe hxh (by grind [HEnv.kR])
    (fun v hv => by
      obtain ⟨a1⟩ := hE.chs v hv
      grind)
    fun i hi => by
      obtain ⟨a1⟩ := hE.chR i hi
      grind
  have K₂ := auto K₁.frame
  have g₂ := f₂.1
  obtain ⟨hpe, hph⟩ := partner_bounds hE.F hxe hxh
  -- the junction
  obtain ⟨d₃, k₃, e₃, hk₃, B₃, m₃, f₃⟩ := auto junS_exec (P := P) d₂ e₂.wb_right K₂ v52 v53
    _ _ hpe hph hse hsh (auto (auto hB.frame).frame)
  have K₃ := auto K₂.frame
  have g₃ := f₃.1
  set ys := xs ++ (if N.partner r (N.arc jp).e = (N.arc j).s then []
    else [ptI li n (N.partner r (N.arc jp).e) false]) with hys
  have hyl : ys.length ≤ xs.length + 1 := by grind
  have hyp : ptsLen n ys ≤ ptsLen n xs + 1 := by
    rw [hys, ptsLen_append]; split_ifs
    · simp [ptsLen_nil]
    · rw [ptI, ptsLen_pt]
  -- the start point
  obtain ⟨d₄, k₄, e₄, hk₄, B₄, m₄, f₄⟩ := auto cpEm_exec (P := P) 215048 215049 _ d₃ (e := (N.arc j).s.edge) (h := (N.arc j).s.hgt)
    e₃.wb_right
  have K₄ := auto K₃.frame
  obtain ⟨d₅, k₅, e₅, hk₅, B₅, v72, m₅, f₅⟩ := auto runS_exec (P := P) d₄ e₄.wb_right K₄
    _
    _
    _ hse hee B₄
    _
    (by rw [ptsLen_append, ptE, ptsLen_pt]; omega)
  have K₅ := auto K₄.frame
  have hrl := runItems_length_le li n (N.arc j).s (N.arc j).e
  have hrp : ptsLen n (runItems li n (N.arc j).s (N.arc j).e) < n :=
    (ptsLen_runItems li hE.hn0 _ _).symm ▸ runCnt_lt li hE.hn0 _ _
  -- the end point
  obtain ⟨d₆, k₆, e₆, hk₆, B₆, m₆, f₆⟩ := auto cpEm_exec (P := P) 215072 215051 _ d₅
    (h := (N.arc j).e.hgt)
    e₅.wb_right K₅ v72
    (by rwd [f₅.1, f₄.1, g₃, g₂, v51]) B₅
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [ptsLen_append, ptE, ptsLen_pt]; omega)
    (by split_ifs <;> [have := Nat.mod_lt ((N.arc j).e.edge + n - 1) hE.hn0; skip] <;> omega)
  have K₆ := auto K₅.frame
  have r41 : d₆.nreg 215041 = t := by
    rwd [f₆.1, f₅.1, f₄.1, g₃, g₂,
      f₁.1, h41]
  have e₇ := Exec.addN (P := P) e₆.wb_right 215041 215041 215020 (by rw [r41, K₆.one]; omega)
  set d₇ := { d₆ with nreg := upd d₆.nreg 215041 (d₆.nreg 215041 + d₆.nreg 215020) }
    with hd₇
  have f₇ : FrameM (fun q => decide (q = 215041)) d₆ d₇ :=
    exec_frameM e₇ (by decide)
  have B₇ := auto B₆.frame f₇ _ rfl
  refine ⟨d₇, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + (1 + 0)))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; .skip e₇.wb_right,
    by omega, ?_, ?_, fun a ha => ?_, ?_⟩
  · simp only [hd₇, Programs.Config.nreg_mk, Machine.upd_same, r41, K₆.one]
  · have e : pre li n N r (t + 1) = ys ++ [ptE li n (N.arc j).s.edge (N.arc j).s.hgt] ++
        runItems li n (N.arc j).s (N.arc j).e ++
        [ptE li n (if atVtx li n (N.arc j).e then ((N.arc j).e.edge + n - 1) % n
          else (N.arc j).e.edge) (N.arc j).e.hgt] := by
      rw [pre_succ, hys]
      simp only [arcIt, arcItems, List.append_assoc]
      rfl
    grind
  · rwd [m₆, m₅,
      m₄, m₃, m₂, m₁]
  · refine ((((((sub_Bdyn ?_ f₁).trans (sub_Bdyn ?_ f₂)).trans (sub_Bdyn ?_ f₃)).trans
      (sub_Bdyn ?_ f₄)).trans (sub_Bdyn ?_ f₅)).trans (sub_Bdyn ?_ f₆)).trans (sub_Bdyn ?_ f₇) <;>
      intro q hq <;>
      simp only [Bld, Bpart, Bjun, Bem, Brun, Bool.or_eq_true, decide_eq_true_eq] at hq <;> omega
