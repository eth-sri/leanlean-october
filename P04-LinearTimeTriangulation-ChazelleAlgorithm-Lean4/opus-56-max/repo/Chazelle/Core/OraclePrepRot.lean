module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepRotSort

/-!
# Lemma 3.6 (WP-H), preprocessing part 22: the rotation array on the RAM

With the darts sorted (`s t` at `Sb + t`) by their vertices (`G d` at `VT + d`) and keys, `fpS`
writes the first position of each vertex into the array at `FPb` (a scatter over the positions in
decreasing order), and `rotS` writes `rotN` of every position `t` at `ROTb + s t`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W Sb VT M FPb i N t n ROTb a : ℕ} {c : Config}
  {G s G' s' g pr pr' q q' m₁ : ℕ → ℕ}

/-- The registers written by the rotation bodies. -/
def BR (r : ℕ) : Bool := decide (60064 ≤ r ∧ r ≤ 60070)

attribute [grind =] BR

/-! ## The first positions -/

/-- The body of `fpS`: address `FPb + G (s (M - 1 - i))`, value `M - 1 - i`. -/
def fpBody : Stmt :=
  block [.subN 60065 60060 60063, .subN 60065 60065 120011, .addN 60067 60007 60065,
    .loadN 60067 60067, .addN 60067 60050 60067, .loadN 60067 60067, .addN 60064 60061 60067]

section
variable (hw : WordsBounded W c)
include hw

theorem fpBody_exec
    (h7 : c.nreg 60007 = Sb) (h50 : c.nreg 60050 = VT)
    (h60 : c.nreg 60060 = M) (h61 : c.nreg 60061 = FPb) (h1 : c.nreg 120011 = 1)
    (hi : c.nreg 60063 = i) (hiM : i < M) (hSW : Sb + M ≤ W) (hVW : VT + M ≤ W)
    (hs : c.nmem (Sb + (M - 1 - i)) < M)
    (hFW : FPb + c.nmem (VT + c.nmem (Sb + (M - 1 - i))) ≤ W) :
    runs P W fpBody c 7 c', FrameB BR c c' ∧
      c'.nreg 60064 = FPb + c.nmem (VT + c.nmem (Sb + (M - 1 - i))) ∧
      c'.nreg 60065 = M - 1 - i := by
  suffices H : ∃ c' k, Exec P W fpBody c c' k ∧ k ≤ 7 ∧
      c'.nreg 60064 = FPb + c.nmem (VT + c.nmem (Sb + (M - 1 - i))) ∧
      c'.nreg 60065 = M - 1 - i by
    obtain_c_3
  exec_block
  all_goals grind

/-- The environment of `fpS`. -/
def FPJ (Sb VT M FPb : ℕ) (m₀ : ℕ → ℕ) (c : Config) : Prop :=
  c.nreg 60007 = Sb ∧ c.nreg 60050 = VT ∧ c.nreg 60060 = M ∧ c.nreg 60061 = FPb ∧
    c.nreg 120011 = 1 ∧ ∀ a, a < FPb → c.nmem a = m₀ a

/-- **The first positions**: a scatter over `i < M`. -/
def fpS : Stmt := scatS 60063 60060 120011 60064 60065 fpBody

theorem fpS_exec
    (hJ : FPJ Sb VT M FPb c.nmem c) (hSF : Sb + M ≤ FPb) (hVF : VT + M ≤ FPb)
    (hs : ∀ t, t < M → c.nmem (Sb + t) < M) (hG : ∀ d, d < M → c.nmem (VT + d) < N)
    (hFW : FPb + N ≤ W) :
    runs P W fpS c (M * 11 + 3) c', (agreesOn r c' c, BR r = false → r ≠ 60063) ∧
      (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.nmem = scat c.nmem (fun i => FPb + c.nmem (VT + c.nmem (Sb + (M - 1 - i))))
        (fun i => M - 1 - i) M ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ FPJ Sb VT M FPb c.nmem c' := by
  obtain ⟨c', k, ex, hk, r', rr', mm, rm, o, J', -⟩ := auto scatS_exec (P := P)
    (ri := 60063) (ra := 60064)
    (B := BR) _ _ _ _ _
    (FPJ Sb VT M FPb c.nmem) FPb
    (by grind [FPJ]) (fun i => FPb + c.nmem (VT + c.nmem (Sb + (M - 1 - i))))
    (fun i => M - 1 - i) _
    (fun i d hi hJd hwd hri => by
      obtain ⟨a7, a50, a60, a61, a1, am⟩ := hJd
      have e2 : d.nmem (VT + d.nmem (Sb + (M - 1 - i))) =
          c.nmem (VT + c.nmem (Sb + (M - 1 - i))) := by grind
      obtain ⟨d', k, ex, hk, F, v1, v2⟩ := fpBody_exec hwd a7 a50 a60 a61 a1 hri hi
        (by omega) (by omega) (by grind) (by grind)
      exact ⟨d', k, ex, hk, F, by omega, v2⟩)
    hw hJ hJ.2.2.1 hJ.2.2.2.2.1
  exact ⟨c', k, ex, by nlinarith, r', rr', mm, rm, o, J'⟩

end

theorem fpN_spec' (ht : t < M) :
    fpN M G s (G (s t)) < M ∧ G (s (fpN M G s (G (s t)))) = G (s t) ∧
      ∀ t', t' < M → G (s t') = G (s t) → fpN M G s (G (s t)) ≤ t' := by
  classical
  have_hex_2
  exact ⟨a, b, fun t' ht' e => auto Nat.find_min'⟩

theorem fpN_congr (h : ∀ t, t < M → G (s t) = G' (s' t)) (v : ℕ) :
    fpN M G s v = fpN M G' s' v := by
  classical
  by_cases hex : ∃ t, t < M ∧ G (s t) = v
  · obtain ⟨t, ht, rfl⟩ := hex
    obtain ⟨a1⟩ := fpN_spec' (G := G) (s := s) ht
    obtain ⟨b1⟩ := fpN_spec' (G := G') (s := s') ht
    grind
  grind [fpN]

/-- **The first-position array** holds `fpN`. -/
theorem fp_scat (hg : ∀ i, i < M → g i = FPb + G (s (M - 1 - i)))
    (m : ℕ → ℕ) (ht : t < M) :
    scat m g (fun i => M - 1 - i) M (FPb + G (s t)) = fpN M G s (G (s t)) := by
  obtain ⟨f1⟩ := fpN_spec' (G := G) (s := s) ht
  set t₀ := fpN M G s (G (s t))
  have ha : FPb + G (s t) = g (M - 1 - t₀) := by
    grind
  rw [ha, auto scat_at]
  omega

theorem rotN_congr (hs : sameBelow M s s')
    (h : ∀ t, t < M → G (s t) = G' (s' t)) (ht : t < M) :
    rotN M G s t = rotN M G' s' t := by
  grind [fpN_spec', rotN]

theorem SortedSeq.congr (h : SortedSeq (fun i => (pr i, pr' i)) s n)
 (hq : ∀ t, t < n → pr (s t) = q (s t) ∧ pr' (s t) = q' (s t)) :
    SortedSeq (fun i => (q i, q' i)) s n := fun t t' htt ht' => by
  have := h t t' htt ht'
  grind

/-! ## The rotation -/

/-- `s t`, `ROTb + s t`, `G (s t)`, `t + 1`. -/
def rPre : Stmt :=
  block [.addN 60066 60007 60063, .loadN 60068 60066, .addN 60064 60062 60068,
    .addN 60067 60050 60068, .loadN 60067 60067, .addN 60069 60063 120011]

/-- `s (t + 1)` in `60065`, `G (s (t + 1))` in `60070`. -/
def rNext : Stmt :=
  block [.addN 60066 60066 120011, .loadN 60065 60066, .addN 60070 60050 60065,
    .loadN 60070 60070]

/-- `s (FP (G (s t)))` in `60065`. -/
def rFb : Stmt :=
  block [.addN 60070 60061 60067, .loadN 60070 60070, .addN 60070 60007 60070,
    .loadN 60065 60070]

/-- The body of `rotS`. -/
def rotBody : Stmt :=
  rPre ;; .ifLtN 60069 60060
    (rNext ;; .ifLtN 60070 60067 rFb (.ifLtN 60067 60070 rFb .skip)) rFb

/-- The environment of `rotS` (memory `m₁` below `ROTb`). -/
def RotJ (Sb VT M FPb ROTb : ℕ) (m₁ : ℕ → ℕ) (c : Config) : Prop :=
  c.nreg 60007 = Sb ∧ c.nreg 60050 = VT ∧ c.nreg 60060 = M ∧ c.nreg 60061 = FPb ∧
    c.nreg 60062 = ROTb ∧ c.nreg 120011 = 1 ∧ ∀ a, a < ROTb → c.nmem a = m₁ a

section
variable (hw : WordsBounded W c)
include hw

theorem rPre_exec
    (h7 : c.nreg 60007 = Sb) (h50 : c.nreg 60050 = VT)
    (h62 : c.nreg 60062 = ROTb) (h1 : c.nreg 120011 = 1) (hi : c.nreg 60063 = t)
    (hb1 : Sb + t + 1 ≤ W) (hb2 : ROTb + c.nmem (Sb + t) ≤ W) (hb3 : VT + c.nmem (Sb + t) ≤ W) :
    runsEq P W rPre c 6 c',
      FrameB (fun r => decide (r = 60064 ∨ r = 60066 ∨ r = 60067 ∨ r = 60068 ∨ r = 60069)) c c' ∧
      c'.nreg 60066 = Sb + t ∧ c'.nreg 60064 = ROTb + c.nmem (Sb + t) ∧
      c'.nreg 60067 = c.nmem (VT + c.nmem (Sb + t)) ∧ c'.nreg 60069 = t + 1 := by
  suffices H : ∃ c' k, Exec P W rPre c c' k ∧ k = 6 ∧
      c'.nreg 60066 = Sb + t ∧ c'.nreg 60064 = ROTb + c.nmem (Sb + t) ∧
      c'.nreg 60067 = c.nmem (VT + c.nmem (Sb + t)) ∧ c'.nreg 60069 = t + 1 by
    obtain ⟨c', k, ex, hk, a, b, d, e⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, a, b, d, e⟩
  exec_block
  all_goals grind

theorem rNext_exec
    (h50 : c.nreg 60050 = VT) (h1 : c.nreg 120011 = 1) (h66 : c.nreg 60066 = a)
    (hb1 : a + 1 ≤ W) (hb2 : VT + c.nmem (a + 1) ≤ W) :
    runsEq P W rNext c 4 c', FrameB (fun r => decide (r = 60065 ∨ r = 60066 ∨ r = 60070)) c c' ∧
      c'.nreg 60065 = c.nmem (a + 1) ∧ c'.nreg 60070 = c.nmem (VT + c.nmem (a + 1)) := by
  suffices H : ∃ c' k, Exec P W rNext c c' k ∧ k = 4 ∧
      c'.nreg 60065 = c.nmem (a + 1) ∧ c'.nreg 60070 = c.nmem (VT + c.nmem (a + 1)) by
    obtain ⟨c', k, ex, hk, x, y⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, x, y⟩
  exec_block
  all_goals grind

theorem rFb_exec
    {g : ℕ} (h7 : c.nreg 60007 = Sb) (h61 : c.nreg 60061 = FPb) (h67 : c.nreg 60067 = g)
    (hb1 : FPb + g ≤ W) (hb2 : Sb + c.nmem (FPb + g) ≤ W) :
    runsEq P W rFb c 4 c', FrameB (fun r => decide (r = 60065 ∨ r = 60070)) c c' ∧
      c'.nreg 60065 = c.nmem (Sb + c.nmem (FPb + g)) := by
  suffices H : ∃ c' k, Exec P W rFb c c' k ∧ k = 4 ∧
      c'.nreg 60065 = c.nmem (Sb + c.nmem (FPb + g)) by
    obtain ⟨c', k, ex, hk, x⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, x⟩
  exec_block
  all_goals grind

theorem rotBody_exec
    (hJ : RotJ Sb VT M FPb ROTb m₁ c)
    (hi : c.nreg 60063 = t) (ht : t < M) (hSR : Sb + M ≤ ROTb) (hVR : VT + M ≤ ROTb)
    (hFR : FPb + N ≤ ROTb) (hRW : ROTb + M ≤ W)
    (hs : ∀ t, t < M → m₁ (Sb + t) < M) (hG : ∀ d, d < M → m₁ (VT + d) < N)
    (hfp : ∀ t, t < M → m₁ (FPb + m₁ (VT + m₁ (Sb + t))) =
      fpN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t)) (m₁ (VT + m₁ (Sb + t))))
    (hfpl : ∀ t, t < M → fpN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t))
      (m₁ (VT + m₁ (Sb + t))) < M) :
    runs P W rotBody c 24 c', FrameB BR c c' ∧
      c'.nreg 60064 = ROTb + m₁ (Sb + t) ∧
      c'.nreg 60065 = rotN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t)) t := by
  obtain ⟨a7, a50, a60, a61, a62, a1, am⟩ := hJ
  suffices H : ∃ c' k, Exec P W rotBody c c' k ∧ k ≤ 24 ∧
      c'.nreg 60064 = ROTb + m₁ (Sb + t) ∧
      c'.nreg 60065 = rotN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t)) t by
    obtain_c_3
  have mS : ∀ u, u < M → c.nmem (Sb + u) = m₁ (Sb + u) := by grind
  have mV : ∀ d, d < M → c.nmem (VT + d) = m₁ (VT + d) := by grind
  have mF : ∀ v, v < N → c.nmem (FPb + v) = m₁ (FPb + v) := by grind
  have hst := hs t ht
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, p66, p64, p67, p69⟩ := auto rPre_exec (P := P)
  rw [mS t ht] at p64 p67
  rw [mV _ hst] at p67
  have K₁ : agreesOn r c₁ c, r = 60007 ∨ r = 60050 ∨ r = 60060 ∨ r = 60061 ∨ r = 120011 := fun r hr => F₁.1 r (by simp only [decide_eq_false_iff_not]; omega)
  have fb : ∀ d, WordsBounded W d → d.nmem = c.nmem → d.nreg 60007 = Sb → d.nreg 60061 = FPb →
      d.nreg 60067 = m₁ (VT + m₁ (Sb + t)) → d.nreg 60064 = ROTb + m₁ (Sb + t) →
      runsEq P W rFb d 4 d', d'.nreg 60064 = ROTb + m₁ (Sb + t) ∧
        d'.nreg 60065 = m₁ (Sb + fpN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t))
          (m₁ (VT + m₁ (Sb + t)))) := by
    intro d hwd hm h7 h61 h67 h64
    obtain ⟨d', k, ex, hk, F, v⟩ := auto rFb_exec (P := P)
    grind
  unfold rotBody
  by_cases hn : t + 1 < M
  · obtain ⟨c₂, k₂, e₂, hk₂, F₂, x65, x70⟩ := auto rNext_exec (P := P) e₁.wb_right
      (by rwd [K₁, a50])
    rw [F₁.2.2.1, show Sb + t + 1 = Sb + (t + 1) by omega, mS _ hn] at x65 x70
    rw [mV _ (hs (t + 1) hn)] at x70
    have hm₂ := F₂.2.2.1.trans F₁.2.2.1
    have b67 : c₂.nreg 60067 = m₁ (VT + m₁ (Sb + t)) := by grind
    have hrot : rotN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t)) t =
        if m₁ (VT + m₁ (Sb + (t + 1))) = m₁ (VT + m₁ (Sb + t)) then m₁ (Sb + (t + 1)) else
          m₁ (Sb + fpN M (fun d => m₁ (VT + d)) (fun t => m₁ (Sb + t))
            (m₁ (VT + m₁ (Sb + t)))) := by
      unfold rotN; simp only [hn, true_and]
    rcases lt_trichotomy (m₁ (VT + m₁ (Sb + (t + 1)))) (m₁ (VT + m₁ (Sb + t))) with h | h | h
    · obtain ⟨c₃, k₃, e₃, hk₃, v64, v65⟩ := auto fb c₂ e₂.wb_right
      refine ⟨c₃, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; auto .ifLtN_true), by omega, v64, by rwd [v65, hrot, ite_eq_right]⟩
    · refine ⟨c₂, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; auto .ifLtN_false _
        (auto .ifLtN_false _ (.skip e₂.wb_right))), by omega, by grind,
        by grind⟩
    · obtain ⟨c₃, k₃, e₃, hk₃, v64, v65⟩ := auto fb c₂ e₂.wb_right
      refine ⟨c₃, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; auto .ifLtN_false _
        (auto .ifLtN_true)), by omega, v64,
        by rwd [v65, hrot, ite_eq_right]⟩
  · obtain ⟨c₃, k₃, e₃, hk₃, v64, v65⟩ := auto fb c₁ e₁.wb_right F₁.2.2.1
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_false, by omega, v64, ?_⟩
    grind [rotN]

/-- **The rotation**: a scatter over the positions. -/
def rotS : Stmt := scatS 60063 60060 120011 60064 60065 rotBody

theorem rotS_exec
    (hJ : RotJ Sb VT M FPb ROTb c.nmem c)
    (hSR : Sb + M ≤ ROTb) (hVR : VT + M ≤ ROTb)
    (hFR : FPb + N ≤ ROTb) (hRW : ROTb + M ≤ W)
    (hs : ∀ t, t < M → c.nmem (Sb + t) < M) (hG : ∀ d, d < M → c.nmem (VT + d) < N)
    (hfp : ∀ t, t < M → c.nmem (FPb + c.nmem (VT + c.nmem (Sb + t))) =
      fpN M (fun d => c.nmem (VT + d)) (fun t => c.nmem (Sb + t)) (c.nmem (VT + c.nmem (Sb + t))))
    (hfpl : ∀ t, t < M → fpN M (fun d => c.nmem (VT + d)) (fun t => c.nmem (Sb + t))
      (c.nmem (VT + c.nmem (Sb + t))) < M) :
    runs P W rotS c (M * 28 + 3) c', (agreesOn r c' c, BR r = false → r ≠ 60063) ∧
      (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.nmem = scat c.nmem (fun t => ROTb + c.nmem (Sb + t))
        (fun t => rotN M (fun d => c.nmem (VT + d)) (fun t => c.nmem (Sb + t)) t) M ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ RotJ Sb VT M FPb ROTb c.nmem c' := by
  obtain ⟨c', k, ex, hk, r', rr', mm, rm, o, J', -⟩ := auto scatS_exec (P := P)
    (ri := 60063)
    (B := BR) _ _ _ _ _
    (RotJ Sb VT M FPb ROTb c.nmem) ROTb
    (by grind [RotJ]) (fun t => ROTb + c.nmem (Sb + t))
    (fun t => rotN M (fun d => c.nmem (VT + d)) (fun t => c.nmem (Sb + t)) t) _
    (fun i d hi hJd hwd hri => by
      obtain ⟨d', k, ex, hk, F, v1, v2⟩ := rotBody_exec hwd hJd hri hi hSR hVR hFR hRW hs hG hfp hfpl
      exact ⟨d', k, ex, hk, F, v1, v2⟩)
    hw hJ hJ.2.2.1 hJ.2.2.2.2.2.1
  exact ⟨c', k, ex, by nlinarith, r', rr', mm, rm, o, J'⟩
