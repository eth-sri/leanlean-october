module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Instances

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

structure WritePre (lim : Limits) (μ : ℕ → ℤ) (base m res n D p c0 len : ℕ) (R : List ℕ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  seg : SegN μ res R
  length : R.length = n * n
  lt : ∀ r ∈ R, r < p
  fits : len * p ≤ D
  piece : c0 + len ≤ n
  size : m = D * n
  spaceM : base + m < lim.space
  spaceR : res + n * n < lim.space
  spaceP : 2 * p < lim.space
  apart : Apart base m res (n * n)

open Classical in
private noncomputable def markVal (pos : ℕ → ℕ → ℕ) (W u w i : ℕ) : ℤ :=
  if ∃ u' w', (u' < u ∨ u' = u ∧ w' < w) ∧ w' < W ∧ pos u' w' = i then 1 else 0

private theorem markVal_end {pos : ℕ → ℕ → ℕ} {U W i : ℕ} (q : Prop) [Decidable q]
    (h : q ↔ ∃ u' < U, ∃ w' < W, pos u' w' = i) : markVal pos W U 0 i = if q then 1 else 0 := by
  unfold markVal
  have heq : (∃ u' w', (u' < U ∨ u' = U ∧ w' < 0) ∧ w' < W ∧ pos u' w' = i) ↔ q :=
    ⟨fun ⟨u', w', h1, h2, h3⟩ => h.2 ⟨u', by omega, w', h2, h3⟩,
     fun hq => let ⟨u', h1, w', h2, h3⟩ := h.1 hq; ⟨u', w', Or.inl h1, h2, h3⟩⟩
  by_cases hq : q
  · rw [if_pos hq, if_pos (heq.2 hq)]
  · rw [if_neg hq, if_neg (mt heq.1 hq)]

private theorem clearAndMark {μ : ℕ → ℤ} {base m U W b cu cw t : ℕ} {pos : ℕ → ℕ → ℕ}
    {hiU hiW : Expr} {cell : Stmt} {L : ℤ → ℤ → ℤ → List ℤ} {l0 : List ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hm : base + m < lim.space)
    (hU : (U : ℤ) ≤ lim.word) (hW : (W : ℤ) ≤ lim.word)
    (hcu0 : 0 ≠ cu) (htcu : t ≠ cu) (h0 : frame l0 0 = base) (ht : frame l0 t = m)
    (hinit : ∃ u0 w0 t0, setLocal l0 cu m = L u0 w0 t0)
    (atU : ∀ u w z, frame (L u w z) cu = u) (atW : ∀ u w z, frame (L u w z) cw = w)
    (setU : ∀ u w z x, setLocal (L u w z) cu x = L x w z)
    (setW : ∀ u w z x, setLocal (L u w z) cw x = L u x z)
    (bU : ∀ u w z μ', hiU.Gives lim ⟨frame (L u w z), μ'⟩ U)
    (bW : ∀ u w z μ', hiW.Gives lim ⟨frame (L u w z), μ'⟩ W)
    (hpos : ∀ u < U, ∀ w < W, pos u w < m)
    (hcell : ∀ u < U, ∀ w < W, ∀ z μ', SameOutside μ μ' base m →
      Ends lim P d cell ⟨frame (L u w z), μ'⟩ b fun σ' =>
        ∃ z', σ' = ⟨frame (L u w z'), Function.update μ' (base + pos u w) 1⟩)
    {out : List ℤ} (hout : out.length = m)
    (hget : ∀ i (hi : i < out.length), out[i] = markVal pos W U 0 i) :
    Ends lim P d
      (.for cu (v t) (.store (v 0 +' v cu) (k 0)) ;; .for cu hiU (.for cw hiW cell))
      ⟨frame l0, μ⟩
      (13 * m + 6 + (U * (hiU.cost + (W * (hiW.cost + b + 7) + hiW.cost + 5) + 7) + hiU.cost + 5))
      fun σ' => Seg σ'.mem base out ∧ SameOutside μ σ'.mem base m := by
  refine Ends.next (13 * m + 6) (Ends.pass (x := t) (y := 0) (dst := base) (n := m) (fun _ => 0)
    (fun _ _ => ⟨by change ((0 : ℕ) : ℤ) ≤ lim.word; omega, by simp⟩) ?_ hw (by omega) ht h0 htcu hcu0)
  rw [update_frame_setLocal]; obtain ⟨u0, w0, t0, hL⟩ := hinit; rw [hL]
  have hstart : (∀ i < m, wrote μ base (fun _ => 0) m (base + i) = markVal pos W 0 0 i) ∧
      SameOutside μ (wrote μ base (fun _ => 0) m) base m :=
    ⟨fun i hi => by rw [wrote_done hi]; unfold markVal; rw [if_neg]; rintro ⟨_, _, h, _, _⟩; omega,
     sameOutside_wrote le_rfl⟩
  refine (Ends.for (fun u σ => ∃ w z μ'', σ = ⟨frame (L u w z), μ''⟩ ∧
      (∀ i < m, μ'' (base + i) = markVal pos W u 0 i) ∧ SameOutside μ μ'' base m) U _
    ⟨w0, t0, _, by simp only [update_frame_setLocal, setU, Nat.cast_zero], hstart⟩
    (fun u _ hu _ ⟨w, z, μ'', hσ, hm', hr'⟩ => by
      subst hσ
      refine (Ends.for (fun w σ => ∃ z μ₃, σ = ⟨frame (L u w z), μ₃⟩ ∧
          (∀ i < m, μ₃ (base + i) = markVal pos W u w i) ∧ SameOutside μ μ₃ base m) W b
        ⟨z, μ'', by simp only [update_frame_setLocal, setW, Nat.cast_zero], hm', hr'⟩
        (fun w _ hw' _ ⟨z, μ₃, hσ, hm3, hr3⟩ => by
          subst hσ
          refine (hcell u hu w hw' z μ₃ hr3).mono le_rfl fun _ ⟨z', hσ'⟩ => by
            subst hσ'
            refine ⟨atW _ _ _, z', _, by simp only [update_frame_setLocal, setW, Nat.cast_add, Nat.cast_one]; rfl,
              fun i hi => ?_, hr3.update (b := base + pos u w) ⟨by omega, by have := hpos u hu w hw'; omega⟩ _⟩
            unfold markVal
            by_cases e : i = pos u w
            · rw [e, Function.update_self, if_pos ⟨u, w, Or.inr ⟨rfl, by omega⟩, hw', rfl⟩]
            · rw [Function.update_of_ne (by omega), hm3 i hi]; unfold markVal; congr 1
              refine propext ⟨fun ⟨u', w', h1, h2, h3⟩ => ⟨u', w', by omega, h2, h3⟩,
                fun ⟨u', w', h1, h2, h3⟩ => ⟨u', w', ?_, h2, h3⟩⟩
              rcases h1 with h1 | ⟨rfl, h1⟩
              · exact Or.inl h1
              · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h4 | rfl
                · exact Or.inr ⟨rfl, h4⟩
                · exact absurd h3.symm e)
        (fun _ _ ⟨z, μ₃, hσ, hm3, hr3⟩ => by
          subst hσ; refine ⟨atU _ _ _, W, z, μ₃, by simp only [update_frame_setLocal, setU, Nat.cast_add, Nat.cast_one], fun i hi => ?_, hr3⟩
          rw [hm3 i hi]; unfold markVal; congr 1; exact propext ⟨fun ⟨u', w', h1, h2, h3⟩ => ⟨u', w', by omega, h2, h3⟩, fun ⟨u', w', h1, h2, h3⟩ => ⟨u', w', by omega, h2, h3⟩⟩)
        (fun _ _ _ _ ⟨_, _, hσ, _, _⟩ => hσ ▸ bW _ _ _ _) hW le_rfl).mono le_rfl fun _ h => h)
    (fun _ _ ⟨_, _, μ'', hσ, hm', hr'⟩ => hσ ▸ ⟨fun i hi => by rw [hget i hi]; exact hm' i (hout ▸ hi), hr'⟩)
    (fun _ _ _ _ ⟨_, _, _, hσ, _, _⟩ => hσ ▸ bU _ _ _ _) hU le_rfl).mono (by omega) fun _ h => h

def writeYBody : Stmt :=
  .set 10 (v 3 *' v 2) ;;
  .for 7 (v 10) (.store (v 0 +' v 7) (k 0)) ;;
  .for 7 (v 6) (.for 8 (v 2) (
    .set 9 (M (v 1 +' v 8 *' v 2 +' v 5 +' v 7)) ;;
    .ite (v 9 =' k 0) .skip (.set 9 (v 4 -' v 9)) ;;
    .store (v 0 +' (v 7 *' v 4 +' v 9) *' v 2 +' v 8) (k 1)))

def tWriteY (n D len : ℕ) : ℕ := 13 * (D * n) + len * (40 * n + 14) + 16

theorem writeY_spec {μ : ℕ → ℤ} {y rbc n D p c0 len : ℕ} {RBC : List ℕ}
    (pre : WritePre lim μ y (D * n) rbc n D p c0 len RBC) :
    Ends lim P d writeYBody ⟨frame [y, rbc, n, D, p, c0, len], μ⟩ (tWriteY n D len) fun σ' =>
      Seg σ'.mem y (yList n D p c0 len RBC) ∧ SameOutside μ σ'.mem y (D * n) := by
  light_facts pre
  have hn_w : (n : ℤ) ≤ lim.word := by have := Nat.le_mul_self n; omega
  let pos : ℕ → ℕ → ℕ := fun c b => (c * p + (p - RBC.getD (b * n + c0 + c) 0) % p) * n + b
  have hpos : ∀ c < len, ∀ b < n, pos c b < D * n := fun c hc b hb => by
    have hidx : b * n + c0 + c < n * n := by have := Nat.mul_add_lt_mul hb (show c0 + c < n by omega); omega
    have hr : RBC.getD (b * n + c0 + c) 0 < p := by
      have hl : b * n + c0 + c < RBC.length := pre.length ▸ hidx
      rw [List.getD_eq_getElem _ 0 hl]; exact pre.lt _ (List.getElem_mem hl)
    exact Nat.mul_add_lt_mul ((Nat.mul_add_lt_mul hc (Nat.mod_lt _ (by omega))).trans_le pre.fits) hb
  unfold writeYBody tWriteY
  light_set (D * n : ℕ)
  refine (clearAndMark (pos := pos) (b := 32) (L := fun c b t => [y, rbc, n, D, p, c0, len, c, b, t, (D * n : ℕ)])
    pre.hw pre.spaceM (by omega) hn_w (by decide) (by decide) rfl rfl ⟨(D * n : ℕ), 0, 0, rfl⟩
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hpos
    (fun c hc b hb t μ' hrest => by
      have hidx : b * n + c0 + c < n * n := by have := Nat.mul_add_lt_mul hb (show c0 + c < n by omega); omega
      have hil : b * n + c0 + c < RBC.length := pre.length ▸ hidx
      have hread : μ' (rbc + (b * n + c0 + c)) = (RBC.getD (b * n + c0 + c) 0 : ℕ) := by
        rw [hrest _ (by omega), pre.seg _ (by simpa using hil), List.getElem_map, List.getD_eq_getElem _ 0 hil]
      have hr : RBC.getD (b * n + c0 + c) 0 < p := by rw [List.getD_eq_getElem _ 0 hil]; exact pre.lt _ (List.getElem_mem hil)
      have hlab : (p - RBC.getD (b * n + c0 + c) 0) % p =
          if RBC.getD (b * n + c0 + c) 0 = 0 then 0 else p - RBC.getD (b * n + c0 + c) 0 := by
        split_ifs with h
        · rw [h, Nat.sub_zero, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hp1 : (c * p + (p - RBC.getD (b * n + c0 + c) 0) % p) * n + b < D * n := hpos c hc b hb
      have hrow : c * p + (p - RBC.getD (b * n + c0 + c) 0) % p < D :=
        (Nat.mul_add_lt_mul hc (Nat.mod_lt _ (by omega))).trans_le pre.fits
      have hDn : D ≤ D * n := Nat.le_mul_of_pos_right D (by omega)
      have hposZ : ((c : ℤ) * p + ((p - RBC.getD (b * n + c0 + c) 0) % p : ℕ)) * n + b < D * n := by exact_mod_cast hp1
      have hpos0 : 0 ≤ ((c : ℤ) * p + ((p - RBC.getD (b * n + c0 + c) 0) % p : ℕ)) * n := by positivity
      have haddr : ((rbc : ℤ) + b * n + c0 + c).toNat = rbc + (b * n + c0 + c) := by omega
      dsimp only [pos]
      generalize RBC.getD (b * n + c0 + c) 0 = r at hread hr hlab hposZ hpos0 hrow hp1 ⊢
      have mark : ∀ s : ℕ, (p - r) % p = s →
          Ends lim P d (.store (v 0 +' (v 7 *' v 4 +' v 9) *' v 2 +' v 8) (k 1))
            ⟨frame [y, rbc, n, D, p, c0, len, c, b, s, (D * n : ℕ)], μ'⟩ 13 fun σ' =>
              ∃ t', σ' = ⟨frame [y, rbc, n, D, p, c0, len, c, b, t', (D * n : ℕ)],
                Function.update μ' (y + ((c * p + (p - r) % p) * n + b)) 1⟩ := by
        intro s hs; rw [hs] at hposZ hpos0 hrow hp1 ⊢
        exact Ends.storeTo (y + ((c * p + s) * n + b)) 1 ⟨_, rfl⟩ (by light_side)
      light_set (r : ℕ) using haddr, hread
      refine Ends.next 8 (Ends.iteLast (fun h0 => Ends.skip (mark _ ?_)) fun h0 => Ends.setTo (p - r : ℕ) (mark _ ?_))
      · have h0 : r = 0 := by simpa using h0
        rw [hlab, if_pos h0, h0]
      · have h0 : r ≠ 0 := by simpa using h0
        rw [hlab, if_neg h0])
    (by simp [yList]) fun i hi => by
      have hi' : i < D * n := by simpa [yList] using hi
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi'
      have hp0 : 0 < p := by
        have hl : 0 < RBC.length := by rw [pre.length]; exact Nat.mul_pos hn hn
        have := pre.lt _ (List.getElem_mem hl); omega
      rw [markVal_end (i / n / p < len ∧ i / n % p = (p - RBC.getD (i % n * n + c0 + i / n / p) 0) % p)]
      · simp [yList]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨i / n / p, h1, i % n, Nat.mod_lt _ hn, by dsimp only [pos]; rw [← h2, Nat.mul_comm (i / n / p) p, Nat.div_add_mod, Nat.mul_comm (i / n) n, Nat.div_add_mod]⟩,
         fun ⟨c, hc, b, hb, e⟩ => by
           have hl : (p - RBC.getD (b * n + c0 + c) 0) % p < p := Nat.mod_lt _ hp0
           subst e; dsimp only [pos]
           rw [Nat.mul_add_div_of_lt hb, Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt hl, Nat.mul_add_mod_of_lt hl]
           exact ⟨hc, rfl⟩⟩).mono (by light_time) fun _ h => h

def writeXBody : Stmt :=
  .set 11 (v 2 *' v 3) ;;
  .for 8 (v 11) (.store (v 0 +' v 8) (k 0)) ;;
  .for 8 (v 2) (.for 9 (v 6) (
    .set 10 (M (v 1 +' v 8 *' v 2 +' v 5 +' v 9) +' v 7) ;;
    .ite (v 10 <' v 4) .skip (.set 10 (v 10 -' v 4)) ;;
    .store (v 0 +' v 8 *' v 3 +' v 9 *' v 4 +' v 10) (k 1)))

def tWriteX (n D len : ℕ) : ℕ := 13 * (n * D) + n * (42 * len + 14) + 16

theorem writeX_spec {μ : ℕ → ℤ} {x rac n D p c0 len rho : ℕ} {RAC : List ℕ}
    (pre : WritePre lim μ x (n * D) rac n D p c0 len RAC) (hrho : rho < p) :
    Ends lim P d writeXBody ⟨frame [x, rac, n, D, p, c0, len, rho], μ⟩ (tWriteX n D len) fun σ' =>
      Seg σ'.mem x (xList n D p c0 len rho RAC) ∧ SameOutside μ σ'.mem x (n * D) := by
  light_facts pre
  have hn_w : (n : ℤ) ≤ lim.word := by have := Nat.le_mul_self n; omega
  let pos : ℕ → ℕ → ℕ := fun a c => a * D + (c * p + (RAC.getD (a * n + c0 + c) 0 + rho) % p)
  have hpos : ∀ a < n, ∀ c < len, pos a c < n * D := fun a ha c hc =>
    Nat.mul_add_lt_mul ha ((Nat.mul_add_lt_mul hc (Nat.mod_lt _ (by omega))).trans_le pre.fits)
  unfold writeXBody tWriteX
  light_set (n * D : ℕ)
  refine (clearAndMark (pos := pos) (b := 34) (L := fun a c t => [x, rac, n, D, p, c0, len, rho, a, c, t, (n * D : ℕ)])
    pre.hw pre.spaceM hn_w (by omega) (by decide) (by decide) rfl rfl ⟨(n * D : ℕ), 0, 0, rfl⟩
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) hpos
    (fun a ha c hc t μ' hrest => by
      have hidx : a * n + c0 + c < n * n := by have := Nat.mul_add_lt_mul ha (show c0 + c < n by omega); omega
      have hil : a * n + c0 + c < RAC.length := pre.length ▸ hidx
      have hread : μ' (rac + (a * n + c0 + c)) = (RAC.getD (a * n + c0 + c) 0 : ℕ) := by
        rw [hrest _ (by omega), pre.seg _ (by simpa using hil), List.getElem_map, List.getD_eq_getElem _ 0 hil]
      have hr : RAC.getD (a * n + c0 + c) 0 < p := by rw [List.getD_eq_getElem _ 0 hil]; exact pre.lt _ (List.getElem_mem hil)
      have hlab : (RAC.getD (a * n + c0 + c) 0 + rho) % p =
          if RAC.getD (a * n + c0 + c) 0 + rho < p then RAC.getD (a * n + c0 + c) 0 + rho
          else RAC.getD (a * n + c0 + c) 0 + rho - p := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hp1 : a * D + (c * p + (RAC.getD (a * n + c0 + c) 0 + rho) % p) < n * D := hpos a ha c hc
      have haddr : ((rac : ℤ) + a * n + c0 + c).toNat = rac + (a * n + c0 + c) := by omega
      dsimp only [pos]
      generalize RAC.getD (a * n + c0 + c) 0 = r at hread hr hlab hp1 ⊢
      have mark : ∀ s : ℕ, (r + rho) % p = s →
          Ends lim P d (.store (v 0 +' v 8 *' v 3 +' v 9 *' v 4 +' v 10) (k 1))
            ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, s, (n * D : ℕ)], μ'⟩ 13 fun σ' =>
              ∃ t', σ' = ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, t', (n * D : ℕ)],
                Function.update μ' (x + (a * D + (c * p + (r + rho) % p))) 1⟩ := by
        intro s hs; rw [hs] at hp1 ⊢
        exact Ends.storeTo (x + (a * D + (c * p + s))) 1 ⟨_, rfl⟩ (by light_side)
      light_set (r + rho : ℕ) using haddr, hread
      refine Ends.next 8 (Ends.iteLast (fun h0 => Ends.skip (mark _ ?_)) fun h0 => ?_)
      · have h0 : r + rho < p := by simp at h0; omega
        rw [hlab, if_pos h0]
      · have h0 : ¬ r + rho < p := by simp at h0; omega
        exact Ends.setTo (r + rho - p : ℕ) (mark _ (by rw [hlab, if_neg h0])))
    (by simp [xList]) fun i hi => by
      have hi' : i < n * D := by simpa [xList] using hi
      rw [markVal_end (i % D / p < len ∧ i % D % p = (RAC.getD (i / D * n + c0 + i % D / p) 0 + rho) % p)]
      · simp [xList]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨i / D, Nat.div_lt_of_lt_mul' hi', i % D / p, h1, by dsimp only [pos]; rw [← h2, Nat.mul_comm (i % D / p) p, Nat.div_add_mod, Nat.mul_comm (i / D) D, Nat.div_add_mod]⟩,
         fun ⟨a, _, c, hc, e⟩ => by
           have hl : (RAC.getD (a * n + c0 + c) 0 + rho) % p < p := Nat.mod_lt _ (by omega)
           have hcol : c * p + (RAC.getD (a * n + c0 + c) 0 + rho) % p < D := (Nat.mul_add_lt_mul hc hl).trans_le pre.fits
           subst e; dsimp only [pos]
           rw [Nat.mul_add_div_of_lt hcol, Nat.mul_add_mod_of_lt hcol, Nat.mul_add_div_of_lt hl, Nat.mul_add_mod_of_lt hl]
           exact ⟨hc, rfl⟩⟩).mono (by light_time) fun _ h => h

end Light.Sec3
