module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Sizes
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.NeedPolynomial
public import ThreeSumApsp.Programs.Sec3.Theorem17.TimeBound.Total

@[expose] public section

namespace ImprovedExponents.ParamRoutines

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3

noncomputable def paramDRat (a b n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((a : ℝ) / b)⌋₊
noncomputable def paramGRat (c d D : ℕ) : ℕ := ⌈(D : ℝ) ^ ((c : ℝ) / d)⌉₊
noncomputable def paramGRatOf (a b c d n : ℕ) : ℕ := paramGRat c d (paramDRat a b n)
def paramDRatNat (a b n : ℕ) : ℕ := rootFloor b (n ^ a)
def paramGRatNat (c d D : ℕ) : ℕ := rootCeil d (D ^ c)

theorem paramDRatNat_eq {b : ℕ} (hb : b ≠ 0) (a n : ℕ) : paramDRatNat a b n = paramDRat a b n := by
  rw [paramDRatNat, paramDRat, ← floor_rpow_inv hb, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul n.cast_nonneg, div_eq_mul_inv]

theorem paramGRatNat_eq {d : ℕ} (hd : d ≠ 0) (c : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    paramGRatNat c d D = paramGRat c d D := by
  rw [paramGRatNat, paramGRat, ← ceil_rpow_inv hd (Nat.one_le_pow _ _ hD), Nat.cast_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul D.cast_nonneg, div_eq_mul_inv]

theorem one_le_paramDRatNat {b : ℕ} (hb : b ≠ 0) (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ paramDRatNat a b n := le_rootFloor hb (by simpa using Nat.one_le_pow a n hn)

theorem one_le_paramDRat {b : ℕ} (hb : b ≠ 0) (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ paramDRat a b n := paramDRatNat_eq hb a n ▸ one_le_paramDRatNat hb a hn

def powThen (e : ℕ) (s : Stmt) : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;;
  .while (v 1 <' k e) (.set 2 (v 2 *' v 0) ;; .set 1 (v 1 +' k 1)) ;; s

theorem powThen_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x e B T : ℕ}
    {s : Stmt} {Q : State → Prop} (hB : ∀ i ≤ e, x ^ i ≤ B)
    (hword : ((B + e + 1 : ℕ) : ℤ) ≤ lim.word) (hT : 12 * e + 8 ≤ T)
    (h : Ends lim P d s ⟨frame [x, e, (x ^ e : ℕ)], μ⟩ (T - (12 * e + 8)) Q) :
    Ends lim P d (powThen e s) ⟨frame [(x : ℤ)], μ⟩ T Q := by
  push_cast at hword; have hB0 : (0 : ℤ) ≤ B := Int.natCast_nonneg _
  unfold powThen; light_set (0 : ℕ); light_set (1 : ℕ)
  refine Ends.next (12 * e + 4) (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (x ^ i : ℕ)], μ⟩)
    e (by simp) ?_ ?_ (by simp; omega)) (by simp; omega)
  · rintro i _ hi rfl
    have hle : ((x ^ (i + 1) : ℕ) : ℤ) ≤ B := by exact_mod_cast hB (i + 1) hi
    have hmul : ((x ^ i : ℕ) : ℤ) * x = ((x ^ (i + 1) : ℕ) : ℤ) := by push_cast; ring
    have hmul0 : (0 : ℤ) ≤ ((x ^ (i + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
    generalize ((x ^ (i + 1) : ℕ) : ℤ) = q' at hle hmul hmul0
    generalize ((x ^ i : ℕ) : ℤ) = q at hmul
    exact ⟨by light_side, by light_side, by light_side [hmul], by simp [update_frame_setLocal, hmul]⟩
  · rintro _ rfl; exact ⟨by light_side, by light_side, h.mono (by simp; omega) fun _ hQ => hQ⟩

def dRatBody (a b pRoot : ℕ) : Stmt := powThen a (.call pRoot [k b, v 2 +' k 1] 1 ;; .set 0 (v 1 -' k 1))
def tDRat (a b n : ℕ) : ℕ := (paramDRatNat a b n + 1) * (16 * b + 27) + 12 * a + 18
def wDRat (a b n : ℕ) : ℕ := (n ^ a + 1) * (paramDRatNat a b n + 1) + a + b + 1
def gRatBody (c d pRoot : ℕ) : Stmt := powThen c (.call pRoot [k d, v 2] 0)
def tGRat (c d D : ℕ) : ℕ := paramGRatNat c d D * (16 * d + 27) + 12 * c + 12
def wGRat (c d D : ℕ) : ℕ := D ^ c * paramGRatNat c d D + c + d + 1
def ratProcs (a b c d o : ℕ) : Program := [powLtBody, rootCeilBody o, dRatBody a b (o + 1), gRatBody c d (o + 1)]

structure ParamPack (D g : ℕ → ℕ) where
  procs : ℕ → Program
  iD : ℕ
  iG : ℕ
  Dfun : ℕ → ℕ
  Gfun : ℕ → ℕ
  tD : ℕ → ℕ
  tG : ℕ → ℕ
  wD : ℕ → ℕ
  wG : ℕ → ℕ
  procD : ∀ Q R : Program, ParamProc (Q ++ procs Q.length ++ R) (Q.length + iD) Dfun tD wD
  procG : ∀ Q R : Program, ParamProc (Q ++ procs Q.length ++ R) (Q.length + iG) Gfun tG wG
  D_pos : ∀ n, 1 ≤ n → 1 ≤ Dfun n
  polyD : PolyBounded fun n _ => Dfun n
  polyG : PolyBounded fun n _ => Gfun (Dfun n)
  polyWD : PolyBounded fun n _ => wD n
  polyWG : PolyBounded fun n _ => wG (Dfun n)
  D_eq : ∀ n, Dfun n = D n
  G_eq : ∀ n, 1 ≤ n → Gfun (D n) = g n
  stepsD : StepsMon (fun θ => tD θ.n) 2 2 0
  stepsG : StepsMon (fun θ => tG θ.D) 2 2 0

def paramPackRat (a b c d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) (hab : a ≤ 2 * b) (hcd : c ≤ 3 * d) :
    ParamPack (paramDRat a b) (paramGRatOf a b c d) := by
  have hb0 : b ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hget : ∀ (Q R : Program) {i : ℕ} {body : Stmt}, (ratProcs a b c d Q.length)[i]? = some body →
      (Q ++ ratProcs a b c d Q.length ++ R)[Q.length + i]? = some body := fun Q R {_ _} h => by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_append_of_eq_some h R
  have hpD : PolyBounded fun n _ => paramDRatNat a b n :=
    (by growth_poly [] : PolyBounded fun n _ => n ^ a).of_le fun _ _ => Nat.findGreatest_le _
  have hpG : PolyBounded fun n _ => paramGRatNat c d (paramDRatNat a b n) :=
    (by growth_poly [hpD] : PolyBounded fun n _ => paramDRatNat a b n ^ c + 1).of_le fun _ _ =>
      Nat.succ_le_succ (Nat.findGreatest_le _)
  refine {
    procs := ratProcs a b c d, iD := 2, iG := 3
    Dfun := paramDRatNat a b, Gfun := paramGRatNat c d
    tD := tDRat a b, tG := tGRat c d, wD := wDRat a b, wG := wGRat c d
    D_pos := fun _ hn => one_le_paramDRatNat hb0 a hn
    polyD := hpD, polyG := hpG
    polyWD := by unfold wDRat; growth_poly [hpD]
    polyWG := by unfold wGRat; growth_poly [hpD, hpG]
    D_eq := paramDRatNat_eq hb0 a
    G_eq := fun _ hn => paramGRatNat_eq hd0 c (one_le_paramDRat hb0 a hn)
    procD := fun Q R lim dep n μ _ _ hword hdep => Meets.of_body (hget Q R (i := 2) rfl) ?_
    procG := fun Q R lim dep D μ hD _ hword hdep => Meets.of_body (hget Q R (i := 3) rfl) ?_
    stepsD := ?_
    stepsG := ?_ }
  · have hroot : rootCeil b (n ^ a + 1) = paramDRatNat a b n + 1 := rootCeil_succ hb0 _
    have hpows : ∀ i ≤ a, n ^ i ≤ n ^ a + 1 := fun i hi => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases i with _ | i <;> simp
      · exact (Nat.pow_le_pow_right hn hi).trans (Nat.le_succ _)
    have hmul : n ^ a + 1 ≤ (n ^ a + 1) * (paramDRatNat a b n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hmul' : paramDRatNat a b n + 1 ≤ (n ^ a + 1) * (paramDRatNat a b n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    unfold wDRat at hword; unfold dRatBody tDRat
    generalize hD : paramDRatNat a b n = D at hroot hmul hmul' hword
    generalize hN : n ^ a = N at hroot hmul hmul' hword hpows
    have hfits : (((N + 1) * (D + 1) + b + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    generalize hM : (N + 1) * (D + 1) = M at hmul hmul' hword hfits
    refine powThen_ends (B := N + 1) hpows (le_trans (by exact_mod_cast (by omega)) hword) (by omega) ?_
    rw [hN]
    have hN1 : ((N + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    have hb1 : ((b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    push_cast at hN1
    refine Ends.callToThen (rootCeil_meets (e := b) (t := N + 1) (hget Q R (i := 1) rfl) (hget Q R (i := 0) rfl)
      hb0 (by omega) (by rw [hroot, hM]; exact hfits) (by omega)) ?_ (hT := by simp [tRootCeil, hroot]; omega)
    rintro _ μ' ⟨rfl, hμ⟩; rw [hroot, hμ]
    have hD1 : ((D + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    push_cast at hD1
    exact Ends.setTo D (by simp) (he := by light_side) (hT := by simp [tRootCeil, hroot]; omega)
  · have hpos : 1 ≤ paramGRatNat c d D := Nat.succ_le_succ (Nat.zero_le _)
    have hmul : D ^ c ≤ D ^ c * paramGRatNat c d D := Nat.le_mul_of_pos_right _ hpos
    have hN0 : 1 ≤ D ^ c := Nat.one_le_pow _ _ hD
    have hpows : ∀ i ≤ c, D ^ i ≤ D ^ c := fun i hi => Nat.pow_le_pow_right hD hi
    unfold wGRat at hword; unfold gRatBody tGRat; unfold paramGRatNat at hpos hmul hword ⊢
    generalize hN : D ^ c = N at hpos hmul hword hpows hN0
    have hfits : ((N * rootCeil d N + d + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    generalize hG : rootCeil d N = G at hpos hmul hword hfits
    generalize hM : N * G = M at hmul hword hfits
    refine powThen_ends (B := N) hpows (le_trans (by exact_mod_cast (by omega)) hword) (by omega) ?_
    rw [hN]
    have hN1 : ((N : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    have hd1 : ((d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
    exact Ends.callTo (rootCeil_meets (e := d) (t := N) (hget Q R (i := 1) rfl) (hget Q R (i := 0) rfl)
      hd0 hN0 (by rw [hG, hM]; exact hfits) (by omega)) (fun r μ' h => by simpa [hG] using h)
      (hT := by simp [tRootCeil, hG]; omega)
  · have hD : StepsMon (fun θ => paramDRatNat a b θ.n) 2 0 0 :=
      ((steps_n.pow 2).mono fun i => by fin_cases i <;> simp).of_le fun θ hθ =>
        (Nat.pow_le_pow_iff_left hb0).1 ((rootFloor_pow_le hb0 _).trans
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right hθ.one_le_n_nat hab))
    unfold tDRat
    have htd : StepsMon (fun θ => tDRat a b θ.n) 2 0 0 := by
      unfold tDRat; apply Scale.SoftO.mono; · growth_rules [hD]
      · intro i; fin_cases i <;> simp
    exact htd.mono (by decide)
  · have hG : StepsMon (fun θ => paramGRatNat c d θ.D) 2 2 0 :=
      (by growth [steps_n, steps_D] : StepsMon (fun θ => θ.n ^ 2 * θ.D) 2 2 0).of_le fun θ hθ =>
        (rootCeil_le (g := θ.D ^ 3) hd0 (Nat.one_le_pow _ _ hθ.one_le_D_nat)
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right hθ.one_le_D_nat hcd)).trans (by
            rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hθ.hDn 2))
    unfold tGRat; growth [hG]

end ImprovedExponents.ParamRoutines
