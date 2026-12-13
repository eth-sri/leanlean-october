module

public import ImprovedExponents.PrunedProgram.Shared.Stage
public import ImprovedExponents.PrunedProgram.Pre.Preprocessing
public import ImprovedExponents.PrunedProgram.Query.Query
public import ImprovedExponents.PrunedProgram.Wrapper.Offline
public import ImprovedExponents.Pipeline.ThinClaim
public import ImprovedExponents.Pipeline.RegimeRS

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 Light.Sec4

def procsP (G : RatParams) : List Stmt :=
  [Sec2.encodePBody Sec2.pEncStep Proc.encodeP, Sec2.encodeBandsPBody, Sec2.sharedPBody,
    preCorePBody, pre31PBody G, offline32PBody, allBody Proc.testRS Proc.offline32P]

def programP (G : RatParams) (r s : ℕ) : Program := programRS G r s ++ procsP G

theorem programP_at (G : RatParams) (r s n : ℕ) {body : Stmt} (hn : 77 ≤ n := by norm_num)
    (h : (procsP G)[n - 77]? = some body := by rfl) : (programP G r s)[n]? = some body := by
  rw [programP, List.getElem?_append_right (by exact hn)]; exact h

def offline32PRoutine (G : RatParams) (r s : ℕ) : OfflineRoutine where
  Ok N D := G.m₀ ≤ logFour D → Hyp30 (parOf G N D) (switchOf31 G D)
  proc := Proc.offline32P
  body := offline32PBody
  aux P := ∃ Q, P = programP G r s ++ Q
  aux_append _ Q := fun ⟨R, h⟩ => ⟨R ++ Q, by rw [h, List.append_assoc]⟩
  time := tOffline32P cShared30 G
  time_mono N D _ _ hw := by unfold tOffline32P; have := Nat.mul_le_mul_right (tQuery31 G D + 30) hw; omega
  need := offline32Need G
  need_poly := offline32Need_poly G
  meets := by
    rintro lim _ d x μ fr ⟨Q, rfl⟩ _ hpre hfit ok
    have hlow : ∀ {n body}, (program31 G)[n]? = some body → (programP G r s)[n]? = some body :=
      fun h => by rw [programP, programRS, List.append_assoc]; exact getElem?_append_of_eq_some h _
    have hb58 : programP G r s = base58 ++ (procs31 G ++ [powLtBody, testRSBody r s, .skip] ++ procsP G) := by
      simp only [programP, programRS, program31, List.append_assoc]
    have hp5 : programP G r s = Sec2.program5 ++ ([.skip, Sec2.thinBruteBody, .skip] ++ List.replicate 11 .skip ++
        procs40 ++ [.skip, queryAtBody, .skip, .skip] ++ procs31 G ++ [powLtBody, testRSBody r s, .skip] ++ procsP G) := by
      simp only [programP, programRS, program31, base58, Sec2.programThin, List.append_assoc]
    have hsh : ∀ std : Std lim, Sec2.SharedSpecP lim (programP G r s) cShared30 := fun std =>
      Sec2.sharedP_entry std (programP_at G r s Proc.sharedP) (programP_at G r s Proc.encodeBandsP)
        (by rw [hp5]; exact Sec2.at_prefix rfl _) (by rw [hp5]; exact Sec2.at_prefix rfl _)
        (programP_at G r s Proc.encodeP) (c := Sec2.cShared5)
        (by rw [hp5]; exact Sec2.sharedCallees_of_prefix _ lim std)
        (by norm_num [Sec2.cShared5, Sec2.cBandArray, Sec2.cEncP]) le_rfl
    have hpre31 : PreSpec31P lim (programP G r s) cShared30 G := by
      intro N D₀ aX aY fr' X Y U μ' hin
      have std := hin.lim.std
      have hcopy := copy_ok (hlow (program31_at G Proc.copy)) std
      have hfill := fill_ok (hlow (program31_at G Proc.fill)) std
      exact pre31P_meets G (programP_at G r s Proc.pre31P)
        (log4_meets (hlow (program31_at G Proc.log4)) std)
        (ceilMul_meets G.hb (hlow (program31_at G Proc.levels31)))
        (ceilMul_meets G.hq (hlow (program31_at G Proc.switch31)))
        (padX_meets (hlow (program31_at G Proc.padX)) hcopy hfill std) hcopy hfill
        (preCoreP_of_base58 hb58 (programP_at G r s Proc.preCoreP) (hsh std)) N D₀ aX aY fr' X Y U μ' hin
    have hq31 : QuerySpec31P lim (programP G r s) G := fun N D₀ aX aY fr' X Y U μ' I J hin =>
      query31P_meets G (hlow (program31_at G Proc.query31)) (queryAtP_of_base58 hb58)
        (ipAt_meets (hlow (program31_at G Proc.ipAt)) hin.lim.std) N D₀ aX aY fr' X Y U μ' I J hin
    have hoff := offline32P_meets (programP_at G r s Proc.offline32P) hpre31 hq31
    have hU0 : (0 : ℤ) ≤ (x.U : ℤ) := by positivity
    have hdepth : d + (G.a * (4 * x.D) + 12) ≤ lim.depth := ok.depth
    have hL : G.L (logFour x.D) ≤ G.a * (4 * x.D) :=
      (ratParams_L_le_mul G _).trans (Nat.mul_le_mul_left _ (logFour_le_four_mul hpre.D_pos))
    have spec := hoff x.N x.D x.x x.y x.wi x.wj x.out fr (thinMX x) (thinMY x) (x.U : ℤ) (x.U : ℤ) μ x.WI x.WJ
      ⟨hpre.D_pos, hpre.N_pos, lim31_of_need hpre.D_pos hfit ok,
        fun _ _ => hpre.leX.abs_getD_le hU0 _, fun _ _ => hpre.leY.abs_getD_le hU0 _, hpre.belowX, hpre.belowY⟩
      ⟨matAt_thinMX hpre, matAt_thinMY hpre, hpre.segWI, hpre.segWJ, by rw [hpre.lenWI, hpre.lenWJ],
        hpre.ltWI, hpre.ltWJ, by rw [hpre.lenWI]; exact hpre.belowWI, by rw [hpre.lenWI]; exact hpre.belowWJ,
        by rw [hpre.lenWI]; exact hpre.belowOut, by rw [hpre.lenWI]; exact hpre.apartX,
        by rw [hpre.lenWI]; exact hpre.apartY, by rw [hpre.lenWI]; exact hpre.apartWI,
        by rw [hpre.lenWI]; exact hpre.apartWJ⟩
    rw [hpre.lenWI, map_entryN_thin hpre] at spec
    exact ((spec _ (by omega)).append Q).mono le_rfl fun _ _ h => ⟨h.1, fun a ha => h.2 a ha.1 ha.2⟩

theorem offline32PRoutine_programP (G : RatParams) (r s : ℕ) :
    (programP G r s)[Proc.offline32P]? = some offline32PBody ∧
      (offline32PRoutine G r s).aux (programP G r s) ∧
      (programP G r s)[Proc.allP]? = some (allBody Proc.testRS Proc.offline32P) :=
  ⟨programP_at G r s Proc.offline32P, ⟨[], (List.append_nil _).symm⟩, programP_at G r s Proc.allP⟩

end ImprovedExponents
