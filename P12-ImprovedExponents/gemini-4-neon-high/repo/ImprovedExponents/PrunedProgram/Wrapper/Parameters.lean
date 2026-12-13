module

public import ImprovedExponents.PrunedProgram.Wrapper.Times

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents

abbrev Built31P (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (fr : ℕ) (μ : ℕ → ℤ) : Prop :=
  DSReadyP (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
    (paddedYAt N D₀ fr) (blockAt N D₀ fr) (padInnerCols (D (logFour D₀)) X)
    (padInnerRows (D (logFour D₀)) Y) μ

structure Ready31P (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  small : logFour D₀ < G.m₀ → μ fr = 0
  large : G.m₀ ≤ logFour D₀ → μ fr = 1 ∧ μ (fr + 1) = blockAt N D₀ fr ∧ Built31P G X Y fr μ

def QuerySpec31P (lim : Limits) (P : Program) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N), Input31 lim G X Y aX aY fr U → Ready31P G X Y aX aY fr μ →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
        (tQuery31 G D₀) fun r μ' =>
      r = (X * Y) I J ∧ Ready31P G X Y aX aY fr μ' ∧
          SameOutside μ μ' (fr + 3) (structEnd G N D₀ fr - (fr + 3))

theorem query31P_meets {lim : Limits} {P : Program} (G : RatParams)
    (hP : P[Proc.query31]? = some query31Body) (hq : QueryAtSpecP lim P) (hip : IpAtSpec lim P) :
    QuerySpec31P lim P G := by
  intro N D₀ aX aY fr X Y U μ I J hin hR d hd
  have hlim := hin.lim; have bX := hin.belowX; have bY := hin.belowY
  have hw := hlim.std.space_le; have h100 := hlim.std.const_le; have hU0 := hin.zero_le_U
  have hfr3 := add_three_le_structEnd G N D₀ fr; have hsp := hlim.space
  refine ⟨query31Body, hP, ?_⟩
  unfold query31Body
  refine Ends.iteLast (fun hflag => ?_) (fun hflag => ?_) (hT := by simp [tQuery31])
  · have hlarge : G.m₀ ≤ logFour D₀ := by
      by_contra hc; have := hR.small (by omega); have : μ fr = 1 := (by simpa using hflag); omega
    obtain ⟨hfl, hbase, hDS⟩ := hR.large hlarge
    have haddr : ((fr : ℤ) + 1).toNat = fr + 1 := by omega
    refine Ends.callTo (hq (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
      (paddedYAt N D₀ fr) (blockAt N D₀ fr) _ _ U μ I J (G.t_le _) (hlim.large hlarge)
      (abs_padInnerCols_le hin.absX hU0) (abs_padInnerRows_le hin.absY hU0) hDS _ (by omega)) ?_
      (by light_side [haddr, hbase])
      (hT := by simp [tQuery31, ite_eq_right (not_lt.mpr hlarge), parOf]; omega)
    rintro r μ' ⟨hr, hDS', hout⟩
    have hscratch := G.scratch_in_block N D₀ fr; have hb0 := add_three_le_blockAt N D₀ fr
    have htop := structEnd_large hlarge N fr
    have hkept : ∀ a < blockAt N D₀ fr, μ' a = μ a := fun a ha => hout a (by omega)
    exact ⟨hr.trans (congrFun (congrFun (Corollary26.padding (D (logFour D₀)) (le_D_logFour D₀) X Y) I) J),
      ⟨hR.matX.congr_below hkept (by omega), hR.matY.congr_below hkept (by omega),
        fun hm' => absurd hlarge (by omega),
        fun _ => ⟨(hkept _ (by omega)).trans hfl, (hkept _ (by omega)).trans hbase, hDS'⟩⟩,
      fun a ha => hout a (by omega)⟩
  · have hsmall : logFour D₀ < G.m₀ := by
      by_contra hc; exact hflag (by simpa using (hR.large (by omega)).1)
    exact Ends.callTo (hip N D₀ aX aY X Y U μ I J hin.one_le_D hR.matX hR.matY hin.absX hin.absY
      (by omega) (by omega) hlim.ip _ (by omega))
      (fun _ _ ⟨hr, h⟩ => by subst h; exact ⟨hr, hR, .refl⟩)
      (hT := by simp [tQuery31, ite_eq_left hsmall]; omega)

open Pre31 in
def pre31PBody (G : RatParams) : Stmt :=
  .call Proc.log4 [v Dim, v Free +' k 2] Log ;;
  .ite (v Log <' k G.m₀) (.store (v Free) (k 0))
    (prePad31 ;;
     .call Proc.preCoreP [v Levels, v Log, v Switch, v Size, v Padded, v PadX, v PadY, v Block] Res ;;
     .store (v Free +' k 1) (v Block) ;; .store (v Free) (k 1))

def PreSpec31P (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ), Input31 lim G X Y aX aY fr U → MatAt μ aX X → MatAt μ aY Y →
    ∀ d, d + (G.L (logFour D₀) + 7) ≤ lim.depth → Meets lim P Proc.pre31P d [N, D₀, aX, aY, fr] μ
        (tPre31P c G N D₀) fun _ μ' =>
      Ready31P G X Y aX aY fr μ' ∧ SameOutside μ μ' fr (structEnd G N D₀ fr - fr)

end Light.Sec4
