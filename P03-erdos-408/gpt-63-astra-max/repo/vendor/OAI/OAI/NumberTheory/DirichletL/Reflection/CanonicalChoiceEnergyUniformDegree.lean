module

public import OAI.NumberTheory.DirichletL.Reflection.CanonicalParameters
public import OAI.NumberTheory.DirichletL.Reflection.MemberChoiceTransport
public import OAI.NumberTheory.DirichletL.Reflection.MemberGeometryUniformDegree
public import OAI.NumberTheory.DirichletL.Reflection.DyadCompletionEnergy
public import OAI.NumberTheory.DirichletL.Reflection.DyadBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseTerminalWidths InverseMoment
universe v

variable (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W) (L cstar η : ℝ) (hL : 0≤L) (hcstar : 0<cstar) (hη : 0<η) (hη1 : η≤1)
  (hηc : η≤cstar/100000)
include hlo hWs hW hL hcstar hη hη1 hηc

theorem canonical_member_geometry_uniform_uniform_degree :
    ∃ (degree : ℕ), ∀ {Nlevel : Eis}, ∀
    {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
    [Fintype <| Eis⧸⟮Nlevel^2⟯]
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (_hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (_hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (_hac : ∀ i,IsCoprime (a i) <| c₀ i)
    (B : EisIdeal) (_hB : B≠0),
    ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ i : γ,
      let a := a i
      let c₀ := c₀ i
      let mode := mode i
      let s := s i
      let hc₀ := hc₀ i
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J I F R Q₀ : EisIdeal)
      (_hJ : J≠0) (_hI : I≠0) (_hF : F≠0) (_hR : R≠0),
      rowPowerfulPart J=rowPowerfulPart I → rowMaskPart J (B*F*R)=rowMaskPart I (B*F*R) →
    ∀ (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
      (Z N V M z₀ margin O₀ hhat d QK QP : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 I≤Z^M → 𝒩 F≤Z^V → 𝒩 R≤Z^L →
      0≤O₀ → O₀≤M → Z^O₀≤𝒩 (rowPowerfulPart I) →
      QK/2≤𝒩 (rowResidualPart I <| B*F*R) →
      1≤QK → QK≤2*Z^M → 2≤QP → QP/2≤Z^z₀ →
      CanonicalMargins (N+V) M (normWidth Z R) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
      let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
      let j := fun b : A => completedLocalExponent J F b.val.val
    ∀ (rows : EisIdeals) (tuples : Finset (σ→EisIdeal)) (hne : tuples.Nonempty)
      (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
      (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i)
      (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal))),
      let S := tuplePrimeFamily tuples hne hmax hgood
      let Pset := tuples.image slotTupleProduct
      ∀ (hrows : ∀ K∈rows,Admissible K),
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ P∈Pset,(∏ b,(S P).ideal b)=P) →
      (∀ P∈Pset,Pairwise (Function.onFun IsCoprime (G.sum <| S P).ideal)) →
      (∀ P∈Pset,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (S P) |>.ideal b) →
      (∀ P∈Pset,∀ b,ringChar (Eis⧸(G.sum <| S P).ideal b)≠2) →
    ∃ D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property) <| S P.val).generator Nlevel a c₀ mode,
    ∀ (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ),
      1≤QK → 2≤QP →
      (∀ K∈rows,QK/2≤𝒩 K ∧ 𝒩 K≤QK) →
      (∀ P∈Pset,CubicSieve.Admissible P ∧ QP/2≤𝒩 P ∧ 𝒩 P≤QP) →
      (∀ K∈rows,‖r K‖≤1) → (∀ p∈tuples,‖aw p‖≤1) →
      (∑ K : rows,‖memberTupleRow tuples hmax hgood G K.val (hrows K.val K.property) hne hinj (D K) s hc₀ j W θ (Z^(N-3*hhat)) r aw‖^2)≤
        C*(1+‖θ‖)^degree*Z^(N+V-3*cstar/16-O₀/2) := by
  let Lcap := 4*L+2
  have hLc : 0≤Lcap := by dsimp [Lcap];positivity
  obtain ⟨ε,ρ,κ,δ,π,hε,hρ,hκ,hδ,hδL,hηsmall,hδη,hπ,hbudget,hsmall⟩ :=
    canonical_reflection_parameters Lcap cstar η hLc hcstar hη hη1 hηc
  obtain ⟨degree,hu⟩ := original_member_geometry_uniform_uniform_degree
    ε hε lo hi hlo W hWs hW ρ hρ η hη κ δ (7*Lcap+1) Lcap hκ hδL hLc Lcap 1 hδ
  refine ⟨degree,?_⟩
  intro Nlevel γ _ a c₀ mode _ s hc₀ hNlevel hbase hac B hB
  obtain ⟨C,Z₁,hC,hZ₁,henergy⟩ := hu a c₀ mode s hc₀ hNlevel hbase hac
  obtain ⟨Z₂,hZ₂,hscale⟩ := geometry_source_scale_cap a c₀ mode s
  obtain ⟨Z₃,hZ₃,hwidth⟩ := width_error_threshold B hB 1 1 2 1 η
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη
  obtain ⟨Z₄,hZ₄,hlog⟩ := constant_log_error 16 η (by norm_num) hη
  let Z₀ := max Z₁ <| max Z₂ <| max Z₃ <| max Z₄ <| max 2 𝒩 B
  have hz1 : Z₁≤Z₀ := le_max_left _ _
  have hz2 : Z₂≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _
  have hz3 : Z₃≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  have hz4 : Z₄≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  have hz5 : max 2 𝒩 B≤Z₀ :=
    le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  refine ⟨C,Z₀,hC,hZ₁.trans_le hz1,?_⟩
  intro i
  dsimp only
  intro σ _ _ J I F R Q₀ hJ hI hF hR hpower hmask A
    Z N V M z₀ margin O₀ hhat d QK QP hZ hN hM hMc hVc hzc hhc
    hIn hFn hRn hO hOM hOn hKr hK1 hKc hP2 hPc hinv hmargin hVd hhd hd
  have hZ1 := lt_of_lt_of_le hZ₁ <| hz1.trans hZ
  have hZp := lt_trans zero_lt_one hZ1
  have hZ2 := le_max_left _ _ |>.trans <| hz5.trans hZ
  have hKp := lt_of_lt_of_le zero_lt_one hK1
  have hPp : 0<QP := by linarith
  obtain ⟨hFc,hKcap,hPcap,hXi⟩ := canonical_actual_arithmetic_caps L hL
    J I B F R Q₀ hJ hI hB hF hR hpower hmask A
    Z M V L z₀ N hhat QK QP hZ2 (le_max_right _ _ |>.trans <| hz5.trans hZ) hIn hFn hRn hMc hVc (le_refl _) hzc hN hhc hKc <| by linarith
  let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
  have hXp : 0<Z^(N-3*hhat) := Real.rpow_pos_of_pos hZp _
  have hsc := hscale i G Z (Z^(N-3*hhat)) QK QP Lcap (hz2.trans hZ)
    hXp hKp.le hPp.le hFc hKcap hPcap hXi
  have hw := hwidth Z <| hz3.trans hZ
  have hza : 0≤Real.logb Z (QP/2) := Real.logb_nonneg hZ1 <| by linarith
  have hzac : Real.logb Z (QP/2)≤z₀ := by
    have he := Real.logb_le_logb_of_le hZ1 (by linarith : 0<QP/2) hPc
    rwa [Real.logb_rpow hZp <| ne_of_gt hZ1] at he
  have ht := canonical_reflected_target_positive (N+V) M (normWidth Z R) z₀ margin cstar O₀
    hinv hM (normWidth_nonneg Z hZ1 R hR) (hza.trans hzac) hcstar hmargin hOM
  exact henergy i (σ:=σ) J I F B R Q₀ hJ hI hF hB hR hpower hmask A
    Z (N+V) N V M z₀ margin cstar O₀ (Real.logb Z QK) (Real.logb Z <| QP/2)
    (N-3*hhat) hhat d π 1 1 2 1 (Z^(N-3*hhat)) QK QP Lcap Lcap
    (hz1.trans hZ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hXp hKp hPp
    (by simpa using hIn) (by simpa using hOn) (dyadic_canonical_lower Z QK hZ1 hKp _ hKr)
    (by simpa using hFn) hw.1 hw.2 hinv rfl rfl hVd hhd rfl rfl
    (by rw [Real.logb_rpow hZp <| ne_of_gt hZ1]) hM hO hza hzac hcstar hmargin hd
    hηsmall hδη hπ hKcap (by linarith : QP/2≤Z^Lcap)
    (hlog Z <| hz4.trans hZ) hbudget hXi hKcap hPcap (by linarith : -1≤N+V-3*cstar/16-O₀/2)
    hFc hsc hFc hsmall

theorem canonical_dyadic_geometry_uniform_uniform_degree :
    ∃ (degree : ℕ), ∀ {Nlevel : Eis}, ∀
    {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
    [Fintype <| Eis⧸⟮Nlevel^2⟯]
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (_hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (_hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (_hac : ∀ i,IsCoprime (a i) <| c₀ i)
    (B : EisIdeal) (_hB : B≠0),
    ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F R Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0) (_hR : R≠0),
    ∀ (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
      (Z N V M z₀ margin O₀ hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 R≤Z^L →
      0≤O₀ → O₀≤M → Z^O₀≤𝒩 (rowPowerfulPart J) →
      CanonicalMargins (N+V) M (normWidth Z R) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      rows⊆originalResidualRows parents J (B*F*R) →
      (∀ P∈fixedBadPrimes,P∣B*F*R) →
      let Hrow := Z^M/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J <| B*F*R))
      let Hslot := Z^z₀
      let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
      let jF := fun b : A => completedLocalExponent J F b.val.val
    ∀ (tuples : Finset (σ→EisIdeal))
      (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
      (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i)
      (_hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
      (hrows : ∀ K∈rows,Admissible K),
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ p : tuples,Pairwise <| Function.onFun IsCoprime (G.sum <| memberTupleFamily tuples hmax hgood p).ideal) →
      (∀ p : tuples,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (memberTupleFamily tuples hmax hgood p) |>.ideal b) →
      (∀ p : tuples,∀ b,ringChar (Eis⧸(G.sum <| memberTupleFamily tuples hmax hgood p).ideal b)≠2) →
      (∀ p∈tuples,CubicSieve.Admissible (slotTupleProduct p) ∧ 𝒩 (slotTupleProduct p)≤Hslot) →
    ∃ D : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
      CellCompletion (N:=Nlevel) (a:=a g) (c:=c₀ g) (mode:=mode g) G rows hrows tuples hmax hgood Hrow Hslot i j,
    ∀ (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ),
      (∀ K∈rows,‖r K‖≤1) → (∀ p∈tuples,‖aw p‖≤1) →
      (∑ K : rows,‖∑ p : tuples,
        dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot D (s g) (hc₀ g) jF W θ (Z^(N-3*hhat)) r aw K p‖^2)≤
        (columnDyadicLength Hrow+1:ℝ)*(columnDyadicLength Hslot+1:ℝ)^2*
          (C*(1+‖θ‖)^degree*Z^(N+V-3*cstar/16-O₀/2)) := by
  obtain ⟨degree,hu⟩ := canonical_member_geometry_uniform_uniform_degree lo hi hlo W hWs hW L cstar η hL hcstar hη hη1 hηc
  refine ⟨degree,?_⟩
  intro Nlevel γ _ a c₀ mode _ s hc₀ hNlevel hbase hac B hB
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu a c₀ mode s hc₀ hNlevel hbase hac B hB
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro g σ _ _ J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents hsub hbad
  dsimp only
  intro tuples hmax hgood hinj hrows hGN hGchar hrowcop hpair hPN hPchar hPnorm
  let Hrow := Z^M/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J <| B*F*R))
  let Hslot := Z^z₀
  let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
  let jF := fun b : A => completedLocalExponent J F b.val.val
  have hz := lt_of_lt_of_le hZ₀ hZ
  have hrowNorm :=
    fun K hK => original_residual_norm_bounds parents J (B*F*R) hbad (Z^M) hparents K <| hsub hK
  have htupleNorm : ∀ p∈tuples,1≤𝒩 (slotTupleProduct p) ∧
      𝒩 (slotTupleProduct p)≤Hslot := fun p hp =>
    ⟨QuadraticMainBoundary.norm_one_le <| primaryGenerator_ne_zero_ideal _ (hPnorm p hp).1.2,hPnorm p hp |>.2⟩
  apply physical_dyad_selection_energy G rows hrows tuples hmax hgood Hrow Hslot
    (s g) (hc₀ g) jF W (Z^(N-3*hhat)) (fun θ => C*(1+‖θ‖)^degree*Z^(N+V-3*cstar/16-O₀/2))
    fun θ => by positivity
  intro i j hi hj
  let Rc := divisorDyadicBin rows Hrow i
  let Tc := activeTupleDyad tuples Hslot j
  let hm := fun p hp k => hmax p (activeTupleDyad_subset tuples Hslot j hp) k
  let hg := fun p hp k => hgood p (activeTupleDyad_subset tuples Hslot j hp) k
  have hTc := hj
  have hRi := fun K hK => hrows K <| divisorDyadicBin_subset rows Hrow i hK
  have hti :=
    hinj.mono <| activeTupleDyad_subset tuples Hslot j
  have hKr := divisorDyadicBin_bounds rows Hrow hrowNorm i
  have hPr := activeTupleDyad_bounds tuples Hslot htupleNorm j
  obtain ⟨K,hK⟩ := hi
  obtain ⟨I,hI,heI⟩ := Finset.mem_image.mp <| hsub <| divisorDyadicBin_subset rows Hrow i hK
  obtain ⟨hIp,hpow,hmask⟩ := Finset.mem_filter.mp hI
  have hI0 := hparents I hIp |>.1
  have hIn := hparents I hIp |>.2
  have hKlower : 2*divisorDyadicScale i.val/2≤𝒩 (rowResidualPart I <| B*F*R) := by
    rw [heI]
    convert hKr K hK |>.1 using 1 ; ring
  have hKupper : 2*divisorDyadicScale i.val≤2*Z^M := by
    have hres : 𝒩 (rowResidualPart I <| B*F*R)≤𝒩 I := by
      rw [rowResidualPart_norm I (B*F*R) hI0]
      apply div_le_self <| Nat.cast_nonneg _
      exact one_le_mul_of_one_le_of_one_le
        (QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero I)
        <| QuadraticMainBoundary.norm_one_le <| squarefreeMaskPart_ne_zero (rowSimplePart I) <| B*F*R
    have hs := hKlower.trans <| hres.trans hIn
    linarith
  have hPupper : 2*divisorDyadicScale j.val/2≤Z^z₀ := by
    convert activeTupleDyad_scale_le tuples Hslot htupleNorm j hj using 1 ; dsimp [Hslot] ; ring
  let S := tuplePrimeFamily Tc hTc hm hg
  have hScop : ∀ P∈Tc.image slotTupleProduct,Pairwise (Function.onFun IsCoprime (G.sum <| S P).ideal) := fun P hP => hpair ⟨tupleRepresentative Tc hTc P,activeTupleDyad_subset tuples Hslot j <| tupleRepresentative_mem Tc hTc P⟩
  have hSN : ∀ P∈Tc.image slotTupleProduct,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (S P) |>.ideal b := fun P hP => hPN ⟨tupleRepresentative Tc hTc P,activeTupleDyad_subset tuples Hslot j <| tupleRepresentative_mem Tc hTc P⟩
  obtain ⟨D,hD⟩ := he g J I F R Q₀ hJ hI0 hF hR hpow.symm hmask.symm A
    Z N V M z₀ margin O₀ hhat d (2*divisorDyadicScale i.val) (2*divisorDyadicScale j.val)
    hZ hN hM hMc hVc hzc hhc hIn hFn hRn hO hOM (by rw [hpow];exact hOn) hKlower
    (by linarith [divisorDyadicScale_ge_one i.val]) hKupper
    (by linarith [divisorDyadicScale_ge_one j.val]) hPupper hinv hmargin hVd hhd hd
    Rc Tc hTc hm hg hti hRi hGN hGchar
    (fun K hK => hrowcop K <| divisorDyadicBin_subset rows Hrow i hK)
    (tuplePrimeFamily_product Tc hTc hm hg) hScop hSN <| by
      intro P hP
      exact hPchar ⟨tupleRepresentative Tc hTc P,activeTupleDyad_subset tuples Hslot j <| tupleRepresentative_mem Tc hTc P⟩
  let Dc : CellCompletion (N:=Nlevel) (a:=a g) (c:=c₀ g) (mode:=mode g)
      G rows hrows tuples hmax hgood Hrow Hslot i j := fun K p hp =>
    memberTupleControlled Tc hm hg G K.val (hRi K.val K.property) hTc hti (D K) p hp
  refine ⟨Dc,?_⟩
  intro θ r aw hr haw
  exact hD θ r aw (by linarith [divisorDyadicScale_ge_one i.val])
    (by linarith [divisorDyadicScale_ge_one j.val])
    (fun K hK => by convert hKr K hK using 1 ; ring_nf)
    (by
      intro P hP
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
      refine ⟨hPnorm p (activeTupleDyad_subset tuples Hslot j hp) |>.1,?_⟩
      convert hPr p hp using 1 ; ring_nf)
    (fun K hK => hr K <| divisorDyadicBin_subset rows Hrow i hK)
    fun p hp => haw p <| activeTupleDyad_subset tuples Hslot j hp

theorem canonical_original_choice_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ {Nlevel : Eis}, ∀
    {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
    [Fintype <| Eis⧸⟮Nlevel^2⟯]
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (_hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (_hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (_hac : ∀ i,IsCoprime (a i) <| c₀ i)
    (B : EisIdeal) (_hB : B≠0),
    ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F R Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0) (_hR : R≠0),
    ∀ (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
      (Z N V M z₀ margin O₀ hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 R≤Z^L →
      0≤O₀ → O₀≤M → Z^O₀≤𝒩 (rowPowerfulPart J) →
      CanonicalMargins (N+V) M (normWidth Z R) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      rows⊆originalResidualRows parents J (B*F*R) →
      (∀ P∈fixedBadPrimes,P∣B*F*R) →
      let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
      let jF := fun b : A => completedLocalExponent J F b.val.val
    ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∃ D : ∀ K : rows,∀ p : supportedSlotChoices lists (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily lists hmax hgood p.val).generator Nlevel (a g) (c₀ g) <| mode g,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ), (∀ i P,‖w i P‖≤1) →
      (∑ K : rows,‖∑ p : supportedSlotChoices lists (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
        (∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
          (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
          (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
          (reflectedExponent jF) (slotIndices A (PrimeIndex K.val) σ)
          (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))‖^2)≤
        C*(1+‖θ‖)^degree*Z^(N+V-cstar/8-O₀/2) := by
  obtain ⟨degree,hu⟩ := canonical_dyadic_geometry_uniform_uniform_degree lo hi hlo W hWs hW L cstar η hL hcstar hη hη1 hηc
  refine ⟨degree,?_⟩
  intro Nlevel γ _ a c₀ mode _ s hc₀ hNlevel hbase hac B hB
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu a c₀ mode s hc₀ hNlevel hbase hac B hB
  obtain ⟨Cb,hCb,hbins⟩ := actual_dyad_count_budget L (cstar/32) hL <| by positivity
  refine ⟨Cb*C,Z₀,mul_pos hCb hC,hZ₀,?_⟩
  intro g σ _ _ J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents hsub hbad
  dsimp only
  intro lists H hdis hmax hgood hprime hrows hH hprod hGN hGchar hrowcop hLN hLchar
  let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
  let FF := poolPrimeFamily J (B*F*R) Q₀ |>.ideal
  let tuples := fixedSlotTupleSet lists FF
  let hm := originalTupleMax lists FF hmax
  let hg := originalTupleGood lists FF hgood
  have htuples := fun p hp => mem_fixedSlotTupleSet lists FF p |>.mp hp |>.1
  have hpair : ∀ p : tuples,Pairwise <| Function.onFun IsCoprime (G.sum <| memberTupleFamily tuples hm hg p).ideal := by
    intro p
    apply PrimeFamily.sum_pairwise G _ <| poolPrimeFamily J (B*F*R) Q₀ |>.restrict_pairwise (poolPrimeFamily_pairwise J (B*F*R) Q₀) A
    · intro i j hij
      apply Ideal.isCoprime_of_isMaximal
      intro heq
      change p.val i=p.val j at heq
      exact Finset.disjoint_left.mp (hdis hij) (htuples p.val p.property i)
        <| heq.symm ▸ htuples p.val p.property j
    · intro f i
      apply Ideal.isCoprime_of_isMaximal
      exact mem_fixedSlotTupleSet lists FF p.val |>.mp p.property |>.2 f.val i |>.symm
  have hPN : ∀ p : tuples,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (memberTupleFamily tuples hm hg p) |>.ideal b := by
    intro p b
    cases b with
    | inl f => exact hGN f
    | inr i => exact hLN i _ <| htuples p.val p.property i
  have hPchar : ∀ p : tuples,∀ b,ringChar (Eis⧸(G.sum <| memberTupleFamily tuples hm hg p).ideal b)≠2 := by
    intro p b
    cases b with
    | inl f => exact hGchar f
    | inr i => exact hLchar i _ <| htuples p.val p.property i
  have hPnorm : ∀ p∈tuples,CubicSieve.Admissible (slotTupleProduct p) ∧ 𝒩 (slotTupleProduct p)≤Z^z₀ := by
    intro p hp
    refine ⟨slotTupleProduct_admissible lists hdis hprime ?_ p <| htuples p hp,?_⟩
    · intro i P hPi
      let := hmax i P hPi
      exact (primaryPrime_eq_primaryGenerator P).symm ▸ primaryPrime_ne_zero P (hgood i P hPi)
    · exact slotTupleProduct_norm_bound lists H (fun i P hPi => hprime i P hPi |>.ne_zero) hH p (htuples p hp) |>.2.trans hprod
  let Hrow := Z^M/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J <| B*F*R))
  let Hslot := Z^z₀
  obtain ⟨Dc,hDc⟩ := he g J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d
    hZ hN hM hMc hVc hzc hhc hFn hRn hO hOM hOn hinv hmargin hVd hhd hd
    parents rows hparents hsub hbad tuples hm hg (fixedSlotTupleSet_product_injective lists FF hdis hprime)
    hrows hGN hGchar hrowcop hpair hPN hPchar hPnorm
  let D := fun (K : rows) (p : supportedSlotChoices lists FF K.val) =>
    memberChoiceControlled lists FF hmax hgood G K.val (hrows K.val K.property)
      (dyadicTupleControlled G rows hrows tuples hm hg Hrow Hslot Dc K) p
  refine ⟨D,?_⟩
  intro θ w hw
  have hsource (K : rows) :
      (∑ p : tuples,dyadicPhysicalTerm G rows hrows tuples hm hg Hrow Hslot Dc (s g) (hc₀ g)
        (completedLocalExponent J F ·.val.val) W θ (Z^(N-3*hhat)) (fun _ => 1)
        (fixedTupleCoefficient lists w) K p)=
      ∑ p : supportedSlotChoices lists FF K.val,(∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
        (reflectedExponent (completedLocalExponent J F ·.val.val)) (slotIndices A (PrimeIndex K.val) σ)
        (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) := by
    simpa only [dyadicPhysicalTerm,D,one_mul] using member_source_eq_original_choices lists FF hmax hgood G K.val
      (hrows K.val K.property) (dyadicTupleControlled G rows hrows tuples hm hg Hrow Hslot Dc K)
      (s g) (hc₀ g) (completedLocalExponent J F ·.val.val)
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) 1 w
  have hb := hDc θ (fun _ => 1) (fixedTupleCoefficient lists w) (by simp) fun p hp => fixedTupleCoefficient_norm lists w hw p
  have hid : (∑ K : rows,‖∑ p : tuples,dyadicPhysicalTerm G rows hrows tuples hm hg Hrow Hslot Dc
      (s g) (hc₀ g) (completedLocalExponent J F ·.val.val) W θ (Z^(N-3*hhat))
      (fun _ => 1) (fixedTupleCoefficient lists w) K p‖^2)=
      ∑ K : rows,‖∑ p : supportedSlotChoices lists FF K.val,(∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
        (reflectedExponent (completedLocalExponent J F ·.val.val)) (slotIndices A (PrimeIndex K.val) σ)
        (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))‖^2 := by
    apply Finset.sum_congr rfl
    intro K hK
    exact congrArg (‖·‖^2) <| hsource K
  apply hid.symm.trans_le hb |>.trans
  have hz := lt_of_lt_of_le hZ₀ hZ
  have hzpos := lt_trans zero_lt_one hz
  have hp := QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero J
  have hm' :=
    QuadraticMainBoundary.norm_one_le <| squarefreeMaskPart_ne_zero (rowSimplePart J) <| B*F*R
  have hRpos : 0<Hrow := by dsimp [Hrow];positivity
  have hRcap := div_le_self (Real.rpow_nonneg hzpos.le _) (one_le_mul_of_one_le_of_one_le hp hm') |>.trans
      <| Real.rpow_le_rpow_of_exponent_le hz.le hMc
  have hcount := hbins Z Hrow Hslot hz.le hRpos (Real.rpow_pos_of_pos hzpos _) hRcap <| Real.rpow_le_rpow_of_exponent_le hz.le hzc
  calc
    _ ≤ Cb*C*(1+‖θ‖)^degree*Z^(cstar/32+(N+V-3*cstar/16-O₀/2)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hcount <| by positivity) <| by
      rw [Real.rpow_add hzpos];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith) <| by positivity

end OAI.SevenEighths.InverseReflectedPhase
