module

public import OAI.NumberTheory.DirichletL.Reflection.LowMemberBudget
public import OAI.NumberTheory.DirichletL.Reflection.LowCaps
public import OAI.NumberTheory.DirichletL.Reflection.CompletedCanonicalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseTerminalWidths InverseMoment
universe v
variable {Nlevel : Eis}

variable {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
  [Fintype <| Eis⧸⟮Nlevel^2⟯]

theorem original_low_member_geometry_uniform
    (ε : ℝ) (hε : 0<ε) (lo hi : ℝ) (hlo : 0<lo)
    (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (hac : ∀ i,IsCoprime (a i) <| c₀ i) (ρ : ℝ) (hρ : 0<ρ) (η : ℝ) (hηpos : 0<η)
    (κ δ Lscale Lpool : ℝ) (hκ : 0<κ) (hδL : 0≤δ+Lscale) (hLpool : 0≤Lpool)
    (Lcap saving : ℝ) (hδ : 0<δ) :
    ∃ (degree : ℕ) (C Z₀ : ℝ), 0<C ∧ 1<Z₀ ∧
    ∀ i : γ,
      let a := a i
      let c₀ := c₀ i
      let mode := mode i
      let s := s i
      let hc₀ := hc₀ i
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ], ∀ (J I F Q Q₀ : EisIdeal) (_hJ : J≠0) (_hI : I≠0) (_hQ : Q≠0),
      rowPowerfulPart J=rowPowerfulPart I → rowMaskPart J Q=rowMaskPart I Q →
    ∀ (A : Finset <| FreeReflection.pool J Q Q₀)
      (Z O₀ H za Nstar d ell0 shift π Ck CO CH X QK QP Lrow Lslot : ℝ),
      Z₀≤Z → 0<Ck → 0<CO → 0<CH → 0<X → 0<QK → 0<QP →
      𝒩 I≤Ck*Z^(5/6-2*d) →
      Z^O₀/CO≤𝒩 (rowPowerfulPart I) →
      Z^H/CH≤𝒩 (rowResidualPart I Q) →
      Real.log (CH*Ck*CO)/Real.log Z≤η →
      normWidth Z (rowPowerfulPart I)≤O₀+η → normWidth Z Q≤η →
      0≤d → d≤1/6 → ell0≤1/6-d+η → 0≤O₀ → za≤ell0+η → |shift|≤η →
      Nstar=1+ell0+shift → H=Real.logb Z QK → za=Real.logb Z (QP/2) → Nstar=Real.logb Z X →
      0≤δ → δ≤η → QK≤Z^Lrow → QP/2≤Z^Lslot →
      Real.logb Z 16≤η → ε*(Lrow+Lslot+2*(δ+Lscale+η))+η/2≤π →
      X⁻¹≤Z^Lcap → QK≤Z^Lcap → QP≤Z^Lcap → -saving≤5/6-2*d+200*η+π+κ+ρ*Lpool-O₀/2 →
      let G := poolPrimeFamily J Q Q₀ |>.restrict A
      let j := fun b : A => completedLocalExponent J F b.val.val
      𝒩 (∏ b,G.ideal b)≤Z^Lcap →
      (familyRawScale G s X QK QP)⁻¹≤Z^Lscale →
      𝒩 (∏ b,G.ideal b)≤Z^Lpool →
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
      (∑ K : rows,‖memberTupleRow tuples hmax hgood G K.val (hrows K.val K.property) hne hinj (D K) s hc₀ j W θ X r aw‖^2)≤
        C*(1+‖θ‖)^degree*Z^(5/6-2*d+200*η+π+κ+ρ*Lpool-O₀/2) := by
  have hb (i : γ) := original_low_member_tuple_full_budget (Nlevel:=Nlevel)
    ε hε lo hi hlo W hWs hW (s i) (hc₀ i) (hNlevel i) (hbase i) (hac i)
    ρ hρ η hηpos κ δ Lscale Lpool hκ hδL hLpool Lcap saving hδ
  choose degree C Z₀ hC hZ₀ henergy using hb
  let degreeAll := ∑ i,degree i
  let CAll := (∑ i,C i)+1
  let ZAll := (∑ i,|Z₀ i|)+2
  have hn (i : γ) : degree i≤degreeAll := Finset.single_le_sum (fun j _ => Nat.zero_le _) <| Finset.mem_univ i
  have hc (i : γ) : C i≤CAll := by
    have hh : C i≤∑ j,C j := Finset.single_le_sum (fun j _ => hC j |>.le) <| Finset.mem_univ i
    dsimp only [CAll]
    linarith
  have hz (i : γ) : Z₀ i≤ZAll := by
    have hh : |Z₀ i|≤∑ j,|Z₀ j| := Finset.single_le_sum (fun j _ => abs_nonneg <| Z₀ j) <| Finset.mem_univ i
    have hh' := le_abs_self <| Z₀ i
    dsimp only [ZAll]
    linarith
  have hCA : 0<CAll := by
    have hh : 0≤∑ i,C i := Finset.sum_nonneg fun i _ => hC i |>.le
    dsimp only [CAll]
    linarith
  have hZA : 1<ZAll := by
    have hh : 0≤∑ i,|Z₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp only [ZAll]
    linarith
  refine ⟨degreeAll,CAll,ZAll,hCA,hZA,?_⟩
  intro i
  dsimp only
  intro σ _ _ J I F Q Q₀ hJ hI hQ hpower hmask A
    Z O₀ H za Nstar d ell0 shift π Ck CO CH X QK QP Lrow Lslot
    hZ hCk hCO hCH hX hQK hQP hk hpow hrow hlogH hPowUpper hQwidth hd hd1 hell0 hO hzcap hshift
    hNs heH heza heN hδ0 hδη hrowcap hslotcap hconst hbudget hXi hKcap hPcap hexp
    hFcap hscap hpool rows tuples hne hmax hgood hinj hrows hGN hGchar hrowcop hprod hScop hSN hSchar
  obtain ⟨D,hD⟩ := henergy i J I F Q Q₀ hJ hI hQ hpower hmask A
    Z O₀ H za Nstar d ell0 shift π Ck CO CH X QK QP Lrow Lslot
    (hz i |>.trans hZ) hCk hCO hCH hX hQK hQP hk hpow hrow hlogH hPowUpper hQwidth hd hd1 hell0 hO hzcap hshift
    hNs heH heza heN hδ0 hδη hrowcap hslotcap hconst hbudget hXi hKcap hPcap hexp
    hFcap hscap hpool rows tuples hne hmax hgood hinj hrows hGN hGchar hrowcop hprod hScop hSN hSchar
  refine ⟨D,?_⟩
  intro θ r aw hqk hqp hKr hPr hr haw
  apply hD θ r aw hqk hqp hKr hPr hr haw |>.trans
  have hZpos := lt_trans zero_lt_one <| lt_of_lt_of_le hZA hZ
  apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hZpos.le _
  exact mul_le_mul (hc i) (pow_le_pow_right₀ (by linarith [norm_nonneg θ]) <| hn i) (by positivity) hCA.le

variable (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W)
  (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i)
  (hc₀ : ∀ i,c₀ i≠0) (hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
  (hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
  (hac : ∀ i,IsCoprime (a i) <| c₀ i) (Q : EisIdeal) (hQ : Q≠0) (Ck η : ℝ) (hCk : 0<Ck)
  (hη : 0<η) (hη1 : η≤1)
include hlo hWs hW hNlevel hbase hac hQ hCk hη hη1

theorem low_fixed_member_geometry_uniform :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ i : γ,
      let a := a i
      let c₀ := c₀ i
      let mode := mode i
      let s := s i
      let hc₀ := hc₀ i
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J I F Q₀ : EisIdeal)
      (_hJ : J≠0) (_hI : I≠0) (_hF : F≠0),
      rowPowerfulPart J=rowPowerfulPart I → rowMaskPart J Q=rowMaskPart I Q →
    ∀ (A : Finset <| FreeReflection.pool J Q Q₀)
      (Z d ell0 shift O₀ QK QP : ℝ),
      Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      O₀=normWidth Z (rowPowerfulPart I) →
      𝒩 I≤Ck*Z^(5/6-2*d) →
      QK/2≤𝒩 (rowResidualPart I Q) →
      1≤QK → QK≤2*Ck*Z^(5/6-2*d) → 2≤QP → QP/2≤Z^ell0 →
      let G := poolPrimeFamily J Q Q₀ |>.restrict A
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
      (∑ K : rows,‖memberTupleRow tuples hmax hgood G K.val (hrows K.val K.property) hne hinj (D K) s hc₀ j W θ (Z^(1+ell0+shift)) r aw‖^2)≤
        C*(1+‖θ‖)^degree*Z^(5/6-2*d+504*η-O₀/2) := by
  let ε := η/(200*(1+η))
  obtain ⟨degree,C,Z₁,hC,hZ₁,he⟩ := original_low_member_geometry_uniform a c₀ mode
    ε (low_reflection_parameters η hη).1 lo hi hlo W hWs hW s hc₀ hNlevel hbase hac (η/8) (by positivity) η hη
    η (η/2) 57 8 hη (by positivity) (by norm_num) 8 2 <| by positivity
  obtain ⟨Z₂,hZ₂,hscale⟩ := geometry_source_scale_cap a c₀ mode s
  obtain ⟨Z₃,hZ₃,hlogQ⟩ := constant_log_error 𝒩 Q η (actual_ideal_norm_pos Q hQ) hη
  obtain ⟨Z₄,hZ₄,hlogC⟩ := constant_log_error (2*Ck) η (by positivity) hη
  obtain ⟨Z₅,hZ₅,hlog16⟩ := constant_log_error 16 η (by norm_num) hη
  let Z₀ := max Z₁ <| max Z₂ <| max Z₃ <| max Z₄ <| max Z₅ <| max 2 <| max Ck 𝒩 Q
  have hz1 : Z₁≤Z₀ := le_max_left _ _
  have hz2 : Z₂≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _
  have hz3 : Z₃≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  have hz4 : Z₄≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  have hz5 : Z₅≤Z₀ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  have hzcap : max 2 (max Ck 𝒩 Q)≤Z₀ :=
    le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _
  refine ⟨degree,C,Z₀,hC,hZ₁.trans_le hz1,?_⟩
  intro i
  dsimp only
  intro σ _ _ J I F Q₀ hJ hI hF hpower hmask A Z d ell0 shift O₀ QK QP
    hZ hd hd1 hell hellcap hshift hOeq hIn hKr hK1 hKcap hP2 hPcap
  have hz := lt_of_lt_of_le hZ₁ <| hz1.trans hZ
  have hzpos := lt_trans zero_lt_one hz
  have hZ2 := le_max_left _ _ |>.trans <| hzcap.trans hZ
  have hCkZ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| hzcap.trans hZ
  obtain ⟨hIcap,hFcap,hK8,hP8,hX8⟩ := low_actual_scale_caps J I Q Q₀ hJ hI hQ hpower hmask A
    Z Ck d ell0 shift η QK QP hZ2 hCk hCkZ (le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| hzcap.trans hZ) hd hell hellcap hshift hη1 hIn hKcap hPcap
  let G := poolPrimeFamily J Q Q₀ |>.restrict A
  have hXp : 0<Z^(1+ell0+shift) := Real.rpow_pos_of_pos hzpos _
  have hQK : 0<QK := by linarith
  have hQP : 0<QP := by linarith
  have hsc := hscale i G Z (Z^(1+ell0+shift)) QK QP 8 (hz2.trans hZ) hXp hQK.le hQP.le
    hFcap hK8 hP8 hX8
  norm_num only at hsc
  have hO := hOeq ▸ normWidth_nonneg Z hz _ (rowPowerfulPart_ne_zero I)
  have hOp := actual_ideal_norm_pos _ <| rowPowerfulPart_ne_zero I
  have hOn : Z^O₀=𝒩 (rowPowerfulPart I) := by
    rw [hOeq]
    exact Real.rpow_logb hzpos (ne_of_gt hz) hOp
  have hO2 : O₀≤2 := by
    have hh := Real.logb_le_logb_of_le hz hOp <| original_powerful_norm_le I hI |>.trans hIcap
    rw [←Real.rpow_natCast,Real.logb_rpow hzpos <| ne_of_gt hz] at hh
    norm_num at hh
    exact hOeq.symm ▸ hh
  have hza : Real.logb Z (QP/2)≤ell0+η := by
    have hh := Real.logb_le_logb_of_le hz (by positivity : 0<QP/2) hPcap
    rw [Real.logb_rpow hzpos <| ne_of_gt hz] at hh
    linarith
  have hrowlower : Z^Real.logb Z QK/2≤𝒩 (rowResidualPart I Q) := by
    rw [Real.rpow_logb hzpos (ne_of_gt hz) hQK]
    exact hKr
  have hslot8 : QP/2≤Z ^ᵣ 8 := by linarith
  have hh := he i (σ:=σ) J I F Q Q₀ hJ hI hQ hpower hmask A
    Z O₀ (Real.logb Z QK) (Real.logb Z <| QP/2) (1+ell0+shift) d ell0 shift (2*η)
    Ck 1 2 (Z^(1+ell0+shift)) QK QP 8 8
    (hz1.trans hZ) hCk (by norm_num) (by norm_num) hXp hQK hQP hIn
    (by linarith) hrowlower
    (by simpa using hlogC Z <| hz4.trans hZ)
    (by rw [hOeq];linarith) (hlogQ Z <| hz3.trans hZ) hd hd1 hellcap hO hza hshift rfl rfl rfl
    (by rw [Real.logb_rpow hzpos <| ne_of_gt hz]) (by positivity) (by linarith)
    hK8 hslot8 (hlog16 Z <| hz5.trans hZ) (low_reflection_parameters η hη).2 hX8 hK8 hP8 (by linarith)
    hFcap hsc hFcap
  dsimp only at hh ⊢
  intro rows tuples hne hmax hgood hinj hrows hGN hGchar hrowcop hprod hScop hSN hSchar
  obtain ⟨D,hD⟩ := hh rows tuples hne hmax hgood hinj hrows hGN hGchar hrowcop hprod hScop hSN hSchar
  refine ⟨D,?_⟩
  intro θ r aw hqk hqp hKn hPn hr haw
  apply hD θ r aw hqk hqp hKn hPn hr haw |>.trans
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  exact Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith

theorem low_dyadic_geometry_uniform :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0),
    ∀ (A : Finset <| FreeReflection.pool J Q Q₀)
      (Z d ell0 shift O₀ : ℝ),
      Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      O₀=normWidth Z (rowPowerfulPart J) →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      rows⊆originalResidualRows parents J Q →
      (∀ P∈fixedBadPrimes,P∣Q) →
      let Hrow := Ck*Z^(5/6-2*d)/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J Q))
      let Hslot := Z^ell0
      let G := poolPrimeFamily J Q Q₀ |>.restrict A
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
        dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot D (s g) (hc₀ g) jF W θ (Z^(1+ell0+shift)) r aw K p‖^2)≤
        (columnDyadicLength Hrow+1:ℝ)*(columnDyadicLength Hslot+1:ℝ)^2*
          (C*(1+‖θ‖)^degree*Z^(5/6-2*d+504*η-O₀/2)) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_fixed_member_geometry_uniform a c₀ mode lo hi hlo W hWs hW
    s hc₀ hNlevel hbase hac Q hQ Ck η hCk hη hη1
  refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
  intro g σ _ _ J F Q₀ hJ hF A Z d ell0 shift O₀ hZ hd hd1 hell hellcap hshift hOeq
    parents rows hparents hsub hbad
  dsimp only
  intro tuples hmax hgood hinj hrows hGN hGchar hrowcop hpair hPN hPchar hPnorm
  let Hrow := Ck*Z^(5/6-2*d)/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J Q))
  let Hslot := Z^ell0
  let G := poolPrimeFamily J Q Q₀ |>.restrict A
  let jF := fun b : A => completedLocalExponent J F b.val.val
  have hz := lt_of_lt_of_le hZ₀ hZ
  have hrowNorm :=
    fun K hK => original_residual_norm_bounds parents J Q hbad (Ck*Z^(5/6-2*d)) hparents K <| hsub hK
  have htupleNorm : ∀ p∈tuples,1≤𝒩 (slotTupleProduct p) ∧
      𝒩 (slotTupleProduct p)≤Hslot := fun p hp =>
    ⟨QuadraticMainBoundary.norm_one_le <| primaryGenerator_ne_zero_ideal _ (hPnorm p hp).1.2,hPnorm p hp |>.2⟩
  apply physical_dyad_selection_energy G rows hrows tuples hmax hgood Hrow Hslot
    (s g) (hc₀ g) jF W (Z^(1+ell0+shift)) (fun θ => C*(1+‖θ‖)^degree*Z^(5/6-2*d+504*η-O₀/2))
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
  have hKlower : 2*divisorDyadicScale i.val/2≤𝒩 (rowResidualPart I Q) := by
    rw [heI]
    convert hKr K hK |>.1 using 1 ; ring
  have hKupper : 2*divisorDyadicScale i.val≤2*Ck*Z^(5/6-2*d) := by
    have hres : 𝒩 (rowResidualPart I Q)≤𝒩 I := by
      rw [rowResidualPart_norm I Q hI0]
      apply div_le_self <| Nat.cast_nonneg _
      exact one_le_mul_of_one_le_of_one_le
        (QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero I)
        <| QuadraticMainBoundary.norm_one_le <| squarefreeMaskPart_ne_zero (rowSimplePart I) Q
    have hs := hKlower.trans <| hres.trans hIn
    linarith
  have hPupper : 2*divisorDyadicScale j.val/2≤Z^ell0 := by
    convert activeTupleDyad_scale_le tuples Hslot htupleNorm j hj using 1 ; dsimp [Hslot] ; ring
  let S := tuplePrimeFamily Tc hTc hm hg
  have hScop : ∀ P∈Tc.image slotTupleProduct,Pairwise (Function.onFun IsCoprime (G.sum <| S P).ideal) := fun P hP => hpair ⟨tupleRepresentative Tc hTc P,activeTupleDyad_subset tuples Hslot j <| tupleRepresentative_mem Tc hTc P⟩
  have hSN : ∀ P∈Tc.image slotTupleProduct,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (S P) |>.ideal b := fun P hP => hPN ⟨tupleRepresentative Tc hTc P,activeTupleDyad_subset tuples Hslot j <| tupleRepresentative_mem Tc hTc P⟩
  obtain ⟨D,hD⟩ := he g J I F Q₀ hJ hI0 hF hpow.symm hmask.symm A
    Z d ell0 shift O₀ (2*divisorDyadicScale i.val) (2*divisorDyadicScale j.val)
    hZ hd hd1 hell hellcap hshift (by rw [hpow];exact hOeq) hIn hKlower
    (by linarith [divisorDyadicScale_ge_one i.val]) hKupper
    (by linarith [divisorDyadicScale_ge_one j.val]) hPupper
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

end OAI.SevenEighths.InverseReflectedPhase
