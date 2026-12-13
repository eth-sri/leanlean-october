module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicRadius

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

theorem full_first_dyadic_marked_rapid_tail (Mmax Fmax eta tau saving:ℝ)
    (hMm:0≤Mmax) (hFm:0≤Fmax) (heta:0≤eta) (htau:0<tau) :
    ∃(s:Finset (ℕ×ℕ)) (Ctail:ℝ),0<Ctail ∧
    ∀{ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (_hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (bs:Finset <| CubeCoordinates ι) (labels:EisIdeals)
      (a:CubeCoordinates ι→Finset ι→EisIdeal→ℂ) (Ψ₁ Ψ₂:Eis→*ℂ) (m₁ m₂:Eis)
      (slots:Finset σ) (lists:σ→Finset ι) (weights:σ→ι→ℂ)
      (extra₁ extra₂:CubeCoordinates ι→Finset ι)
      (test₁ test₂:CubeCoordinates ι→Finset ι→ℂ) (W:𝒮ℂ)
      (Z M r ell V Γ G₁ G₂:ℝ),
      1<Z → 2≤Z^eta → 0≤M → M≤Mmax → 0≤ell → 0≤V → -eta≤r → r+3*ell+V≤Fmax →
      0≤Γ → 0≤G₁ → 0≤G₂ →
      (∀u,‖Ψ₁ u‖≤1) → (∀u,‖Ψ₂ u‖≤1) →
      (∀b∈bs,b.Admissible) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta)) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta)) →
      (∀I∈labels,I≠0) → (∀I∈labels,𝒩 I≤Z^(V+eta)) →
      (∀b∈bs,∀C∈(pool\b.support).powerset,∀I∈labels,‖a b C I‖≤Γ) →
      (slots:Set σ).PairwiseDisjoint lists → (∀i∈slots,∀k∈lists i,‖weights i k‖≤1) →
      (∀b∈bs,extra₁ b⊆b.support) → (∀b∈bs,extra₂ b⊆b.support) →
      (∀b∈bs,∀U,‖test₁ b U‖≤G₁) → (∀b∈bs,∀U,‖test₂ b U‖≤G₂) →
      (∀b∈bs,∀U,test₁ b U≠0→primeProductNorm p U≤Z^(r+eta)) →
      (∀b∈bs,∀U,test₂ b U≠0→primeProductNorm p U≤Z^(r+eta)) →
      ‖∑b∈bs,∑C∈(pool\b.support).powerset,∑I∈labels,a b C I*
        canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
          (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>primeMark slots lists weights (extra₁ b∪U)*test₁ b U)
          (fun U=>primeMark slots lists weights (extra₂ b∪U)*test₂ b U) W (Z^M)
          (firstDyadicPhysicalCutoff p b C I Z M r ell V eta tau)‖≤
      Ctail*Γ*G₁*G₂*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*Z^(-saving) := by
  let saving':=saving+4*Fmax+14*eta
  obtain ⟨s,Ct,Cm,hCt,hCm,hloc⟩:=first_whole_cube_rapid_physical_tail 1 (by norm_num)
    Mmax Fmax eta tau saving' hMm hFm heta htau
  obtain ⟨Ca,hCa,hagg⟩:=full_first_tail_from_local 1 <| by norm_num
  refine ⟨s,Ca*65536*Cm^2*Ct,by positivity,?_⟩
  intro ι σ _ _ p hp _ hinj hcop hg hc pool bs labels a Ψ₁ Ψ₂ m₁ m₂ slots lists weights extra₁ extra₂
    test₁ test₂ W Z M r ell V Γ G₁ G₂ hZ hbin hM hMmax hell hV hr hwhole hΓ hG₁ hG₂ hΨ₁ hΨ₂
    hadm hb₁ hb₂ hI0 hIF ha hslots hw he₁ he₂ ht₁ ht₂ hs₁ hs₂
  have hz :=zero_lt_one.trans hZ
  let B:=Z^(ell+eta)
  let L:=Z^(r+eta)
  let E:=65536*(Cm*(B^2*L)*G₁)*(Cm*(B^2*L)*G₂)*
    (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)*Z^(-saving')
  have hB:1≤B:=Real.one_le_rpow hZ.le <| by linarith
  have hL:0<L:=Real.rpow_pos_of_pos hz _
  have hE:0≤E:=by dsimp [E,B,L];positivity
  have hextra (extra:CubeCoordinates ι→Finset ι) (he:∀b∈bs,extra b⊆b.support)
      (b:CubeCoordinates ι) (hb:b∈bs) :=
    primeProductNorm_mono p hp (he b hb) |>.trans
      <| cube_whole_support_dyad p hp b B (zero_le_one.trans hB) (hb₁ b hb) <| hb₂ b hb
  have hlocal (b:CubeCoordinates ι) (hb:b∈bs) (C:Finset ι)
      (hC:C∈boundedPrimeSupports p (pool\b.support) L) (I:EisIdeal) (hI:I∈labels)
      (D:Finset ι) (hD:D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset):
      ‖firstLocalPhysicalTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ (ConcretePrimeRowBridge.idealGenerator I)
        (fun U=>primeMark slots lists weights (extra₁ b∪U)*test₁ b U)
        (fun U=>primeMark slots lists weights (extra₂ b∪U)*test₂ b U) W (Z^M)
        (firstDyadicPhysicalCutoff p b C I Z M r ell V eta tau) D‖≤E:=by
    have hCB:Disjoint C b.support:=Finset.disjoint_left.mpr fun i hi hib=>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hi) |>.2 hib
    have hupper (x:ℝ) (hx:1≤x) :=
      first_dyadic_bounds Z eta x hZ hbin hx |>.2.2
    have hlower (x:ℝ) (hx:1≤x) :=Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith : firstDyadicExponent Z x-eta≤firstDyadicExponent Z x) |>.trans
        (first_dyadic_bounds Z eta x hZ hbin hx).2.1
    have hjpos:0<‖eisEmbedding <| jLabel p b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit‖^2:=
      SecondPassIntegration.elementNorm_pos _ <| primeProduct_ne_zero p hp _ _
    have he:=hloc p hp hinj hcop hg hc pool b C D (extra₁ b) (extra₂ b) I Ψ₁ Ψ₂ m₁ m₂
      slots lists weights (test₁ b) (test₂ b) W (B^2) G₁ G₂ Z M r ell V
      (firstDyadicExponent Z <| primeProductNorm p C)
      (firstDyadicExponent Z <| ‖eisEmbedding <| jLabel p b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit‖^2)
      (fun D=>firstDyadicExponent Z <| primeProductNorm p D)
      (hadm b hb) hCB (Finset.mem_powerset.mp hD) (hI0 I hI) (sq_nonneg _) hG₁ hG₂ hZ.le hM hMmax
      hell hV hr hwhole (Finset.mem_filter.mp hC).2 (hextra extra₁ he₁ b hb) (hextra extra₂ he₂ b hb)
      hΨ₁ hΨ₂ hslots hw (ht₁ b hb) (ht₂ b hb) (hs₁ b hb) (hs₂ b hb) (hb₁ b hb) (hb₂ b hb) (hIF I hI)
      (hupper _ <| primeProductNorm_ge_one p hp D) (hlower _ <| primeProductNorm_ge_one p hp C)
      <| hlower _ <| EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ <| primeProduct_ne_zero p hp _ _
    simpa only [firstLocalPhysicalTail,firstDyadicPhysicalCutoff,firstDyadicRadius,Real.rpow_one,E,L] using he
  have he:=hagg p hp hinj hcop hg hc pool bs labels a Ψ₁ Ψ₂ m₁ m₂
    (fun b U=>primeMark slots lists weights (extra₁ b∪U)*test₁ b U)
    (fun b U=>primeMark slots lists weights (extra₂ b∪U)*test₂ b U) W (Z^M) B L (Z^(V+eta)) Γ E
    (fun b C I=>firstDyadicPhysicalCutoff p b C I Z M r ell V eta tau)
    hB hL (Real.one_le_rpow hZ.le <| by linarith) hΓ hE hΨ₁ hΨ₂ hadm hb₁ hb₂ hI0 hIF ha
    (fun b hb U hU=>hs₁ b hb U (mul_ne_zero_iff.mp hU).2) hlocal
  apply he.trans
  have hexp:B^9*L^4*Z^(V+eta)*Z^(-saving')≤Z^(-saving):=by
    dsimp [B,L]
    rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,
      ←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [saving']
    norm_num
    linarith
  convert (mul_le_mul_of_nonneg_left hexp
    <| show 0≤Ca*65536*Cm^2*Ct*Γ*G₁*G₂*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W from by positivity) using 1
  · norm_num
    ring

open EisensteinSchwartzPoisson CompletedHeight FourierBridge

theorem original_dyadic_zero_tail
    (om:𝒮ℂ)(b Mmax Fmax eta tau saving eps:ℝ)
    (hs:∀y,om y≠0→y≤b)(hMm:0≤Mmax)(hFm:0≤Fmax)(heta:0≤eta)(htau:0<tau)(heps:0<eps):
    ∃Czero Ctail:ℝ,0≤Czero ∧ 0≤Ctail ∧
    ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ)
      (Z M r ell V Γ theta:ℝ),
      1<Z→2≤Z^eta→0≤M→M≤Mmax→0≤ell→0≤V→ -eta≤r → r+3*ell+V≤Fmax→0≤Γ→b≤Z^eta→
      (∀u,‖Ψ u‖≤1)→(∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))→
      (∀I∈labels,I≠0)→(∀I∈labels,𝒩 I≤Z^(V+eta))→
      (∀I∈labels,∀v∈Q,‖β I v‖≤Γ)→
      (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀q∈lists i,‖weights i q‖≤1)→
      let W:=fun y=>normTwistedSource om theta <| y/Z^r;
      let mark:=fun (v:ι→₀ℕ) U=>primeMark slots lists weights <| v.support∪U;
      Z^(-r-2*ell-V)*‖reopenedPhysicalSourceSum pool Q labels β fun q C I=>
        canonicalCubeDualZero p hp hcop hg pool q C Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>mark q.rightExponent U*W (primeProductNorm p U))
          (fun U=>mark q.leftExponent U*W (primeProductNorm p U)) rowMajorant <| Z^M‖≤
          Czero*Γ^2*Z^(M-ell+3*eta+eps*(5*ell+2*r+7*eta)) ∧
      ‖reopenedPhysicalSourceSum pool Q labels β fun q C I=>
        canonicalCubeDualTail p hp hcop hg pool q C Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>mark q.rightExponent U*W (primeProductNorm p U))
          (fun U=>mark q.leftExponent U*W (primeProductNorm p U)) rowMajorant (Z^M)
          <| firstDyadicPhysicalCutoff p q C I Z M r ell V eta tau‖≤Ctail*Γ^2*Z^(-saving):=by
  obtain ⟨Cz,hCz,hzero⟩:=original_first_zero_physical eps heps
  obtain ⟨s,Ct,hCt,htail⟩:=full_first_dyadic_marked_rapid_tail Mmax Fmax eta tau saving hMm hFm heta htau
  let G:=SchwartzMap.seminorm ℝ 0 0 om
  let Cz':=Cz*G^2*‖paperRadialFourier rowMajorant 0‖
  let Ct':=Ct*G^2*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant
  refine ⟨Cz',Ct',by positivity,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta
    hZ hbin hM hMmax hell hV hr hF hΓ hb hΨ hQ hn hlabels hβ hslots hw W mark
  have hz :=zero_lt_one.trans hZ
  have hG:0≤G:=apply_nonneg _ _
  have hW:∀U,‖W <| primeProductNorm p U‖≤G:=by
    intro U
    simp only [W,normTwistedSource,norm_mul,logPhase_norm,one_mul]
    exact om.norm_le_seminorm ℝ _
  have hsupport:∀U,W (primeProductNorm p U)≠0→primeProductNorm p U≤Z^(r+eta):=by
    intro U hU
    have hle:primeProductNorm p U≤b*Z^r:=div_le_iff₀ (Real.rpow_pos_of_pos hz _) |>.mp <| hs _ <| by
      intro hh
      exact hU <| by simp [W,normTwistedSource,hh]
    apply hle.trans
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hb <| Real.rpow_nonneg hz.le _) <| by rw [←Real.rpow_add hz];congr 1;ring
  have hzero':=hzero p hp hcop hg hinj hc pool Q labels β Ψ m slots lists weights W rowMajorant
    Z M r ell V eta Γ G hZ (by linarith) (by linarith) hΓ hG hΨ hQ hn hlabels hβ hslots hw hW hsupport
  have hcb:=reopenedCubeFamily_cube_norms p Q _ hQ
  have htail':=htail p hp hinj hcop hg hc pool (reopenedCubeFamily Q) labels (reopenedPairCoefficient β)
    Ψ Ψ m m slots lists weights (fun q=>q.rightExponent.support) (fun q=>q.leftExponent.support)
    (fun _ U=>W <| primeProductNorm p U) (fun _ U=>W <| primeProductNorm p U) rowMajorant Z M r ell V
    (Γ^2) G G hZ hbin hM hMmax hell hV hr hF (sq_nonneg _) hG hG hΨ hΨ
    (reopenedCubeFamily_admissible Q) (fun q hq=>hcb q hq |>.1) (fun q hq=>hcb q hq |>.2)
    hn hlabels (fun q hq C _ I hI=>reopenedPairCoefficient_bound Q labels β Γ hΓ hβ q hq C I hI)
    hslots hw (fun _ _=>Finset.subset_union_right) (fun _ _=>Finset.subset_union_left)
    (fun _ _=>hW) (fun _ _=>hW) (fun _ _=>hsupport) fun _ _=>hsupport
  constructor
  · simpa only [mark,Finset.union_comm,Cz',G,mul_assoc,mul_left_comm,mul_comm] using hzero'
  · simpa only [mark,reopenedPhysicalSourceSum,Ct',pow_two,mul_assoc,mul_left_comm,mul_comm] using htail'

end OAI.SevenEighths.InverseMoment
