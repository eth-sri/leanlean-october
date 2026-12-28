module

public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothTests

public section

namespace OAI.SecondPassArithmetic

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

section

lemma parity_pair_norm_bounds (s u : Ideal O) (B) (hB : 0<B)
    (hs : s≠0) (hu : u≠0)
    (h : (Ideal.absNorm u : ℝ)^2*Ideal.absNorm s≤B^2) :
    Ideal.absNorm s ≤B^2 ∧ Ideal.absNorm u ≤B/Real.sqrt (Ideal.absNorm s) := by
  have hs1 : 1≤(Ideal.absNorm s : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => hs (Ideal.absNorm_eq_zero_iff.mp hz))
  have hs0 : 0<(Ideal.absNorm s : ℝ) := by linarith
  refine ⟨(le_mul_of_one_le_left hs0.le (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => hu (Ideal.absNorm_eq_zero_iff.mp hz))))).trans h,?_⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hs0)).mpr
  have hh : (Ideal.absNorm u *Real.sqrt (Ideal.absNorm s))^2≤B^2 := by
    grind
  nlinarith

open FirstPassCubeLabels (primeProduct cubeActiveSupport)

open ConcreteTraceCRT (eisEmbedding)

section

variable {ι : Type*} [DecidableEq ι] (p : ι → O) [∀ i,(Ideal.span {p i}).IsMaximal]

omit [∀ i, (span {p i}).IsMaximal] in
theorem cubeParityKey_norm_product (x) :
    Ideal.absNorm (cubeParityKey p x).2 ^2*Ideal.absNorm (cubeParityKey p x).1 =
      ‖eisEmbedding (primeProduct p x.support x.leftExponent)‖^2*
        ‖eisEmbedding (primeProduct p x.support x.rightExponent)‖^2 := by
  simpa only [cubeProductIdeal,map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,
    ←eisEmbedding_norm_sq_eq_absNorm_span] using (congrArg (fun I : Ideal O => (Ideal.absNorm I : ℝ)) (cubeParityKey_product p x)).symm

end

theorem cube_coordinates_parity_count (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (_hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
      (_hinj : Function.Injective (fun i => Ideal.span {p i}))
      (s : Finset (CubeCoordinates ι)) (B H : ℝ),
      1≤B → 0≤H → (∀ x∈s,x.Admissible) →
      (∀ x∈s,‖eisEmbedding (primeProduct p x.support x.leftExponent)‖^2≤B) →
      (∀ x∈s,‖eisEmbedding (primeProduct p x.support x.rightExponent)‖^2≤B) →
      (∀ x∈s,‖eisEmbedding (∏ i∈cubeActiveSupport x.support
        (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit,p i)‖≤H) →
      (s.card : ℝ)≤C*B^(1+ε)*H := by
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε/12) (by positivity)
  let C := D^3*(16384*Real.exp 1)*(1+1/(ε/4))
  refine ⟨C,by positivity,?_⟩
  intro ι _ p hp _ hinj s B H hB hH hs hb1 hb2 ha
  have hB0 : 0<B := by linarith
  have hprod (x : CubeCoordinates ι) (hx : x∈s) :
      (Ideal.absNorm (cubeParityKey p x).2 : ℝ)^2*Ideal.absNorm (cubeParityKey p x).1≤B^2 := by
    rw [cubeParityKey_norm_product]
    simpa only [pow_two] using mul_le_mul (hb1 x hx) (hb2 x hx) (sq_nonneg _) hB0.le
  let Q := s.image (cubeParityKey p)
  have hQ (q : Ideal O × Ideal O) (hq : q∈Q) :
      q.1≠0 ∧ q.2≠0 ∧ Ideal.absNorm q.2 ^2*Ideal.absNorm q.1≤B^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(cubeParityKey_ne_zero p hp x).1,(cubeParityKey_ne_zero p hp x).2,hprod x hx⟩
  have hQactive (q : Ideal O × Ideal O) (hq : q∈Q) : Ideal.absNorm q.1 ≤H^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have h := squarefreeLabel_active_bound p hp x.support
      (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit
    change ‖eisEmbedding _‖^2≤‖eisEmbedding _‖^2 at h
    exact (show (Ideal.absNorm (cubeParityKey p x).1 : ℝ)≤‖eisEmbedding
      (∏ i∈cubeActiveSupport x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit,p i)‖^2 from
      by simpa only [cubeParityKey,←eisEmbedding_norm_sq_eq_absNorm_span] using h).trans
        (pow_le_pow_left₀ (norm_nonneg _) (ha x hx) 2)
  have hfiber (q : Ideal O × Ideal O) (hq : q∈Q) :
      (s.filter (fun x => cubeParityKey p x=q)).card ≤D^3*B^(ε/2) := by
    have hq0 := hQ q hq
    have hn : Ideal.absNorm (q.2^2*q.1) ≤B^2 := by
      simpa  using hq0.2.2
    calc
      _ ≤ _ := by
          exact_mod_cast cubeParityKey_fiber_card p hp hinj (s.filter (fun x => cubeParityKey p x=q)) q
            hq0.1 hq0.2.1 (fun x hx => hs x (Finset.mem_filter.mp hx).1)
            (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ _ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv _ (mul_ne_zero (pow_ne_zero _ hq0.2.1) hq0.1)) 3
      _ ≤ (D*(B^2)^(ε/12))^3 := by gcongr
      _ = D^3*B^(ε/2) := by
        rw [mul_pow]
        congr 1
        rw [←Real.rpow_natCast,←Real.rpow_mul (sq_nonneg B),
          ←Real.rpow_natCast,←Real.rpow_mul hB0.le]
        congr 1
        ring
  have hqcard := show (Q.card : ℝ)≤16384*Real.exp 1*B*H*(normLogBin (B^2)+1 : ℝ) by
      let A := Q.image Prod.fst
      have hA (s : Ideal O) (hs : s∈A) : s≠0 ∧ Ideal.absNorm s ≤B^2 ∧ Ideal.absNorm s ≤H^2 := by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
        exact ⟨(hQ x hx).1,(parity_pair_norm_bounds x.1 x.2 B hB0 (hQ x hx).1 (hQ x hx).2.1 (hQ x hx).2.2).1,hQactive x hx⟩
      rw [show (Q.card : ℝ)=∑s∈A,((Q.filter (fun x => x.1=s)).card : ℝ) by
          calc
            _ = ∑_x∈Q,(1 : ℝ) := by simp
            _ = ∑s∈A,∑_x∈Q.filter (fun x => x.1=s),(1 : ℝ) :=
              (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem Prod.fst hx) _).symm
            _ = _ := by simp]
      have hpoint (s : Ideal O) (hs : s∈A) :
          1/Real.sqrt (Ideal.absNorm s)≤H/ Ideal.absNorm s := by
        have hs0 : 0<(Ideal.absNorm s : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (fun hz => (hA s hs).1 (Ideal.absNorm_eq_zero_iff.mp hz))
        have hroot : 0<Real.sqrt (Ideal.absNorm s : ℝ) := Real.sqrt_pos.mpr hs0
        have hrootle : Real.sqrt (Ideal.absNorm s : ℝ)≤H := by nlinarith [Real.sq_sqrt hs0.le,(hA s hs).2.2]
        apply (div_le_div_iff₀ hroot hs0).mpr
        nlinarith [Real.sq_sqrt hs0.le]
      calc
        _ ≤ _ :=
          Finset.sum_le_sum (fun s hs => show ((Q.filter (fun x => x.1=s)).card : ℝ)≤128*B/Real.sqrt (Ideal.absNorm s) by
              obtain ⟨x,hx,hxs⟩ := Finset.mem_image.mp hs
              have hnx := parity_pair_norm_bounds x.1 x.2 B hB0 (hQ x hx).1 (hQ x hx).2.1 (hQ x hx).2.2
              have hu1 : 1≤(Ideal.absNorm x.2 : ℝ) := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => (hQ x hx).2.1 (Ideal.absNorm_eq_zero_iff.mp hz))
              have hscale : 1≤B/Real.sqrt (Ideal.absNorm s) := by grind
              let T := Q.filter (fun x => x.1=s)
              have hi : Set.InjOn (fun x : Ideal O × Ideal O => x.2) (↑T : Set (Ideal O × Ideal O)) := by
                intro x hx y hy he
                grind
              have hcount := DescentFiberCost.finite_ideal_count_real (T.image Prod.snd)
                (B/Real.sqrt (Ideal.absNorm s)) hscale (fun u hu => by
                  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
                  exact (hQ x (Finset.mem_filter.mp hx).1).2.1) (fun u hu => by
                  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
                  have hn := parity_pair_norm_bounds x.1 x.2 B hB0 (hQ x (Finset.mem_filter.mp hx).1).1
                    (hQ x (Finset.mem_filter.mp hx).1).2.1 (hQ x (Finset.mem_filter.mp hx).1).2.2
                  grind)
              grind)
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro s hs
          have h := mul_le_mul_of_nonneg_left (hpoint s hs) (by positivity : 0≤128*B)
          grind
        _ = _ := (Finset.mul_sum _ _ _).symm
        _ ≤ 128*B*H *(128*Real.exp 1*(normLogBin (B^2)+1)) :=
          mul_le_mul_of_nonneg_left (show ∑ I∈A,1/(Ideal.absNorm I : ℝ) ≤128*Real.exp 1*(normLogBin (B^2)+1 : ℝ) by
              have hQ := (fun s hs => (hA s hs).1)
              have hpos (I : Ideal O) (hI : I∈A) : 1≤(Ideal.absNorm I : ℝ) := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => hQ I hI (Ideal.absNorm_eq_zero_iff.mp hz))
              let T := Finset.range (normLogBin (B^2)+1)
              let bin (j : ℕ) := A.filter (fun I => normLogBin (Ideal.absNorm I)=j)
              have hmap : ∀ I∈A,normLogBin (Ideal.absNorm I : ℝ)∈T := by
                intro I hI
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (normLogBin_mono (by grind) ((fun s hs => (hA s hs).2.1) I hI)))
              have hbin (j : ℕ) : ∑ I∈bin j,1/(Ideal.absNorm I : ℝ) ≤128*Real.exp 1 := by
                have hp := normLogScale_pos j
                have hone := normLogScale_ge_one j
                have he := Real.one_le_exp (show (0 : ℝ)≤1 by norm_num)
                have hc : ((bin j).card : ℝ)≤128*(normLogScale j*Real.exp 1) := by
                  apply DescentFiberCost.finite_ideal_count_real _ _ (by nlinarith)
                  · intro I hI
                    exact hQ I (Finset.mem_filter.mp hI).1
                  · intro I hI
                    obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
                    simpa only [hj] using (normLogBin_scale_bounds (Ideal.absNorm I : ℝ) (hpos I hIS)).2
                have ht (I : Ideal O) (hI : I∈bin j) : 1/(Ideal.absNorm I : ℝ)≤1/normLogScale j := by
                  obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
                  have hb := (normLogBin_scale_bounds (Ideal.absNorm I : ℝ) (hpos I hIS)).1
                  rw [hj] at hb
                  gcongr
                calc
                  _ ≤ _ := Finset.sum_le_sum ht
                  _ = _ := by simp [div_eq_mul_inv]
                  _ ≤ _ := div_le_div_of_nonneg_right hc hp.le
                  _ = _ := by field_simp
              rw [← Finset.sum_fiberwise_of_maps_to hmap]
              calc
                _ ≤ _ := Finset.sum_le_sum (fun j _ => hbin j)
                _ = _ := by simp [T]; ring) (by positivity)
        _ = _ := by ring
  have hlog' : normLogBin (B^2)+1 ≤(1+1/(ε/4))*B^(ε/2) := by
    convert descent_normLogBin_small_power (ε/4) (by positivity) (B^2) (one_le_pow₀ hB) using 1
    rw [←Real.rpow_natCast,←Real.rpow_mul hB0.le]
    congr 2
    ring
  rw [show s.card=∑q∈Q,((s.filter (fun x => cubeParityKey p x=q)).card : ℝ) by
      calc
        _ = ∑_x∈s,(1 : ℝ) := by simp
        _ = ∑q∈Q,∑_x∈s.filter (fun x => cubeParityKey p x=q),(1 : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (cubeParityKey p) hx) _).symm
        _ = _ := by simp]
  calc
    _ ≤ _ := Finset.sum_le_sum hfiber
    _ = Q.card*(D^3*B^(ε/2)) := by simp
    _ ≤ 16384*Real.exp 1*B*H*(normLogBin (B^2)+1) *(D^3*B^(ε/2)) := by gcongr
    _ ≤ 16384*Real.exp 1*B*H*((1+1/(ε/4))*B^(ε/2)) *(D^3*B^(ε/2)) := by gcongr
    _ = C*B^(1+ε)*H := by
      rw [Real.rpow_add hB0,Real.rpow_one]
      have he : B^(ε/2)*B^(ε/2)=B^ε := by rw [←Real.rpow_add hB0]; simp
      grind
