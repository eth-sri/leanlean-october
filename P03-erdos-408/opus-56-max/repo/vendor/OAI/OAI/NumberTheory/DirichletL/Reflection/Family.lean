module

public import OAI.NumberTheory.DirichletL.Reflection.Independent

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein ShortDraftCRT CompletedGauss

open scoped MatrixGroups

noncomputable section

theorem exists_sector_templates {α Q : Type*} {ι : α → Type*} [∀ x, Fintype (ι x)]
    (p : ∀ x, ι x → Eis) (N a c) (mode)
    (D : ∀ x, ControlledStratumArithmetic (p x) N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (hc : c ≠ 0) (hN : 9 *c ∣ N)
    (hprimary : ∀ x, λ₀^2 ∣ ∏ i, p x i -1)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1)
    (sector : α → Q)
    (hsector : ∀ x y, sector x = sector y → N^2 ∣ ∏ i, p x i - ∏ i, p y i)
    (hmatrix : ∀ x y, sector x = sector y → ∀ i j,
      N ∣ (D x).matrix (fun _ => 1) i j-(D y).matrix (fun _ => 1) i j) :
    ∃ (κ : Q → ℂ) (β : Q → Eisˣ → ℕ → Ideal Eis → Ideal Eis → ℂ),
      (∀ x, (D x).fixedFactor = κ (sector x)) ∧
      ∀ x u m n b,
        fixedCuspArrayWithPhase s.index u
          (s.reflectionStaticPhase c hc
            (Ideal.Quotient.mk _ (- (D x).matrix (fun _ => 1) 1 1 *(D x).U))
            (s.modelDualNumerator u) u) m n b = β (sector x) u m n b := by
  let A := fun x u m n b =>
    fixedCuspArrayWithPhase s.index u
      (s.reflectionStaticPhase c hc
        (Ideal.Quotient.mk _ (- (D x).matrix (fun _ => 1) 1 1 *(D x).U))
        (s.modelDualNumerator u) u) m n b
  obtain ⟨κ,hκ⟩ := (Function.factorsThrough_iff _).mp (by
      intro x y hxy
      exact show (D x).fixedFactor = (D y).fixedFactor by
          have hr := (hprimary x)
          have hr₀ := (hprimary y)
          have ha := (hmatrix x y hxy 0 0)
          have h9N := (dvd_mul_right 9 c).trans hN
          have hcN := (dvd_mul_left c 9).trans hN
          have h3N := (show (3:Eis) ∣ 9 from ⟨3,by norm_num⟩).trans h9N
          cases mode
          · exact congrArg OAI.ConcreteTraceCRT.eisEmbedding (OAI.CubicJacobiGlobal.symbol_congr (hcN.trans ha))
          · apply congrArg OAI.ConcreteTraceCRT.eisEmbedding
            exact OAI.ShortDraftCusp.A3_ramified_fixed_factor_congr N 1 c _ _ _ _ h9N (one_dvd _) hcN
              ((D x).numerator_primary h3N hr hbase _) ((D y).numerator_primary h3N hr₀ hbase _)
              (OAI.ShortDraftCusp.A3_ramified_relative_primary _ c ((D x).ramified_relative h3N hr hbase c (by simp) _))
              (OAI.ShortDraftCusp.A3_ramified_relative_primary _ c ((D y).ramified_relative h3N hr₀ hbase c (by simp) _)) ha (hmatrix x y hxy 0 1))
  obtain ⟨β,hβ⟩ := (Function.factorsThrough_iff A).mp (by
      intro x y hxy
      funext u m n b
      exact controlled_static_array_eq (D x) (D y) hc s (by
          apply (show ramifiedTraceLambda^3*c ∣ 9*c from ?_).trans hN
          refine ⟨ramifiedTraceLambda,?_⟩
          rw [← A4_traceLambda_pow_four]
          ring)
        ((dvd_pow_self N (by decide)).trans (hsector x y hxy))
        (hmatrix x y hxy 1 1) u m n b)
  refine ⟨κ,β,congrFun hκ,?_⟩
  intro x u m n b
  exact congrFun (congrFun (congrFun (congrFun (congrFun hβ x) u) m) n) b

theorem exists_separate_ray_templates {α : Type*} {ι : α → Type*} [∀ x, Fintype (ι x)]
    (p : ∀ x, ι x → Eis) (N a c) (mode)
    (D : ∀ x, ControlledStratumArithmetic (p x) N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (hc : c ≠ 0) (hN : 9 *c ∣ N)
    (hprimary : ∀ x, λ₀^2 ∣ ∏ i, p x i -1)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1)
    (hcop : ∀ x, IsCoprime (∏ i, p x i) (N*c))
    (f) (r P : α → Eis) (hprod : ∀ x, ∏ i, p x i = f*r x*P x) :
    ∃ E : ∀ x, ControlledStratumArithmetic (p x) N a c mode,
      (∀ x, (E x).lift = (D x).lift) ∧
      (∀ x, (E x).U = (D x).U) ∧
      (∀ x, (E x).sigma = (D x).sigma) ∧
      (∀ x, (E x).epsilon = (D x).epsilon) ∧
      ∃ (κ : (Eis ⧸ Ideal.span {N^2}) × Eis ⧸ Ideal.span {N^2} → ℂ)
        (β : (Eis ⧸ Ideal.span {N^2}) × Eis ⧸ Ideal.span {N^2} →
          Eisˣ → ℕ → Ideal Eis → Ideal Eis → ℂ),
        (∀ x, (E x).fixedFactor = κ (separateSector N (r x) (P x))) ∧
        ∀ x u m n b,
          fixedCuspArrayWithPhase s.index u
            (s.reflectionStaticPhase c hc
              (Ideal.Quotient.mk _ (- (E x).matrix (fun _ => 1) 1 1 *(E x).U))
              (s.modelDualNumerator u) u) m n b = β (separateSector N (r x) (P x)) u m n b := by
  let sector := fun x => separateSector N (r x) (P x)
  have hsector : ∀ x y, sector x = sector y → N^2 ∣ ∏ i, p x i - ∏ i, p y i := by
    intro x y hxy
    rw [hprod x,hprod y]
    apply separate_product_congruence
    · exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst hxy))
    · exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.snd hxy))
  obtain ⟨E,hlift,hU,hσ,hε,hmat⟩ := show ∃ E : ∀ x, ControlledStratumArithmetic (p x) N a c mode, (∀ x, (E x).lift = (D x).lift) ∧ (∀ x, (E x).U = (D x).U) ∧ (∀ x, (E x).sigma = (D x).sigma) ∧ (∀ x, (E x).epsilon = (D x).epsilon) ∧ ∀ x y v w, sector x = sector y → ∀ i j, N ∣ (E x).matrix v i j-(E y).matrix w i j by
      have h9N := ((dvd_mul_right 9 c).trans hN)
      obtain ⟨mat,ha,hr,hcond,hfixed⟩ := show ∃ mat : ∀ x, (∀ i, (Eis ⧸ Ideal.span {p x i})ˣ) → SL(2,Eis), (∀ x v, mat x v 0 0 = (D x).matrix v 0 0) ∧ (∀ x v, mat x v 1 0 = c*∏ i, p x i) ∧ (∀ x v, if mode then (9:Eis) ∣ mat x v 0 1 ∧ (3:Eis) ∣ mat x v 1 1-1 else (3:Eis) ∣ mat x v 0 1+1 ∧ (9:Eis) ∣ mat x v 1 1) ∧ ∀ x y v w, sector x = sector y → ∀ i j, N ∣ mat x v i j-mat y w i j by
          let X := Σ x : α, ∀ i, (Eis ⧸ Ideal.span {p x i})ˣ
          let aa : X → Eis := fun x => (D x.1).matrix x.2 0 0
          let rr : X → Eis := fun x => ∏ i, p x.1 i
          let ss : X → (Eis ⧸ Ideal.span {N ^ 2}) × Eis ⧸ Ideal.span {N ^ 2} := fun x => sector x.1
          have hacop (x : X) : IsCoprime (aa x) (c*rr x) := by
            refine ⟨(D x.1).matrix x.2 1 1, -(D x.1).matrix x.2 0 1, ?_⟩
            have hd := ((D x.1).matrix x.2).property
            rw [Matrix.det_fin_two] at hd
            change (D x.1).matrix x.2 0 0 * (D x.1).matrix x.2 1 1 -
              (D x.1).matrix x.2 0 1 * (D x.1).matrix x.2 1 0 = 1 at hd
            rw [(D x.1).denominator] at hd
            grind
          have haa (x y : X) (h : ss x = ss y) : N*c ∣ aa x-aa y := by
            dsimp [aa]
            rw [(D x.1).numerator,(D y.1).numerator]
            exact finiteCrossNumerator_fixed_sector N a c ramifiedTraceLambda
              (p x.1) ((D x.1).lift x.2) (p y.1) ((D y.1).lift y.2)
              ((dvd_mul_left c 9).trans hN) ((D x.1).lift_period x.2) ((D y.1).lift_period y.2) (hsector x.1 y.1 h)
          have hrr (x y : X) (h : ss x = ss y) : N ∣ rr x-rr y :=
            (dvd_pow_self N (by decide)).trans (hsector x.1 y.1 h)
          obtain ⟨b,d,C,hdet,hcond,hmat⟩ := show ∃ (b d : X → Eis) (C : (Eis ⧸ Ideal.span {N ^ 2}) × Eis ⧸ Ideal.span {N ^ 2} → Matrix (Fin 2) (Fin 2) (Eis ⧸ Ideal.span {N})), (∀ x, aa x*d x-b x*(c*rr x)=1) ∧ (∀ x, if mode then 9 ∣ b x ∧ (3:Eis) ∣ d x-1 else (3:Eis) ∣ b x+1 ∧ 9 ∣ d x) ∧ ∀ x, (!![aa x,b x;c*rr x,d x]).map (Ideal.Quotient.mk (Ideal.span {N})) = C (ss x) by
              cases mode
              · obtain ⟨b,d,C,hd,hb,hz,hm⟩ := exists_primary_denominator_sector_completions
                  N c h9N hbase ss aa rr (fun x => hprimary x.1) hacop
                  (fun x => hcop x.1) haa hrr
                exact ⟨b,d,C,hd,fun x => ⟨hb x,hz x⟩,hm⟩
              · obtain ⟨b,d,C,hd,hb,hz,hm⟩ := exists_primary_numerator_sector_completions
                  N c hc h9N ss aa rr
                  (fun x => (D x.1).numerator_primary ((show (3:Eis) ∣ 9 from ⟨3,by norm_num⟩).trans h9N) (hprimary x.1) hbase x.2)
                  (fun x => hprimary x.1) hacop (fun x => hcop x.1) haa hrr
                exact ⟨b,d,C,hd,fun x => ⟨hb x,hz x⟩,hm⟩
          let mat := fun x v =>
            controlledCompletionMatrix (aa ⟨x,v⟩) (b ⟨x,v⟩) (c*rr ⟨x,v⟩) (d ⟨x,v⟩) (hdet ⟨x,v⟩)
          refine ⟨mat,fun _ _ => rfl,fun _ _ => rfl,fun x v => hcond _,?_⟩
          intro x y v w hs i j
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg (fun T => T i j) ((hmat ⟨x,v⟩).trans ((congrArg C (show ss ⟨x,v⟩ = ss ⟨y,w⟩ from hs)).trans (hmat _).symm))))
      let E : ∀ x, ControlledStratumArithmetic (p x) N a c mode := fun x =>
        { D x with
          matrix := mat x
          numerator := fun v => (ha x v).trans ((D x).numerator v)
          denominator := hr x
          matrix_fixed := fun v i j => hfixed x x v _ rfl i j
          conditions := hcond x }
      exact ⟨E,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,hfixed⟩
  refine ⟨E,hlift,hU,hσ,hε,?_⟩
  exact exists_sector_templates p N a c mode E s hc hN hprimary hbase sector hsector
    (fun x y hxy => hmat x y _ _ hxy)
