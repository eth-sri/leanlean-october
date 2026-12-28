module

public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates

@[expose] public section

namespace OAI

open MulChar AddChar Filter

noncomputable section

open Finset Complex

namespace IdealGaussCRT

variable {T R S : Type*} [CommRing T] [CommRing R] [CommRing S]

section
variable (e : T ≃+* R × S) (ψ : AddChar T ℂ)

def leftAddChar : AddChar R ℂ where
  toFun z := ψ (e.symm (z, 0))
  map_zero_eq_one' := by
    change ψ (e.symm (0 : R × S)) = 1
    simp
  map_add_eq_mul' z w := by
    change ψ (e.symm (z + w, 0)) = ψ (e.symm (z, 0)) * ψ (e.symm (w, 0))
    rw [show (z + w, (0 : S)) = (z, 0) + (w, 0) by simp,
      map_add, AddChar.map_add_eq_mul]

def rightAddChar : AddChar S ℂ where
  toFun z := ψ (e.symm (0, z))
  map_zero_eq_one' := by
    change ψ (e.symm (0 : R × S)) = 1
    simp
  map_add_eq_mul' z w := by
    change ψ (e.symm (0, z + w)) = ψ (e.symm (0, z)) * ψ (e.symm (0, w))
    rw [show ((0 : R), z + w) = (0, z) + (0, w) by simp,
      map_add, AddChar.map_add_eq_mul]

theorem addChar_crt_factor (x) :
    ψ x = leftAddChar e ψ (e x).1 * rightAddChar e ψ (e x).2 := by
  let z := e x
  calc
    _ = ψ (e.symm z) := by simp [z]
    _ = ψ (e.symm (z.1, 0) + e.symm (0, z.2)) := by rw [← map_add, show (z.1, 0) + (0, z.2) = z by simp]
    _ = _ := by rw [AddChar.map_add_eq_mul]; rfl

end

variable {A : Type*} [CommRing A]

section
variable (I : Ideal A)

theorem gauss_sum_ideal_crt (J) (h : IsCoprime I J)
    [Fintype (A ⧸ I * J)] [Fintype (A ⧸ I)] [Fintype (A ⧸ J)]
    (χI : MulChar (A ⧸ I) ℂ) (χJ : MulChar (A ⧸ J) ℂ)
    (ψ : AddChar (A ⧸ I * J) ℂ) :
    ∑ x : A ⧸ I * J,
      χI (Ideal.Quotient.factor (Ideal.mul_le_left : I * J ≤ I) x) *
      χJ (Ideal.Quotient.factor (Ideal.mul_le_right : I * J ≤ J) x) * ψ x =
      gaussSum χI (leftAddChar (Ideal.quotientMulEquivQuotientProd I J h) ψ) *
      gaussSum χJ (rightAddChar (Ideal.quotientMulEquivQuotientProd I J h) ψ) := by
  let e := Ideal.quotientMulEquivQuotientProd I J h
  convert show ∑ x : A ⧸ I * J, χI (e x).1 * χJ (e x).2 * ψ x = gaussSum χI (leftAddChar e ψ) * gaussSum χJ (rightAddChar e ψ) by
      simp_rw [addChar_crt_factor e ψ]
      let F : (A ⧸ I) × A ⧸ J → ℂ := fun z =>
        χI z.1 * χJ z.2 * leftAddChar e ψ z.1 * rightAddChar e ψ z.2
      calc
        _ =
            ∑ x : A ⧸ I * J, F (e x) := by grind
        _ = _ := Equiv.sum_comp e.toEquiv F
        _ = _ := Fintype.sum_prod_type F
        _ = _ := by
          simp only [F, gaussSum]
          rw [Finset.sum_mul_sum]
          grind using 1
  congr 1
  ext x
  simp only [e, Ideal.quotientMulEquivQuotientProd_fst,
    Ideal.quotientMulEquivQuotientProd_snd]

noncomputable def quotientAddChar (ψ : AddChar A ℂ)
    (hper : ∀ a : A, a ∈ I → ψ a = 1) : AddChar (A ⧸ I) ℂ where
  toFun := fun x => Quotient.liftOn' x ψ (by
    intro a b hab
    have hsub : a - b ∈ I := I.quotientRel_def.mp hab
    have h := ψ.map_add_eq_mul (a - b) b
    rw [sub_add_cancel] at h
    grind)
  map_zero_eq_one' := by
    change ψ 0 = 1
    exact AddChar.map_zero_eq_one ψ
  map_add_eq_mul' := by
    intro x y
    refine Quotient.inductionOn₂' x y ?_
    intro a b
    exact AddChar.map_add_eq_mul ψ a b

@[simp] theorem quotientAddChar_mk (ψ : AddChar A ℂ)
    (hper : ∀ a : A, a ∈ I → ψ a = 1) (a : A) :
    quotientAddChar I ψ hper (Ideal.Quotient.mk I a) = ψ a := rfl

end

theorem principal_coprime_of_bezout
    {a b u v : A} (h : u * a + v * b = 1) :
    IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, by ring⟩, v * b, Ideal.mem_span_singleton.mpr ⟨v, by ring⟩, h⟩

theorem bezout_of_principal_coprime
    {a b : A} (h : IsCoprime (Ideal.span {a}) (Ideal.span {b})) :
    ∃ u v : A, u * a + v * b = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨u, v, ?_⟩
  grind

section
variable (ι : A →+* ℂ) (ψ : AddChar ℂ ℂ) (lam : ℂ)

section
variable (c : A)

noncomputable def rawTraceChar : AddChar A ℂ where
  toFun x := ψ (ι x / (ι c * lam))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, add_div, AddChar.map_add_eq_mul]

theorem rawTraceChar_period
    (hc : ι c ≠ 0) (hlam : lam ≠ 0)
    (hbase : ∀ x, ψ (ι x / lam) = 1)
    (x) (hx : x ∈ Ideal.span {c}) :
    rawTraceChar ι ψ lam c x = 1 := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy]
  change ψ _ = 1
  grind

section
variable (hc : ι c ≠ 0) (hlam : lam ≠ 0) (hbase : ∀ x : A, ψ (ι x / lam) = 1)

noncomputable def traceModChar  :=
  quotientAddChar (Ideal.span {c}) (rawTraceChar ι ψ lam c)
    (rawTraceChar_period ι ψ lam c hc hlam hbase)

@[simp] theorem traceModChar_mk (x : A) :
    traceModChar ι ψ lam c hc hlam hbase
      (Ideal.Quotient.mk (Ideal.span {c}) x) =
      ψ (ι x / (ι c * lam)) := rfl

end

end

noncomputable def traceProdChar (a b : A)
    (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
    (hbase : ∀ x : A, ψ (ι x / lam) = 1) :
    AddChar (A ⧸ (Ideal.span {a}) * (Ideal.span {b})) ℂ :=
  quotientAddChar ((Ideal.span {a}) * (Ideal.span {b}))
    (rawTraceChar ι ψ lam (a * b)) (by
      intro x hx
      have hx' : x ∈ Ideal.span {a * b} := by
        simpa only [Ideal.span_singleton_mul_span_singleton] using hx
      exact rawTraceChar_period ι ψ lam (a * b)
        (by grind)
        hlam hbase x hx')

@[simp] theorem traceProdChar_mk (a b : A)
    (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
    (hbase : ∀ x : A, ψ (ι x / lam) = 1) (x : A) :
    traceProdChar ι ψ lam a b ha hb hlam hbase
      (Ideal.Quotient.mk (Ideal.span {a} * Ideal.span {b}) x) =
      ψ (ι x / (ι (a * b) * lam)) := rfl

end

variable {a b u v : A}

theorem bezout_inverse_left (hbez : u * a + v * b = 1) :
    Ideal.Quotient.mk (Ideal.span {a}) b *
      Ideal.Quotient.mk (Ideal.span {a}) v = 1 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨-u, ?_⟩
  grind

theorem gauss_shift_bezout_left [Fintype (A ⧸ Ideal.span {a})]
    (hbez : u * a + v * b = 1)
    (χ : MulChar (A ⧸ Ideal.span {a}) ℂ)
    (ψ : AddChar (A ⧸ Ideal.span {a}) ℂ) :
    gaussSum χ (ψ.mulShift (Ideal.Quotient.mk (Ideal.span {a}) v)) =
      χ (Ideal.Quotient.mk (Ideal.span {a}) b) * gaussSum χ ψ := by
  let mb := Ideal.Quotient.mk (Ideal.span {a}) b
  let mv := Ideal.Quotient.mk (Ideal.span {a}) v
  have hprod : mb * mv = 1 := bezout_inverse_left hbez
  have hχ : χ mb * χ mv = 1 := by rw [← map_mul, hprod, map_one]
  calc
    _ =
        χ mb * χ mv * gaussSum χ (ψ.mulShift mv) := by rw [hχ, one_mul]
    _ = χ mb * (χ mv * gaussSum χ (ψ.mulShift mv)) := by ring
    _ = χ mb * gaussSum χ ψ := by rw [show χ mv * gaussSum χ (ψ.mulShift mv) = gaussSum χ ψ by simpa  using gaussSum_mulShift χ ψ (IsUnit.of_mul_eq_one_right mb hprod).unit]

theorem gauss_shift_bezout_right [Fintype (A ⧸ Ideal.span {b})]
    (hbez : u * a + v * b = 1)
    (χ : MulChar (A ⧸ Ideal.span {b}) ℂ)
    (ψ : AddChar (A ⧸ Ideal.span {b}) ℂ) :
    gaussSum χ (ψ.mulShift (Ideal.Quotient.mk (Ideal.span {b}) u)) =
      χ (Ideal.Quotient.mk (Ideal.span {b}) a) * gaussSum χ ψ := by
  let ma := Ideal.Quotient.mk (Ideal.span {b}) a
  let mu := Ideal.Quotient.mk (Ideal.span {b}) u
  have hprod : ma * mu = 1 := by
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨-v, ?_⟩
      grind
  have hχ : χ ma * χ mu = 1 := by rw [← map_mul, hprod, map_one]
  calc
    _ =
        χ ma * χ mu * gaussSum χ (ψ.mulShift mu) := by rw [hχ, one_mul]
    _ = χ ma * (χ mu * gaussSum χ (ψ.mulShift mu)) := by ring
    _ = χ ma * gaussSum χ ψ := by rw [show χ mu * gaussSum χ (ψ.mulShift mu) = gaussSum χ ψ by simpa  using gaussSum_mulShift χ ψ (IsUnit.of_mul_eq_one_right ma hprod).unit]
