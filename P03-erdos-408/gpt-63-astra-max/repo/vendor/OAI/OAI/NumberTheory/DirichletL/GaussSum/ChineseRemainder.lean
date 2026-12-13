module

public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates

@[expose] public noncomputable section

namespace OAI.IdealGaussCRT
open AddChar
open scoped Topology Classical
variable {T R S : Type*} [CommRing T] [CommRing R] [CommRing S]

section
variable (e : T ≃+* R × S) (ψ : AddChar T ℂ)

def leftAddChar : AddChar R ℂ where
  toFun z := ψ <| e.symm (z, 0)
  map_zero_eq_one' := by
    change ψ (e.symm (0 : R × S)) = 1
    rw [map_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' z w := by
    change ψ (e.symm (z + w, 0)) = ψ (e.symm (z, 0)) * ψ (e.symm (w, 0))
    rw [show (z + w, (0 : S)) = (z, 0) + (w, 0) by ext <;> simp,
      map_add, AddChar.map_add_eq_mul]

def rightAddChar : AddChar S ℂ where
  toFun z := ψ <| e.symm (0, z)
  map_zero_eq_one' := by
    change ψ (e.symm (0 : R × S)) = 1
    rw [map_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' z w := by
    change ψ (e.symm (0, z + w)) = ψ (e.symm (0, z)) * ψ (e.symm (0, w))
    rw [show ((0 : R), z + w) = (0, z) + (0, w) by ext <;> simp,
      map_add, AddChar.map_add_eq_mul]

theorem addChar_crt_factor (x : T) :
    ψ x = leftAddChar e ψ (e x).1 * rightAddChar e ψ (e x).2 := by
  let z := e x
  calc
    _ = ψ (e.symm z) := by simp [z]
    _ = ψ (e.symm (z.1, 0) + e.symm (0, z.2)) := by rw [← map_add, show (z.1, (0 : S)) + ((0 : R), z.2) = z by ext <;> simp]
  rw [AddChar.map_add_eq_mul]; rfl

end

theorem gauss_sum_crt [Fintype T] [Fintype R] [Fintype S]
    (e : T ≃+* R × S) (χR : MulChar R ℂ) (χS : MulChar S ℂ)
    (ψ : AddChar T ℂ) :
    (∑ x : T, χR (e x).1 * χS (e x).2 * ψ x) =
      gaussSum χR (leftAddChar e ψ) * gaussSum χS (rightAddChar e ψ) := by
  simp_rw [addChar_crt_factor e ψ]
  let F : R × S → ℂ := fun z =>
    χR z.1 * χS z.2 * leftAddChar e ψ z.1 * rightAddChar e ψ z.2
  calc
    _ = ∑ z : R × S, F z :=
      Eq.trans (by congr 1; ext x; simp [F]; ring) <| Equiv.sum_comp e.toEquiv F
    _ = gaussSum χR (leftAddChar e ψ) * gaussSum χS (rightAddChar e ψ) :=
      Eq.trans (Fintype.sum_prod_type F) <| by
      simp only [F, gaussSum]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro w hw
      ring

variable {A : Type*} [CommRing A]

theorem gauss_sum_ideal_crt (I J : Ideal A) (h : IsCoprime I J)
    [Fintype <| A ⧸ I * J] [Fintype <| A ⧸ I] [Fintype <| A ⧸ J]
    (χI : MulChar (A ⧸ I) ℂ) (χJ : MulChar (A ⧸ J) ℂ)
    (ψ : AddChar (A ⧸ I * J) ℂ) :
    (∑ x : A ⧸ I * J,
      χI (Ideal.Quotient.factor (Ideal.mul_le_left : I * J ≤ I) x) *
      χJ (Ideal.Quotient.factor (Ideal.mul_le_right : I * J ≤ J) x) * ψ x) =
      gaussSum χI (leftAddChar (Ideal.quotientMulEquivQuotientProd I J h) ψ) *
      gaussSum χJ (rightAddChar (Ideal.quotientMulEquivQuotientProd I J h) ψ) := by
  let e := Ideal.quotientMulEquivQuotientProd I J h
  convert gauss_sum_crt e χI χJ ψ using 1
  congr 1
  ext x
  simp only [e, Ideal.quotientMulEquivQuotientProd_fst,
    Ideal.quotientMulEquivQuotientProd_snd]

section
variable (I : Ideal A) (ψ : AddChar A ℂ) (hper : ∀ a : A, a ∈ I → ψ a = 1)

noncomputable def quotientAddChar : AddChar (A ⧸ I) ℂ where
  toFun := fun x => Quotient.liftOn' x ψ <| by
    intro a b hab
    have hsub : a - b ∈ I := I.quotientRel_def.mp hab
    have h := ψ.map_add_eq_mul (a - b) b
    rw [sub_add_cancel] at h
    rw [hper _ hsub, one_mul] at h
    exact h
  map_zero_eq_one' := by
    change ψ 0 = 1
    exact AddChar.map_zero_eq_one ψ
  map_add_eq_mul' := by
    intro x y
    refine Quotient.inductionOn₂' x y ?_
    intro a b
    exact AddChar.map_add_eq_mul ψ a b

@[simp] theorem quotientAddChar_mk (a : A) :
    quotientAddChar I ψ hper (Ideal.Quotient.mk I a) = ψ a := rfl

end

theorem principal_coprime_of_bezout {a b u v : A} (h : u * a + v * b = 1) :
    IsCoprime ⟮a⟯ ⟮b⟯ := by
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨u * a, ?_, v * b, ?_, h⟩
  · exact Ideal.mem_span_singleton.mpr ⟨u, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨v, by ring⟩

theorem bezout_of_principal_coprime
    {a b : A} (h : IsCoprime ⟮a⟯ ⟮b⟯) :
    ∃ u v : A, u * a + v * b = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨u, v, ?_⟩
  rw [hu, hv] at hxy
  convert hxy using 1; ring

section
variable {a b u v : A} (hbez : u * a + v * b = 1)

theorem crt_left_inverse_coordinate (x : A) :
    (Ideal.quotientMulEquivQuotientProd
      ⟮a⟯ ⟮b⟯
      <| principal_coprime_of_bezout hbez).symm
        (Ideal.Quotient.mk ⟮a⟯ x, 0) =
      Ideal.Quotient.mk (⟮a⟯ * ⟮b⟯) (x * v * b) := by
  let I := ⟮a⟯
  let J := ⟮b⟯
  let e := Ideal.quotientMulEquivQuotientProd I J
    <| principal_coprime_of_bezout hbez
  apply e.injective
  apply Prod.ext
  · change (e <| e.symm (Ideal.Quotient.mk I x, 0)).1 =
      (e <| Ideal.Quotient.mk (I * J) <| x * v * b).1
    rw [e.apply_symm_apply]
    simp only [e, Ideal.quotientMulEquivQuotientProd_fst,
      Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨x * u, ?_⟩
    trans x * (u * a + v * b) - x * v * b
    · rw [hbez]; ring
    · ring
  · change (e <| e.symm (Ideal.Quotient.mk I x, 0)).2 =
      (e <| Ideal.Quotient.mk (I * J) <| x * v * b).2
    rw [e.apply_symm_apply]
    simp only [e, Ideal.quotientMulEquivQuotientProd_snd,
      Ideal.Quotient.factor_mk]
    symm
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    exact Ideal.mem_span_singleton.mpr ⟨x * v, by ring⟩

theorem crt_right_inverse_coordinate (y : A) :
    (Ideal.quotientMulEquivQuotientProd
      ⟮a⟯ ⟮b⟯
      <| principal_coprime_of_bezout hbez).symm
        (0, Ideal.Quotient.mk ⟮b⟯ y) =
      Ideal.Quotient.mk (⟮a⟯ * ⟮b⟯) (y * u * a) := by
  let I := ⟮a⟯
  let J := ⟮b⟯
  let e := Ideal.quotientMulEquivQuotientProd I J
    <| principal_coprime_of_bezout hbez
  apply e.injective
  apply Prod.ext
  · change (e <| e.symm (0, Ideal.Quotient.mk J y)).1 =
      (e <| Ideal.Quotient.mk (I * J) <| y * u * a).1
    rw [e.apply_symm_apply]
    simp only [e, Ideal.quotientMulEquivQuotientProd_fst,
      Ideal.Quotient.factor_mk]
    symm
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    exact Ideal.mem_span_singleton.mpr ⟨y * u, by ring⟩
  · change (e <| e.symm (0, Ideal.Quotient.mk J y)).2 =
      (e <| Ideal.Quotient.mk (I * J) <| y * u * a).2
    rw [e.apply_symm_apply]
    simp only [e, Ideal.quotientMulEquivQuotientProd_snd,
      Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨y * v, ?_⟩
    trans y * (u * a + v * b) - y * u * a
    · rw [hbez]; ring
    · ring

end

section
variable (ι : A →+* ℂ) (ψ : AddChar ℂ ℂ) (lam : ℂ)

section
variable (c : A)

noncomputable def rawTraceChar : AddChar A ℂ where
  toFun x := ψ <| ι x / (ι c * lam)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, add_div, AddChar.map_add_eq_mul]

variable (hc : ι c ≠ 0) (hlam : lam ≠ 0) (hbase : ∀ x : A, ψ (ι x / lam) = 1)
include hc hlam hbase

theorem rawTraceChar_period (x : A) (hx : x ∈ ⟮c⟯) :
    rawTraceChar ι ψ lam c x = 1 := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy]
  change ψ (ι (c * y) / (ι c * lam)) = 1
  grind

noncomputable def traceModChar :
    AddChar (A ⧸ ⟮c⟯) ℂ :=
  quotientAddChar ⟮c⟯ (rawTraceChar ι ψ lam c)
    <| rawTraceChar_period ι ψ lam c hc hlam hbase

@[simp] theorem traceModChar_mk (x : A) :
    traceModChar ι ψ lam c hc hlam hbase
      (Ideal.Quotient.mk ⟮c⟯ x) =
      ψ (ι x / (ι c * lam)) := rfl

end

section
variable (a b : A) (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
  (hbase : ∀ x : A, ψ (ι x / lam) = 1)

noncomputable def traceProdChar :
    AddChar (A ⧸ ⟮a⟯ * ⟮b⟯) ℂ :=
  quotientAddChar (⟮a⟯ * ⟮b⟯)
    (rawTraceChar ι ψ lam <| a * b) <| by
      intro x hx
      have hx' : x ∈ ⟮a * b⟯ := by
        simpa only [Ideal.span_singleton_mul_span_singleton] using hx
      exact rawTraceChar_period ι ψ lam (a * b)
        (by simpa only [map_mul] using mul_ne_zero ha hb)
        hlam hbase x hx'

@[simp] theorem traceProdChar_mk (x : A) :
    traceProdChar ι ψ lam a b ha hb hlam hbase
      (Ideal.Quotient.mk (⟮a⟯ * ⟮b⟯) x) =
      ψ (ι x / (ι (a * b) * lam)) := rfl

end

variable {a b u v : A} (hbez : u * a + v * b = 1) (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
  (hbase : ∀ x : A, ψ (ι x / lam) = 1)

theorem leftAddChar_traceProd :
    leftAddChar
      (Ideal.quotientMulEquivQuotientProd ⟮a⟯ ⟮b⟯
        <| principal_coprime_of_bezout hbez)
      (traceProdChar ι ψ lam a b ha hb hlam hbase) =
      (traceModChar ι ψ lam a ha hlam hbase).mulShift
        (Ideal.Quotient.mk ⟮a⟯ v) := by
  ext z
  refine Quotient.inductionOn' z ?_
  intro x
  change traceProdChar ι ψ lam a b ha hb hlam hbase
      (Ideal.quotientMulEquivQuotientProd ⟮a⟯ ⟮b⟯
        (principal_coprime_of_bezout hbez) |>.symm
        (Ideal.Quotient.mk ⟮a⟯ x, 0)) =
    (traceModChar ι ψ lam a ha hlam hbase).mulShift
      (Ideal.Quotient.mk ⟮a⟯ v)
      (Ideal.Quotient.mk ⟮a⟯ x)
  rw [crt_left_inverse_coordinate hbez x]
  simp only [traceProdChar_mk, AddChar.mulShift_apply, ← map_mul,
    traceModChar_mk]
  congr 1
  simp only [map_mul]
  field_simp

theorem rightAddChar_traceProd :
    rightAddChar
      (Ideal.quotientMulEquivQuotientProd ⟮a⟯ ⟮b⟯
        <| principal_coprime_of_bezout hbez)
      (traceProdChar ι ψ lam a b ha hb hlam hbase) =
      (traceModChar ι ψ lam b hb hlam hbase).mulShift
        (Ideal.Quotient.mk ⟮b⟯ u) := by
  ext z
  refine Quotient.inductionOn' z ?_
  intro y
  change traceProdChar ι ψ lam a b ha hb hlam hbase
      (Ideal.quotientMulEquivQuotientProd ⟮a⟯ ⟮b⟯
        (principal_coprime_of_bezout hbez) |>.symm
        (0, Ideal.Quotient.mk ⟮b⟯ y)) =
    (traceModChar ι ψ lam b hb hlam hbase).mulShift
      (Ideal.Quotient.mk ⟮b⟯ u)
      (Ideal.Quotient.mk ⟮b⟯ y)
  rw [crt_right_inverse_coordinate hbez y]
  simp only [traceProdChar_mk, AddChar.mulShift_apply, ← map_mul,
    traceModChar_mk]
  congr 1
  simp only [map_mul]
  field_simp

end

section
variable {a b u v : A}

section
variable (hbez : u * a + v * b = 1)
include hbez

theorem bezout_inverse_left :
    Ideal.Quotient.mk ⟮a⟯ b *
      Ideal.Quotient.mk ⟮a⟯ v = 1 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨-u, ?_⟩
  trans b * v - (u * a + v * b)
  · rw [hbez]
  · ring

theorem bezout_inverse_right :
    Ideal.Quotient.mk ⟮b⟯ a *
      Ideal.Quotient.mk ⟮b⟯ u = 1 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨-v, ?_⟩
  trans a * u - (u * a + v * b)
  · rw [hbez]
  · ring

end

theorem gauss_shift_bezout_left [Fintype <| A ⧸ ⟮a⟯]
    (hbez : u * a + v * b = 1)
    (χ : MulChar (A ⧸ ⟮a⟯) ℂ)
    (ψ : AddChar (A ⧸ ⟮a⟯) ℂ) :
    gaussSum χ (ψ.mulShift <| Ideal.Quotient.mk ⟮a⟯ v) =
      χ (Ideal.Quotient.mk ⟮a⟯ b) * gaussSum χ ψ := by
  let mb := Ideal.Quotient.mk ⟮a⟯ b
  let mv := Ideal.Quotient.mk ⟮a⟯ v
  have hprod := bezout_inverse_left hbez
  have hu := IsUnit.of_mul_eq_one_right mb hprod
  have hχ : χ mb * χ mv = 1 := by rw [← map_mul, hprod, map_one]
  have hshift' : χ mv * gaussSum χ (ψ.mulShift mv) = gaussSum χ ψ := by
    simpa only [hu.unit_spec] using (gaussSum_mulShift χ ψ hu.unit)
  grind

theorem gauss_shift_bezout_right [Fintype <| A ⧸ ⟮b⟯]
    (hbez : u * a + v * b = 1)
    (χ : MulChar (A ⧸ ⟮b⟯) ℂ)
    (ψ : AddChar (A ⧸ ⟮b⟯) ℂ) :
    gaussSum χ (ψ.mulShift <| Ideal.Quotient.mk ⟮b⟯ u) =
      χ (Ideal.Quotient.mk ⟮b⟯ a) * gaussSum χ ψ := by
  let ma := Ideal.Quotient.mk ⟮b⟯ a
  let mu := Ideal.Quotient.mk ⟮b⟯ u
  have hprod := bezout_inverse_right hbez
  have hu := IsUnit.of_mul_eq_one_right ma hprod
  have hχ : χ ma * χ mu = 1 := by rw [← map_mul, hprod, map_one]
  have hshift' : χ mu * gaussSum χ (ψ.mulShift mu) = gaussSum χ ψ := by
    simpa only [hu.unit_spec] using (gaussSum_mulShift χ ψ hu.unit)
  grind

end

variable (ι : A →+* ℂ) (ψ : AddChar ℂ ℂ) (lam : ℂ)

theorem gauss_sum_trace_crt {a b u v : A} (hbez : u * a + v * b = 1)
    [Fintype <| A ⧸ ⟮a⟯ * ⟮b⟯]
    [Fintype <| A ⧸ ⟮a⟯]
    [Fintype <| A ⧸ ⟮b⟯]
    (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
    (hbase : ∀ x : A, ψ (ι x / lam) = 1)
    (χa : MulChar (A ⧸ ⟮a⟯) ℂ)
    (χb : MulChar (A ⧸ ⟮b⟯) ℂ) :
    (∑ x : A ⧸ ⟮a⟯ * ⟮b⟯,
      χa (Ideal.Quotient.factor
        (Ideal.mul_le_left : ⟮a⟯ * ⟮b⟯ ≤ ⟮a⟯) x) *
      χb (Ideal.Quotient.factor
        (Ideal.mul_le_right : ⟮a⟯ * ⟮b⟯ ≤ ⟮b⟯) x) *
      traceProdChar ι ψ lam a b ha hb hlam hbase x) =
      χa (Ideal.Quotient.mk ⟮a⟯ b) *
      χb (Ideal.Quotient.mk ⟮b⟯ a) *
      gaussSum χa (traceModChar ι ψ lam a ha hlam hbase) *
      gaussSum χb (traceModChar ι ψ lam b hb hlam hbase) := by
  have h := gauss_sum_ideal_crt ⟮a⟯ ⟮b⟯
    (principal_coprime_of_bezout hbez) χa χb
    <| traceProdChar ι ψ lam a b ha hb hlam hbase
  rw [leftAddChar_traceProd ι ψ lam hbez ha hb hlam hbase,
      rightAddChar_traceProd ι ψ lam hbez ha hb hlam hbase,
      gauss_shift_bezout_left hbez χa <| traceModChar ι ψ lam a ha hlam hbase,
      gauss_shift_bezout_right hbez χb <| traceModChar ι ψ lam b hb hlam hbase] at h
  grind

theorem gauss_sum_trace_crt_of_coprime (a b : A)
    (hcop : IsCoprime ⟮a⟯ ⟮b⟯)
    [Fintype <| A ⧸ ⟮a⟯ * ⟮b⟯]
    [Fintype <| A ⧸ ⟮a⟯]
    [Fintype <| A ⧸ ⟮b⟯]
    (ha : ι a ≠ 0) (hb : ι b ≠ 0) (hlam : lam ≠ 0)
    (hbase : ∀ x : A, ψ (ι x / lam) = 1)
    (χa : MulChar (A ⧸ ⟮a⟯) ℂ)
    (χb : MulChar (A ⧸ ⟮b⟯) ℂ) :
    (∑ x : A ⧸ ⟮a⟯ * ⟮b⟯,
      χa (Ideal.Quotient.factor
        (Ideal.mul_le_left : ⟮a⟯ * ⟮b⟯ ≤ ⟮a⟯) x) *
      χb (Ideal.Quotient.factor
        (Ideal.mul_le_right : ⟮a⟯ * ⟮b⟯ ≤ ⟮b⟯) x) *
      traceProdChar ι ψ lam a b ha hb hlam hbase x) =
      χa (Ideal.Quotient.mk ⟮a⟯ b) *
      χb (Ideal.Quotient.mk ⟮b⟯ a) *
      gaussSum χa (traceModChar ι ψ lam a ha hlam hbase) *
      gaussSum χb (traceModChar ι ψ lam b hb hlam hbase) := by
  obtain ⟨u, v, hbez⟩ := bezout_of_principal_coprime hcop
  apply gauss_sum_trace_crt <;> assumption

end OAI.IdealGaussCRT
