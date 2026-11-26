import Mathlib

/-! The two equilateral triples in the two-dimensional complement of a
centered six-point tight frame. -/

namespace BaoFour

open Polynomial
open scoped BigOperators ComplexConjugate

private noncomputable def phasePolynomial (z : Fin 6 → ℂ) : ℂ[X] :=
  ∏ i, (X - C (z i))
private def elem2 (a b c d e f : ℂ) : ℂ :=
  a * b + a * c + a * d + a * e +
  a * f + b * c + b * d + b * e +
  b * f + c * d + c * e + c * f +
  d * e + d * f + e * f

private def elem3 (a b c d e f : ℂ) : ℂ :=
  a * b * c + a * b * d + a * b * e + a * b * f +
  a * c * d + a * c * e + a * c * f + a * d * e +
  a * d * f + a * e * f + b * c * d + b * c * e +
  b * c * f + b * d * e + b * d * f + b * e * f +
  c * d * e + c * d * f + c * e * f + d * e * f

private def elem4 (a b c d e f : ℂ) : ℂ :=
  a * b * c * d + a * b * c * e + a * b * c * f + a * b * d * e +
  a * b * d * f + a * b * e * f + a * c * d * e + a * c * d * f +
  a * c * e * f + a * d * e * f + b * c * d * e + b * c * d * f +
  b * c * e * f + b * d * e * f + c * d * e * f

private def elem5 (a b c d e f : ℂ) : ℂ :=
  a * b * c * d * e + a * b * c * d * f + a * b * c * e * f + a * b * d * e * f +
  a * c * d * e * f + b * c * d * e * f

private def elem6 (a b c d e f : ℂ) : ℂ :=
  a * b * c * d * e * f

private lemma phasePolynomial_expand (z : Fin 6 → ℂ) :
    let a := z 0; let b := z 1; let c := z 2
    let d := z 3; let e := z 4; let f := z 5
    phasePolynomial z = X ^ 6 - C (a + b + c + d + e + f) * X ^ 5 +
      C (elem2 a b c d e f) * X ^ 4 - C (elem3 a b c d e f) * X ^ 3 +
      C (elem4 a b c d e f) * X ^ 2 - C (elem5 a b c d e f) * X +
      C (elem6 a b c d e f) := by
  norm_num [phasePolynomial, Fin.prod_univ_succ, elem2, elem3, elem4, elem5, elem6, map_add, map_mul]
  ring

private lemma elem2_twice (a b c d e f : ℂ) :
    2 * elem2 a b c d e f =
      (a + b + c + d + e + f) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  unfold elem2
  ring

private lemma elem5_reciprocal {a b c d e f : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    elem5 a b c d e f = elem6 a b c d e f * (a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ + e⁻¹ + f⁻¹) := by
  unfold elem5 elem6
  field_simp
  ring

private lemma elem4_reciprocal {a b c d e f : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    elem4 a b c d e f = elem6 a b c d e f * elem2 a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ := by
  unfold elem4 elem6 elem2
  field_simp
  ring

private lemma phasePolynomial_sparse (z : Fin 6 → ℂ)
    (hunit : ∀ i, ‖z i‖ = 1) (hfirst : ∑ i, z i = 0) (hsecond : ∑ i, (z i) ^ 2 = 0) :
    ∃ A B : ℂ, phasePolynomial z = X ^ 6 - C A * X ^ 3 + C B := by
  let a := z 0; let b := z 1; let c := z 2
  let d := z 3; let e := z 4; let f := z 5
  have hn (i : Fin 6) : z i ≠ 0 := by
    intro h
    simpa [h] using hunit i
  have hsum (g : Fin 6 → ℂ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum] at hfirst hsecond
  change a + b + c + d + e + f = 0 at hfirst
  change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 0 at hsecond
  have haInv : conj a = a⁻¹ := (Complex.inv_eq_conj (hunit 0)).symm
  have hbInv : conj b = b⁻¹ := (Complex.inv_eq_conj (hunit 1)).symm
  have hcInv : conj c = c⁻¹ := (Complex.inv_eq_conj (hunit 2)).symm
  have hdInv : conj d = d⁻¹ := (Complex.inv_eq_conj (hunit 3)).symm
  have heInv : conj e = e⁻¹ := (Complex.inv_eq_conj (hunit 4)).symm
  have hfInv : conj f = f⁻¹ := (Complex.inv_eq_conj (hunit 5)).symm
  have hone : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ + e⁻¹ + f⁻¹ = 0 := by
    have h := congrArg (starRingEnd ℂ) hfirst
    simpa only [map_zero, map_add, haInv, hbInv, hcInv, hdInv, heInv, hfInv] using h
  have helem2 : elem2 a b c d e f = 0 := by
    have h := elem2_twice a b c d e f
    rw [hfirst, hsecond] at h
    linear_combination h / 2
  have htwo : elem2 a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ = 0 := by
    have h := congrArg (starRingEnd ℂ) helem2
    simpa only [elem2, map_zero, map_add, map_mul, haInv, hbInv, hcInv, hdInv, heInv, hfInv] using h
  have helem4 := elem4_reciprocal (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hn 5)
  have helem5 := elem5_reciprocal (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hn 5)
  change elem4 a b c d e f = elem6 a b c d e f * elem2 a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ at helem4
  change elem5 a b c d e f = elem6 a b c d e f * (a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ + e⁻¹ + f⁻¹) at helem5
  refine ⟨elem3 a b c d e f, elem6 a b c d e f, ?_⟩
  have h := phasePolynomial_expand z
  change phasePolynomial z = X ^ 6 - C (a + b + c + d + e + f) * X ^ 5 +
    C (elem2 a b c d e f) * X ^ 4 - C (elem3 a b c d e f) * X ^ 3 +
    C (elem4 a b c d e f) * X ^ 2 - C (elem5 a b c d e f) * X + C (elem6 a b c d e f) at h
  simpa [hfirst, helem2, helem4, helem5, hone, htwo] using h

private lemma phasePolynomial_cube_factors (z : Fin 6 → ℂ)
    (hunit : ∀ i, ‖z i‖ = 1) (hfirst : ∑ i, z i = 0) (hsecond : ∑ i, (z i) ^ 2 = 0) :
    ∃ b : ℂ, phasePolynomial z = (X ^ 3 - C (z 0 ^ 3)) * (X ^ 3 - C (b ^ 3)) := by
  obtain ⟨A, B, hp⟩ := phasePolynomial_sparse z hunit hfirst hsecond
  let a := z 0
  have hroot : (phasePolynomial z).eval a = 0 := by
    simp only [phasePolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self a)
  rw [hp] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hroot
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (A - a ^ 3) (by decide : 0 < 3)
  refine ⟨b, ?_⟩
  have hsum : a ^ 3 + b ^ 3 = A := by rw [hb]; ring
  have hprod : a ^ 3 * b ^ 3 = B := by
    rw [hb]
    linear_combination -hroot
  calc
    phasePolynomial z = X ^ 6 - C (a ^ 3 + b ^ 3) * X ^ 3 + C (a ^ 3 * b ^ 3) := by
      rw [hsum, hprod, hp]
    _ = (X ^ 3 - C (a ^ 3)) * (X ^ 3 - C (b ^ 3)) := by
      simp only [map_add, map_mul]
      ring

private lemma cube_split (a : ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    X ^ 3 - C (a ^ 3) =
      (X - C a) * (X - C (a * ω)) * (X - C (a * ω ^ 2)) := by
  have hω1 := hω.pow_eq_one
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hω.ne_one (by decide)))
  let w := C ω
  let u := C a
  have h1 : w ^ 3 - 1 = 0 := by
    have h := congrArg C hω1
    simpa only [map_pow, map_one, sub_eq_zero] using h
  have h2 : w ^ 2 + w + 1 = 0 := by
    have h := congrArg C hω2
    simpa only [map_add, map_pow, map_one, map_zero] using h
  simp only [map_mul, map_pow]
  change X ^ 3 - u ^ 3 = (X - u) * (X - u * w) * (X - u * w ^ 2)
  linear_combination (X ^ 2 * u - X * u ^ 2) * h2 + (u ^ 3 - X * u ^ 2) * h1

/-- Six unit phases whose first and second power sums vanish split, with
multiplicity, into two equilateral triples. -/
theorem six_unit_phases_split (z : Fin 6 → ℂ)
    (hunit : ∀ i, ‖z i‖ = 1) (hfirst : ∑ i, z i = 0) (hsecond : ∑ i, (z i) ^ 2 = 0) :
    ∃ a b ω : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ IsPrimitiveRoot ω 3 ∧
      ((List.ofFn z : List ℂ) : Multiset ℂ) =
        ([a, a * ω, a * ω ^ 2, b, b * ω, b * ω ^ 2] : List ℂ) := by
  obtain ⟨b, hbinom⟩ := phasePolynomial_cube_factors z hunit hfirst hsecond
  let a := z 0
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [cube_split a hω, cube_split b hω] at hbinom
  let roots : List ℂ := [a, a * ω, a * ω ^ 2, b, b * ω, b * ω ^ 2]
  have hleft : phasePolynomial z = (((List.ofFn z : List ℂ) : Multiset ℂ).map
      (fun t ↦ X - C t)).prod := by
    simp [phasePolynomial, List.ofFn_succ, Fin.prod_univ_succ]
  have hright : phasePolynomial z = ((roots : Multiset ℂ).map (fun t ↦ X - C t)).prod := by
    simpa [roots, mul_assoc] using hbinom
  have hmultiset : ((List.ofFn z : List ℂ) : Multiset ℂ) = roots := by
    have h := congrArg Polynomial.roots (hleft.symm.trans hright)
    simpa only [roots_multiset_prod_X_sub_C] using h
  have hbMem : b ∈ List.ofFn z := by
    have hmem : b ∈ (List.ofFn z : Multiset ℂ) := by
      rw [hmultiset]
      simp [roots]
    exact hmem
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hbMem
  exact ⟨a, b, ω, hunit 0, hi ▸ hunit i, hω, hmultiset⟩

end BaoFour
