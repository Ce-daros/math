import Mathlib

namespace BaoFour

open scoped BigOperators

/-! Centering six real coordinates.  These lemmas package the elementary
finite-dimensional Gram/Cauchy--Schwarz facts used by the global bound.
-/

noncomputable def centered6 (f : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  f i - (∑ j, f j) / 6

lemma centered6_sum_zero (f : Fin 6 → ℝ) :
    (∑ i, centered6 f i) = 0 := by
  simp [centered6]
  ring

lemma centered6_cauchy (f g : Fin 6 → ℝ) :
    (∑ i, centered6 f i * centered6 g i) ^ 2 ≤
      (∑ i, centered6 f i ^ 2) * ∑ i, centered6 g i ^ 2 := by
  exact
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
      (fun i => centered6 f i) (fun i => centered6 g i))

lemma centered6_sum_mul (f g : Fin 6 → ℝ) :
    (∑ i, centered6 f i * centered6 g i) =
      (∑ i, f i * g i) - (∑ i, f i) * (∑ i, g i) / 6 := by
  let m := (∑ i, f i) / 6
  let n := (∑ i, g i) / 6
  change (∑ i, (f i - m) * (g i - n)) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [m, n]
  ring

lemma centered6_sum_sq (f : Fin 6 → ℝ) :
    (∑ i, centered6 f i ^ 2) =
      (∑ i, f i ^ 2) - (∑ i, f i) ^ 2 / 6 := by
  simpa only [pow_two] using centered6_sum_mul f f

end BaoFour
