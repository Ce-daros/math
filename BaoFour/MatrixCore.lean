import Mathlib
import BaoFour.Basic
import BaoFour.ProofCore

namespace BaoFour

/-!
A polynomial certificate for the determinant bound in terms of the
nonnegative diagonal entries and a principal two-by-two minor.
-/

lemma weighted_cross_certificate {a b c x y z : ℝ} :
    c * (a * z ^ 2 + b * y ^ 2 + c * x ^ 2 - 2 * x * y * z) =
      (c * x - y * z) ^ 2 + z ^ 2 * (a * c - y ^ 2) + b * c * y ^ 2 := by
  ring

lemma weighted_cross_nonneg {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : y ^ 2 ≤ a * c) :
    2 * x * y * z ≤ a * z ^ 2 + b * y ^ 2 + c * x ^ 2 := by
  by_cases hcz : c = 0
  · have hy0 : y = 0 := by
      have : y ^ 2 ≤ 0 := by simpa [hcz] using hy
      nlinarith
    have haz : 0 ≤ a * z ^ 2 := mul_nonneg ha (sq_nonneg _)
    simpa [hcz, hy0] using haz
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
    have hsquare : 0 ≤ (c * x - y * z) ^ 2 := sq_nonneg _
    have hminor : 0 ≤ z ^ 2 * (a * c - y ^ 2) := by
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hby : 0 ≤ b * c * y ^ 2 := by
      exact mul_nonneg (mul_nonneg hb hc) (sq_nonneg _)
    have hnon : 0 ≤ c * (a * z ^ 2 + b * y ^ 2 + c * x ^ 2 - 2 * x * y * z) := by
      rw [weighted_cross_certificate]
      exact add_nonneg (add_nonneg hsquare hminor) hby
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnon hcp)

lemma det_symm_three_formula (a b c x y z : ℝ) :
    (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det =
      a * b * c - (a * z ^ 2 + b * y ^ 2 + c * x ^ 2 - 2 * x * y * z) := by
  rw [Matrix.det_fin_three]
  change a * b * c - a * z * z - x * x * c + x * z * y + y * x * z - y * b * y = _
  ring

lemma det_symm_three_le_diag_prod {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : y ^ 2 ≤ a * c) :
    (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det ≤ a * b * c := by
  rw [det_symm_three_formula]
  have hcross : 2 * x * y * z ≤ a * z ^ 2 + b * y ^ 2 + c * x ^ 2 :=
    weighted_cross_nonneg ha hb hc hy
  nlinarith

lemma det_symm_three_le_eight {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hy : y ^ 2 ≤ a * c) (hs : a + b + c ≤ 6) :
    (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det ≤ 8 := by
  have hdet :
      (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det ≤ a * b * c :=
    det_symm_three_le_diag_prod ha hb hc hy
  have hprod : a * b * c ≤ 8 := mul_le_eight_of_sum_le_six ha hb hc hs
  exact hdet.trans hprod

lemma six_mul_det_symm_three_le_48 {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hy : y ^ 2 ≤ a * c) (hs : a + b + c ≤ 6) :
    6 * (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det ≤ 48 := by
  have h := det_symm_three_le_eight (x := x) (z := z) ha hb hc hy hs
  nlinarith

lemma det_symm_three_eq_eight_iff {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hy : y ^ 2 ≤ a * c) (hs : a + b + c ≤ 6) :
    (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det = 8 ↔
      a = 2 ∧ b = 2 ∧ c = 2 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro hdet
    have hle := det_symm_three_le_diag_prod (x := x) (z := z) ha hb hc hy
    rw [hdet] at hle
    have hprod := le_antisymm (mul_le_eight_of_sum_le_six ha hb hc hs) hle
    obtain ⟨rfl, rfl, rfl⟩ := amgm_equality_of_sum_le_six ha hb hc hs hprod
    rw [det_symm_three_formula] at hdet
    have hgap : 2 * z ^ 2 + 2 * y ^ 2 + 2 * x ^ 2 - 2 * x * y * z = 0 := by
      linarith
    have hcert := weighted_cross_certificate (a := 2) (b := 2) (c := 2)
      (x := x) (y := y) (z := z)
    rw [hgap, mul_zero] at hcert
    have hzterm : 0 ≤ z ^ 2 * (2 * 2 - y ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)
    have hyzero : y = 0 := by
      nlinarith only [hcert, hzterm, sq_nonneg (2 * x - y * z)]
    rw [hyzero] at hgap
    have hxzero : x = 0 := by nlinarith only [hgap, sq_nonneg z]
    have hzzero : z = 0 := by nlinarith only [hgap, sq_nonneg x]
    exact ⟨rfl, rfl, rfl, hxzero, hyzero, hzzero⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    norm_num [det_symm_three_formula]

/-! A diagonal specialisation, useful when the covariance matrix has already
been diagonalised. -/

lemma det_diagonal_three_le_eight {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 6) :
    (Matrix.diagonal ![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ).det ≤ 8 := by
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  simpa [mul_assoc] using (mul_le_eight_of_sum_le_six ha hb hc hs)

end BaoFour
