import Mathlib

namespace BaoFour

/-!
The algebraic core of the orthogonal slice of the centre-symmetric
configuration.  We parameterise `d ∈ [0,1]` by `d = t^12`.  This avoids
fractional powers and leaves only one square-root inequality.
-/

lemma sqrt_three_pos : 0 < Real.sqrt 3 := by
  positivity

lemma sqrt_one_add_two_pow_twelve_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.sqrt 3) * t ^ 4 ≤ Real.sqrt (1 + 2 * t ^ 12) := by
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have ht8 : 0 ≤ t ^ 8 := by positivity
  have ht12 : 0 ≤ t ^ 12 := by positivity
  have hpoly : 3 * t ^ 8 ≤ 1 + 2 * t ^ 12 := by
    have hfac : 0 ≤ (1 - t ^ 4) ^ 2 * (1 + 2 * t ^ 4) := by
      positivity
    nlinarith [hfac]
  have hsqrt : 0 ≤ Real.sqrt (1 + 2 * t ^ 12) := Real.sqrt_nonneg _
  have hsqrt3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsqrt3sq : (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  have hleft : ((Real.sqrt 3) * t ^ 4) ^ 2 = 3 * t ^ 8 := by
    calc
      ((Real.sqrt 3) * t ^ 4) ^ 2 = (Real.sqrt 3) ^ 2 * (t ^ 4) ^ 2 := by ring
      _ = 3 * t ^ 8 := by rw [hsqrt3sq]; ring
  have hright : (Real.sqrt (1 + 2 * t ^ 12)) ^ 2 = 1 + 2 * t ^ 12 := by
    rw [Real.sq_sqrt]
    positivity
  have hsquare : ((Real.sqrt 3) * t ^ 4) ^ 2 ≤
      (Real.sqrt (1 + 2 * t ^ 12)) ^ 2 := by
    rw [hleft, hright]
    exact hpoly
  nlinarith

lemma orthogonal_slice_denominator_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 + Real.sqrt 3) * t ^ 4 ≤
      2 * t ^ 3 + Real.sqrt (1 + 2 * t ^ 12) := by
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hdiff : 0 ≤ 2 * t ^ 3 * (1 - t) := by
    positivity
  have hsqrt := sqrt_one_add_two_pow_twelve_lower ht0 ht1
  nlinarith

lemma orthogonal_slice_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * t ^ 12 /
        (2 * t ^ 3 + Real.sqrt (1 + 2 * t ^ 12)) ^ 3 ≤
      2 / (2 + Real.sqrt 3) ^ 3 := by
  by_cases ht : t = 0
  · simp [ht]
    positivity
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have ht4pos : 0 < t ^ 4 := by positivity
    have hK : 0 < 2 + Real.sqrt 3 := by positivity
    have hden : 0 < 2 * t ^ 3 + Real.sqrt (1 + 2 * t ^ 12) := by
      have : 0 < 2 * t ^ 3 := by positivity
      positivity
    have hlower := orthogonal_slice_denominator_lower ht0 ht1
    have hcube :
        ((2 + Real.sqrt 3) * t ^ 4) ^ 3 ≤
          (2 * t ^ 3 + Real.sqrt (1 + 2 * t ^ 12)) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity) hlower 3
    have hcancel : t ^ 12 > 0 := by positivity
    have hKcube : 0 < (2 + Real.sqrt 3) ^ 3 := by positivity
    field_simp
    nlinarith

end BaoFour
