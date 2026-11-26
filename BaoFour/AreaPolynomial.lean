import BaoFour.Sphericity

/-! A polynomial lower bound for the face-area radical, sharp at the two
positive squared double areas in the regular octahedron. -/

namespace BaoFour

private noncomputable def areaInterpolant (t : ℝ) : ℝ :=
  (171 / 4 - 24 * Real.sqrt 3) +
    (-609 / 16 + 196 / 9 * Real.sqrt 3) * t +
    (89 / 8 - 115 / 18 * Real.sqrt 3) * t ^ 2 +
    (-17 / 16 + 11 / 18 * Real.sqrt 3) * t ^ 3

/-- A degree-four lower approximation to the square root. -/
noncomputable def areaPolynomial (t : ℝ) : ℝ := t * areaInterpolant t

private noncomputable def areaRemainder (u : ℝ) : ℝ :=
  1 / 12 + (-167 / 48 + 37 / 18 * Real.sqrt 3) * u +
    (7 / 12 - 23 / 72 * Real.sqrt 3) * u ^ 2 +
    (17 / 16 - 11 / 18 * Real.sqrt 3) * u ^ 3

private lemma sqrt_three_bounds : (1732 : ℝ) / 1000 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (1733 : ℝ) / 1000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · exact (Real.sqrt_le_iff).2 (by norm_num)

private lemma areaRemainder_pos {u : ℝ} (hu : 0 ≤ u) : 0 < areaRemainder u := by
  obtain ⟨hl, hh⟩ := sqrt_three_bounds
  have h₁ : 0 ≤ (-167 / 48 + 37 / 18 * Real.sqrt 3) := by linarith only [hl]
  have h₂ : 0 ≤ (7 / 12 - 23 / 72 * Real.sqrt 3) := by linarith only [hh]
  have h₃ : 0 ≤ (17 / 16 - 11 / 18 * Real.sqrt 3) := by linarith only [hh]
  unfold areaRemainder
  positivity

private lemma areaPolynomial_certificate (u : ℝ) :
    1 - u * areaInterpolant (u ^ 2) =
      (u - Real.sqrt 3) ^ 2 * (u - 2) ^ 2 * areaRemainder u := by
  have hs : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  unfold areaInterpolant areaRemainder
  linear_combination
    (-1 / 3 + 57 / 4 * u + 1 / 9 * u ^ 2 - 279 / 16 * u ^ 3 +
      49 / 9 * u ^ 4 + 51 / 16 * u ^ 5 - 11 / 9 * u ^ 6 +
      Real.sqrt 3 * (-74 / 9 * u + 19 / 2 * u ^ 2 - 8 / 9 * u ^ 3 -
        17 / 8 * u ^ 4 + 11 / 18 * u ^ 5)) * hs

private lemma sqrt_sub_areaPolynomial {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt t - areaPolynomial t =
      Real.sqrt t * (Real.sqrt t - Real.sqrt 3) ^ 2 * (Real.sqrt t - 2) ^ 2 *
        areaRemainder (Real.sqrt t) := by
  have ht' := Real.sq_sqrt ht
  have h := areaPolynomial_certificate (Real.sqrt t)
  rw [ht'] at h
  unfold areaPolynomial
  linear_combination Real.sqrt t * h + areaInterpolant t * ht'

theorem areaPolynomial_le_sqrt {t : ℝ} (ht : 0 ≤ t) :
    areaPolynomial t ≤ Real.sqrt t := by
  have hrem := (areaRemainder_pos (Real.sqrt_nonneg t)).le
  apply sub_nonneg.mp
  rw [sqrt_sub_areaPolynomial ht]
  positivity

theorem areaPolynomial_eq_sqrt_iff {t : ℝ} (ht : 0 ≤ t) :
    areaPolynomial t = Real.sqrt t ↔ t = 0 ∨ t = 3 ∨ t = 4 := by
  have hrem := (areaRemainder_pos (Real.sqrt_nonneg t)).ne'
  have hsq := Real.sq_sqrt ht
  have hthree : Real.sqrt 3 ^ 2 = 3 := by norm_num
  constructor
  · intro h
    have hzero := sqrt_sub_areaPolynomial ht
    rw [h, sub_self] at hzero
    have hz := mul_eq_zero.mp hzero.symm
    simp only [hrem, or_false, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero] at hz
    rcases hz with (h₀ | h₃) | h₄
    · left
      rw [h₀] at hsq
      simpa using hsq.symm
    · right; left
      rw [h₃] at hsq
      exact hsq.symm.trans hthree
    · right; right
      rw [h₄] at hsq
      nlinarith only [hsq]
  · rintro (rfl | rfl | rfl)
    · simp [areaPolynomial]
    · have h := sqrt_sub_areaPolynomial ht
      simp at h
      linarith only [h]
    · have h := sqrt_sub_areaPolynomial ht
      norm_num at h
      norm_num
      linarith only [h]

theorem areaPolynomial_pos {t : ℝ} (ht : 0 < t) (hle : t ≤ 7) :
    0 < areaPolynomial t := by
  let r := Real.sqrt 3
  let v := t - 3
  let a := 25 / 16 - 8 / 9 * r
  let b := -17 / 16 + 11 / 18 * r
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hl, hh⟩ := sqrt_three_bounds
  change (1732 : ℝ) / 1000 ≤ r at hl
  change r ≤ (1733 : ℝ) / 1000 at hh
  have hb : b ≤ 0 := by dsimp [b]; linarith only [hh]
  have hab : 0 ≤ a + 4 * b := by dsimp [a, b]; linarith only [hl]
  have hv : v ≤ 4 := by dsimp [v]; linarith only [hle]
  have hcenter : areaInterpolant t = r / 3 - r / 18 * v + (a + b * v) * v ^ 2 := by
    simp only [v, r, a, b, areaInterpolant]
    ring
  have hcor : 0 ≤ a + b * v := by
    linarith only [hab, mul_le_mul_of_nonpos_left hv hb]
  have hbase : 0 < r / 3 - r / 18 * v := by
    linarith only [hr, mul_le_mul_of_nonneg_left hv hr.le]
  unfold areaPolynomial
  rw [hcenter]
  exact mul_pos ht (add_pos_of_pos_of_nonneg hbase (mul_nonneg hcor (sq_nonneg _)))

/-- Monotonicity on the range of normalized face areas used by box bounds. -/
theorem areaPolynomial_monotoneOn :
    MonotoneOn areaPolynomial (Set.Iic 4) := by
  intro x hx y hy hxy
  let r := Real.sqrt 3
  let c₂ := 75 / 16 - 49 / 18 * r
  let c₃ := -13 / 8 + 17 / 18 * r
  let c₄ := -17 / 16 + 11 / 18 * r
  let v := x - 3
  let w := y - 3
  have hv : v ≤ 1 := by change x ≤ 4 at hx; dsimp [v]; linarith only [hx]
  have hw : w ≤ 1 := by change y ≤ 4 at hy; dsimp [w]; linarith only [hy]
  obtain ⟨hl, hh⟩ := sqrt_three_bounds
  change (1732 : ℝ) / 1000 ≤ r at hl
  change r ≤ (1733 : ℝ) / 1000 at hh
  have hc₂ : c₂ ≤ 0 := by dsimp only [c₂]; linarith only [hl]
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; linarith only [hl]
  have hc₄ : c₄ ≤ 0 := by dsimp only [c₄]; linarith only [hh]
  have hc : 0 ≤ r / 6 + 2 * c₂ + 4 * c₄ := by
    dsimp only [c₂, c₄]
    linarith only [hh]
  have hsq : 0 ≤ v ^ 2 + v * w + w ^ 2 := by
    nlinarith only [sq_nonneg (v + w), sq_nonneg v, sq_nonneg w]
  have hterm : 0 ≤ c₃ * (v ^ 2 + v * w + w ^ 2) := mul_nonneg hc₃ hsq
  have hfactor : 0 ≤ r / 6 + c₂ * (v + w) + c₃ * (v ^ 2 + v * w + w ^ 2) +
      c₄ * ((v + w) * (v ^ 2 + w ^ 2)) := by
    by_cases hsum : v + w ≤ 0
    · have h₁ := mul_nonneg_of_nonpos_of_nonpos hc₂ hsum
      have h₂ := mul_nonneg_of_nonpos_of_nonpos hc₄
        (mul_nonpos_of_nonpos_of_nonneg hsum (add_nonneg (sq_nonneg v) (sq_nonneg w)))
      linarith only [hterm, h₁, h₂, Real.sqrt_nonneg 3]
    · have hsum' : 0 ≤ v + w := le_of_not_ge hsum
      have hv' : -1 ≤ v := by linarith only [hsum', hw]
      have hw' : -1 ≤ w := by linarith only [hsum', hv]
      have hv₁ : 0 ≤ 1 + v := by linarith only [hv']
      have hw₁ : 0 ≤ 1 + w := by linarith only [hw']
      have hv₂ : v ^ 2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) hv₁]
      have hw₂ : w ^ 2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hw) hw₁]
      have hsum₂ : v + w ≤ 2 := by linarith only [hv, hw]
      have hmul : (v + w) * (v ^ 2 + w ^ 2) ≤ 4 := by
        calc
          _ ≤ 2 * 2 := mul_le_mul hsum₂ (by linarith only [hv₂, hw₂]) (by positivity) (by norm_num)
          _ = _ := by norm_num
      linarith only [hterm, hc, mul_le_mul_of_nonpos_left hsum₂ hc₂,
        mul_le_mul_of_nonpos_left hmul hc₄]
  have hidentity : areaPolynomial y - areaPolynomial x =
      (y - x) * (r / 6 + c₂ * (v + w) + c₃ * (v ^ 2 + v * w + w ^ 2) +
        c₄ * ((v + w) * (v ^ 2 + w ^ 2))) := by
    dsimp [areaPolynomial, areaInterpolant, v, w, c₂, c₃, c₄, r]
    ring
  apply sub_nonneg.mp
  rw [hidentity]
  exact mul_nonneg (sub_nonneg.mpr hxy) hfactor

theorem faceAreaSq_le {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    ((b - a).cross (c - a)).normSq ≤ 27 / 4 := by
  let p := (b - a).normSq
  let q := (c - a).normSq
  let r := (c - b).normSq
  let pArea := ((b - a).cross (c - a)).normSq
  have hsum₀ : 0 ≤ p + q + r := by
    dsimp [p, q, r, Vec3.normSq]
    positivity
  have hsum₉ : p + q + r ≤ 9 := by
    dsimp [p, q, r, Vec3.normSq] at ha hb hc ⊢
    simp only [sub_x, sub_y, sub_z]
    nlinarith only [ha, hb, hc, sq_nonneg (a.x + b.x + c.x),
      sq_nonneg (a.y + b.y + c.y), sq_nonneg (a.z + b.z + c.z)]
  have hHeron : 4 * pArea = 2 * (p * q + p * r + q * r) - p ^ 2 - q ^ 2 - r ^ 2 := by
    simp only [pArea, p, q, r, Vec3.normSq, Vec3.cross, sub_x, sub_y, sub_z]
    ring
  have hsquare : (p + q + r) ^ 2 ≤ 9 ^ 2 := pow_le_pow_left₀ hsum₀ hsum₉ 2
  change pArea ≤ 27 / 4
  nlinarith only [hHeron, hsquare, sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]

private theorem faceAreaPolynomial_nonneg {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    0 ≤ areaPolynomial (((b - a).cross (c - a)).normSq) := by
  let t := ((b - a).cross (c - a)).normSq
  have ht : 0 ≤ t := by unfold t Vec3.normSq; positivity
  have hbdd : t ≤ 7 := le_trans (faceAreaSq_le ha hb hc) (by norm_num)
  change 0 ≤ areaPolynomial t
  rcases ht.eq_or_lt with hz | hp
  · simp [← hz, areaPolynomial]
  · exact (areaPolynomial_pos hp hbdd).le

/-- A polynomial in the coordinates bounding the total doubled face area. -/
noncomputable def tetPolynomialDoubleArea (a b c d : Vec3) : ℝ :=
  areaPolynomial (((b - a).cross (c - a)).normSq) +
    areaPolynomial (((b - a).cross (d - a)).normSq) +
    areaPolynomial (((c - a).cross (d - a)).normSq) +
    areaPolynomial (((c - b).cross (d - b)).normSq)

theorem polynomial_le_tetDoubleArea (a b c d : Vec3) :
    tetPolynomialDoubleArea a b c d ≤ tetDoubleArea a b c d := by
  unfold tetPolynomialDoubleArea tetDoubleArea faceDoubleArea
  gcongr <;> exact areaPolynomial_le_sqrt (by unfold Vec3.normSq; positivity)

private theorem faceAreaSq_pos_of_tetDet_ne_zero {a b c d : Vec3} (hdet : tetDet a b c d ≠ 0) :
    0 < ((b - a).cross (c - a)).normSq := by
  let normal := (b - a).cross (c - a)
  by_contra! hn
  change normal.normSq ≤ 0 at hn
  dsimp only [Vec3.normSq] at hn
  have hx : normal.x = 0 := by nlinarith only [hn, sq_nonneg normal.y, sq_nonneg normal.z]
  have hy : normal.y = 0 := by nlinarith only [hn, sq_nonneg normal.x, sq_nonneg normal.z]
  have hz : normal.z = 0 := by nlinarith only [hn, sq_nonneg normal.x, sq_nonneg normal.y]
  have hdot : tetDet a b c d = normal.dot (d - a) := by
    simp only [tetDet, det3, normal, Vec3.dot, Vec3.cross]
    ring
  simp [hdot, Vec3.dot, hx, hy, hz] at hdet

/-- Replacing each area by its interpolating polynomial gives a rational upper
bound on normalized sphericity for unit vertices. -/
theorem tetScore_le_polynomial {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1) :
    tetScore a b c d ≤ tetDet a b c d ^ 2 / tetPolynomialDoubleArea a b c d ^ 3 := by
  by_cases hdet : tetDet a b c d = 0
  · simp [tetScore, hdet]
  have hface := faceAreaSq_pos_of_tetDet_ne_zero hdet
  have hpoly_pos : 0 < tetPolynomialDoubleArea a b c d := by
    have hface₁ := areaPolynomial_pos hface (le_trans (faceAreaSq_le ha hb hc) (by norm_num))
    have hface₂ := faceAreaPolynomial_nonneg ha hb hd
    have hface₃ := faceAreaPolynomial_nonneg ha hc hd
    have hface₄ := faceAreaPolynomial_nonneg hb hc hd
    unfold tetPolynomialDoubleArea
    positivity
  unfold tetScore
  have hdenom := polynomial_le_tetDoubleArea a b c d
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hpoly_pos.le hdenom 3)

/-- The same polynomial approximation, rescaled by the square of a
reference double area. -/
noncomputable def areaScaledMinorant (m t : ℝ) : ℝ :=
  Real.sqrt m / 2 * areaPolynomial (4 * t / m)

theorem areaScaledMinorant_le_sqrt {m t : ℝ} (ht : 0 ≤ t) :
    areaScaledMinorant m t ≤ Real.sqrt t := by
  by_cases hm : 0 < m
  · unfold areaScaledMinorant
    calc
      _ ≤ Real.sqrt m / 2 * Real.sqrt (4 * t / m) :=
        mul_le_mul_of_nonneg_left (areaPolynomial_le_sqrt (by positivity)) (by positivity)
      _ = Real.sqrt t := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
        have hz : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [h4]
        field_simp
  · simp [areaScaledMinorant, Real.sqrt_eq_zero'.mpr (le_of_not_gt hm), Real.sqrt_nonneg]

theorem areaScaledMinorant_mono {m s t : ℝ} (hm : 0 < m) (hst : s ≤ t) (ht : t ≤ m) :
    areaScaledMinorant m s ≤ areaScaledMinorant m t := by
  have hsbox : 4 * s / m ≤ 4 * t / m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) hm.le
  have htbox : 4 * t / m ≤ 4 := (div_le_iff₀ hm).2 (by linarith only [ht])
  unfold areaScaledMinorant
  exact mul_le_mul_of_nonneg_left
    (areaPolynomial_monotoneOn (hsbox.trans htbox) htbox hsbox) (by positivity)

theorem areaScaledMinorant_eq_of_oct_face {m t : ℝ} (hm : 0 < m)
    (ht : t = 0 ∨ t = 3 * m / 4 ∨ t = m) : areaScaledMinorant m t = Real.sqrt t := by
  have ht0 : 0 ≤ t := by rcases ht with (rfl | rfl | rfl) <;> positivity
  have hts : 0 ≤ 4 * t / m := by positivity
  have h : 4 * t / m = 0 ∨ 4 * t / m = 3 ∨ 4 * t / m = 4 := by
    rcases ht with (rfl | rfl | rfl)
    · simp
    · right; left
      field_simp
    · right; right
      field_simp
  unfold areaScaledMinorant
  rw [(areaPolynomial_eq_sqrt_iff hts).2 h, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
  have hz : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm
  have h4 : Real.sqrt 4 = 2 := by norm_num
  rw [h4]
  field_simp

private theorem areaScaledMinorant_pos {m t : ℝ} (ht : 0 < t) (hle : t ≤ m) :
    0 < areaScaledMinorant m t := by
  have hm := ht.trans_le hle
  have hbound : 4 * t / m ≤ 7 := by
    apply (div_le_iff₀ hm).2
    linarith
  unfold areaScaledMinorant
  exact mul_pos (by positivity) (areaPolynomial_pos (by positivity) hbound)

private theorem areaScaledMinorant_nonneg {m t : ℝ} (ht : 0 ≤ t) (hle : t ≤ m) :
    0 ≤ areaScaledMinorant m t := by
  rcases ht.eq_or_lt with hz | hpos
  · simp [← hz, areaScaledMinorant, areaPolynomial]
  · exact (areaScaledMinorant_pos hpos hle).le

private def faceSq (a b c : Vec3) : ℝ := ((b - a).cross (c - a)).normSq

private def maxFaceSq (a b c d : Vec3) : ℝ :=
  max (max (faceSq a b c) (faceSq a b d)) (max (faceSq a c d) (faceSq b c d))

/-- A lower bound for doubled area with the same behavior under dilation
as the geometric quantity. -/
noncomputable def tetScaledMinorant (a b c d : Vec3) : ℝ :=
  let m := maxFaceSq a b c d
  areaScaledMinorant m (faceSq a b c) + areaScaledMinorant m (faceSq a b d) +
    areaScaledMinorant m (faceSq a c d) + areaScaledMinorant m (faceSq b c d)

theorem tetScaledMinorant_le_tetDoubleArea (a b c d : Vec3) :
    tetScaledMinorant a b c d ≤ tetDoubleArea a b c d := by
  unfold tetScaledMinorant tetDoubleArea faceDoubleArea
  dsimp only
  gcongr <;> exact areaScaledMinorant_le_sqrt (by unfold faceSq Vec3.normSq; positivity)

theorem tetScore_le_scaled_minorant (a b c d : Vec3) :
    tetScore a b c d ≤ tetDet a b c d ^ 2 / tetScaledMinorant a b c d ^ 3 := by
  by_cases hdet : tetDet a b c d = 0
  · simp [tetScore, hdet]
  let m := maxFaceSq a b c d
  have hle₁ : faceSq a b c ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hle₂ : faceSq a b d ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hle₃ : faceSq a c d ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hle₄ : faceSq b c d ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hface (a b c : Vec3) : 0 ≤ faceSq a b c := by unfold faceSq Vec3.normSq; positivity
  have h₁ : 0 < areaScaledMinorant m (faceSq a b c) :=
    areaScaledMinorant_pos (faceAreaSq_pos_of_tetDet_ne_zero hdet) hle₁
  have h₂ := areaScaledMinorant_nonneg (hface a b d) hle₂
  have h₃ := areaScaledMinorant_nonneg (hface a c d) hle₃
  have h₄ := areaScaledMinorant_nonneg (hface b c d) hle₄
  have hpos : 0 < tetScaledMinorant a b c d := by
    unfold tetScaledMinorant
    dsimp only
    change 0 < areaScaledMinorant m (faceSq a b c) + areaScaledMinorant m (faceSq a b d) +
      areaScaledMinorant m (faceSq a c d) + areaScaledMinorant m (faceSq b c d)
    linarith only [h₁, h₂, h₃, h₄]
  unfold tetScore
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hpos.le (tetScaledMinorant_le_tetDoubleArea a b c d) 3)

end BaoFour
