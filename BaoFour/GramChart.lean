import BaoFour.Reduction

/-! Rational charts for the rank-three Gram matrices on a positive-volume
stratum. The chart denominators are bounded below by the pivot determinant. -/

namespace BaoFour

open scoped BigOperators

private theorem vec3_eq {a b : Vec3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a
  cases b
  congr

private theorem tetDet_as_origin_triples (a b c d : Vec3) :
    tetDet a b c d = det3 b c d - det3 a c d + det3 a b d - det3 a b c := by
  simp only [tetDet, det3, sub_x, sub_y, sub_z]
  ring

private theorem tetDet_sq_le_sixteen {a b c d : Vec3} {M : ℝ}
    (h₁ : det3 b c d ^ 2 ≤ M) (h₂ : det3 a c d ^ 2 ≤ M)
    (h₃ : det3 a b d ^ 2 ≤ M) (h₄ : det3 a b c ^ 2 ≤ M) :
    tetDet a b c d ^ 2 ≤ 16 * M := by
  rw [tetDet_as_origin_triples]
  let p := det3 b c d
  let q := -(det3 a c d)
  let r := det3 a b d
  let s := -(det3 a b c)
  change (p + q + r + s) ^ 2 ≤ 16 * M
  have hq : q ^ 2 ≤ M := by simpa [q] using h₂
  have hs : s ^ 2 ≤ M := by simpa [s] using h₄
  have hp : p ^ 2 ≤ M := h₁
  have hr : r ^ 2 ≤ M := h₃
  nlinarith only [hp, hq, hr, hs, sq_nonneg (p - q), sq_nonneg (p - r),
    sq_nonneg (p - s), sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (r - s)]

/-- A configuration in a positive-volume stratum has three well-conditioned
reference axes. -/
theorem exists_pivot_triple (x : Fin 6 → Vec3)
    (hpos : 0 < tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) / 240 ≤
        det3 (x i) (x j) (x k) ^ 2) ∧
      ∀ a b c, det3 (x a) (x b) (x c) ^ 2 ≤ det3 (x i) (x j) (x k) ^ 2 := by
  let D (t : Fin 6 × Fin 6 × Fin 6) := det3 (x t.1) (x t.2.1) (x t.2.2) ^ 2
  obtain ⟨⟨i, j, k⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)) D Finset.univ_nonempty
  let M := D (i, j, k)
  have hD (i' j' k' : Fin 6) : det3 (x i') (x j') (x k') ^ 2 ≤ M :=
    hmax (i', j', k') (Finset.mem_univ _)
  have hbnd : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ 240 * M := by
    rw [tetraSqSum_eq_sum_fourLabels]
    calc
      _ ≤ ∑ _t ∈ fourLabels, 16 * M := by
        apply Finset.sum_le_sum
        intro t _
        exact tetDet_sq_le_sixteen (hD _ _ _) (hD _ _ _) (hD _ _ _) (hD _ _ _)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : fourLabels.card = 15 := by rw [fourLabels_eq]; decide
        rw [hcard]
        push_cast
        ring
  have hM : 0 < M := by linarith only [hpos, hbnd]
  have hne : det3 (x i) (x j) (x k) ≠ 0 := by
    intro h
    change 0 < det3 (x i) (x j) (x k) ^ 2 at hM
    rw [h] at hM
    norm_num at hM
  refine ⟨i, j, k, ?_, ?_, ?_, ?_, hD⟩
  · intro h
    apply hne
    subst j
    unfold det3
    ring
  · intro h
    apply hne
    subst k
    unfold det3
    ring
  · intro h
    apply hne
    subst k
    unfold det3
    ring
  · change _ ≤ M
    linarith only [hbnd]

/-- Linear combination of the three chosen reference axes. -/
def chartCombination (v : Fin 3 → Vec3) (q : Fin 3 → ℝ) : Vec3 :=
  ⟨∑ i, q i * (v i).x, ∑ i, q i * (v i).y, ∑ i, q i * (v i).z⟩

def chartGram (v : Fin 3 → Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (v i).dot (v j)

def chartBilinear (G : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * G i j * q j

theorem chartCombination_dot (v : Fin 3 → Vec3) (p q : Fin 3 → ℝ) :
    (chartCombination v p).dot (chartCombination v q) = chartBilinear (chartGram v) p q := by
  simp only [chartCombination, Vec3.dot, chartBilinear, chartGram, Fin.sum_univ_three]
  ring

def chartCoordVec (p : Fin 3 → ℝ) : Vec3 := ⟨p 0, p 1, p 2⟩

/-- The chart replaces a spatial determinant with a coefficient determinant
and a factor shared by all fifteen tetrahedra. -/
theorem chartCombination_tetDet (v : Fin 3 → Vec3) (p q r s : Fin 3 → ℝ) :
    tetDet (chartCombination v p) (chartCombination v q)
      (chartCombination v r) (chartCombination v s) =
    det3 (v 0) (v 1) (v 2) *
      tetDet (chartCoordVec p) (chartCoordVec q) (chartCoordVec r) (chartCoordVec s) := by
  simp only [tetDet, det3, chartCombination, chartCoordVec, Fin.sum_univ_three, sub_x, sub_y, sub_z]
  ring

private lemma chartCombination_normSq (v : Fin 3 → Vec3) (p : Fin 3 → ℝ) :
    (chartCombination v p).normSq = chartBilinear (chartGram v) p p := by
  rw [← chartCombination_dot]
  simp [Vec3.dot, Vec3.normSq, pow_two]

private def chartAnchor : Fin 3 → ℝ := ![1, 0, 0]

/-- Coefficient vector of the second intersection of a line through the
first reference point with the unit sphere. -/
noncomputable def chartChord (G : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ chartAnchor i - (2 * (∑ j, G 0 j * q j) / chartBilinear G q q) * q i

private lemma chartChord_anchor_norm (v : Fin 3 → Vec3) (q : Fin 3 → ℝ) (s : ℝ) :
    (chartCombination v (fun i ↦ chartAnchor i + s * q i)).normSq =
      (v 0).normSq + 2 * s * (∑ j, chartGram v 0 j * q j) +
        s ^ 2 * chartBilinear (chartGram v) q q := by
  norm_num [chartCombination, chartAnchor, chartGram, chartBilinear, Vec3.normSq, Vec3.dot,
    Fin.sum_univ_three]
  ring

private lemma det_sq_le_normSq_of_unit {a b c : Vec3} (hb : b.normSq = 1) (hc : c.normSq = 1) :
    det3 a b c ^ 2 ≤ a.normSq := by
  have hd : det3 a b c = a.dot (b.cross c) := by
    simp only [det3, Vec3.dot, Vec3.cross]
    ring
  have hbc : (b.cross c).normSq ≤ 1 := by
    rw [cross_normSq, hb, hc]
    nlinarith only [sq_nonneg (b.dot c)]
  have ha : 0 ≤ a.normSq := by unfold Vec3.normSq; positivity
  have hh : 0 ≤ (a.cross (b.cross c)).normSq := by unfold Vec3.normSq; positivity
  rw [cross_normSq, ← hd] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hbc ha]

private lemma chartCombination_det_first (v : Fin 3 → Vec3) (q : Fin 3 → ℝ) :
    det3 (chartCombination v q) (v 1) (v 2) = q 0 * det3 (v 0) (v 1) (v 2) := by
  simp only [chartCombination, Fin.sum_univ_three, det3]
  ring

private lemma chartCombination_det_second (v : Fin 3 → Vec3) (q : Fin 3 → ℝ) :
    det3 (chartCombination v q) (v 0) (v 2) = -(q 1 * det3 (v 0) (v 1) (v 2)) := by
  simp only [chartCombination, Fin.sum_univ_three, det3]
  ring

private lemma chartCombination_det_third (v : Fin 3 → Vec3) (q : Fin 3 → ℝ) :
    det3 (chartCombination v q) (v 0) (v 1) = q 2 * det3 (v 0) (v 1) (v 2) := by
  simp only [chartCombination, Fin.sum_univ_three, det3]
  ring

/-- The chart denominator is at least the squared determinant of the pivot
axes whenever one of the direction coordinates is one. -/
theorem chartBilinear_lower (v : Fin 3 → Vec3) (hv : ∀ i, (v i).normSq = 1)
    (q : Fin 3 → ℝ) (k : Fin 3) (hq : q k = 1) :
    det3 (v 0) (v 1) (v 2) ^ 2 ≤ chartBilinear (chartGram v) q q := by
  rw [← chartCombination_normSq]
  fin_cases k
  · have h := det_sq_le_normSq_of_unit (a := chartCombination v q) (hv 1) (hv 2)
    change q 0 = 1 at hq
    rw [chartCombination_det_first, hq, one_mul] at h
    exact h
  · have h := det_sq_le_normSq_of_unit (a := chartCombination v q) (hv 0) (hv 2)
    change q 1 = 1 at hq
    rw [chartCombination_det_second, hq, one_mul, neg_sq] at h
    exact h
  · have h := det_sq_le_normSq_of_unit (a := chartCombination v q) (hv 0) (hv 1)
    change q 2 = 1 at hq
    rw [chartCombination_det_third, hq, one_mul] at h
    exact h

private theorem exists_chart_coeff (v : Fin 3 → Vec3) (x : Vec3)
    (hdet : det3 (v 0) (v 1) (v 2) ≠ 0) : ∃ p, chartCombination v p = x := by
  let a := v 0
  let b := v 1
  let c := v 2
  let D := det3 a b c
  let p : Fin 3 → ℝ := ![det3 x b c / D, det3 a x c / D, det3 a b x / D]
  refine ⟨p, ?_⟩
  have hD : D ≠ 0 := hdet
  have hcoord (f : Vec3 → ℝ) (hf : f = Vec3.x ∨ f = Vec3.y ∨ f = Vec3.z) :
      det3 x b c * f a + det3 a x c * f b + det3 a b x * f c = D * f x := by
    rcases hf with (rfl | rfl | rfl) <;> simp only [D, det3] <;> ring
  apply vec3_eq
  · simp only [chartCombination, Fin.sum_univ_three]
    change det3 x b c / D * a.x + det3 a x c / D * b.x + det3 a b x / D * c.x = x.x
    field_simp
    linear_combination hcoord Vec3.x (Or.inl rfl)
  · simp only [chartCombination, Fin.sum_univ_three]
    change det3 x b c / D * a.y + det3 a x c / D * b.y + det3 a b x / D * c.y = x.y
    field_simp
    linear_combination hcoord Vec3.y (Or.inr (Or.inl rfl))
  · simp only [chartCombination, Fin.sum_univ_three]
    change det3 x b c / D * a.z + det3 a x c / D * b.z + det3 a b x / D * c.z = x.z
    field_simp
    linear_combination hcoord Vec3.z (Or.inr (Or.inr rfl))

/-- One of three affine charts with two coordinates in the unit interval
represents every unit point in the pivot basis. -/
theorem exists_chart_chord (v : Fin 3 → Vec3) (hv : ∀ i, (v i).normSq = 1)
    (hdet : det3 (v 0) (v 1) (v 2) ≠ 0) (x : Vec3) (hx : x.normSq = 1) :
    ∃ (q : Fin 3 → ℝ) (k : Fin 3), q k = 1 ∧ (∀ j, |q j| ≤ 1) ∧
      det3 (v 0) (v 1) (v 2) ^ 2 ≤ chartBilinear (chartGram v) q q ∧
      chartCombination v (chartChord (chartGram v) q) = x := by
  by_cases hanchor : x = v 0
  · let q : Fin 3 → ℝ := ![-(v 0).dot (v 1), 1, 0]
    have hk : q 1 = 1 := rfl
    refine ⟨q, 1, hk, ?_, chartBilinear_lower v hv q 1 hk, ?_⟩
    · intro i
      fin_cases i
      · change |-(v 0).dot (v 1)| ≤ 1
        rw [abs_neg]
        apply (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one (by decide : 2 ≠ 0)).1
        simpa only [sq_abs, one_pow] using dot_sq_le_one (hv 0) (hv 1)
      · norm_num [q]
      · norm_num [q]
    · have hdot_self : (v 0).dot (v 0) = 1 := by
        simpa [Vec3.dot, Vec3.normSq, ← pow_two] using hv 0
      have horth : (∑ j, chartGram v 0 j * q j) = 0 := by
        rw [Fin.sum_univ_three]
        change (v 0).dot (v 0) * (-(v 0).dot (v 1)) + (v 0).dot (v 1) * 1 +
          (v 0).dot (v 2) * 0 = 0
        rw [hdot_self]
        ring
      have heq : chartChord (chartGram v) q = chartAnchor := by
        funext i
        simp [chartChord, horth]
      rw [heq, hanchor]
      apply vec3_eq <;> norm_num [chartCombination, chartAnchor, Fin.sum_univ_three]
  obtain ⟨p, hp⟩ := exists_chart_coeff v x hdet
  let d (i : Fin 3) := p i - chartAnchor i
  have hd : ∃ i, d i ≠ 0 := by
    by_contra! h
    have hpeq : p = chartAnchor := funext (fun i ↦ sub_eq_zero.mp (h i))
    rw [hpeq] at hp
    have hcom : chartCombination v chartAnchor = v 0 := by
      apply vec3_eq <;> norm_num [chartCombination, chartAnchor, Fin.sum_univ_three]
    exact hanchor (hp.symm.trans hcom)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i ↦ |d i|) Finset.univ_nonempty
  have htemp (i : Fin 3) : |d i| ≤ |d k| := hk i (Finset.mem_univ _)
  obtain ⟨j, hj⟩ := hd
  have hdk : d k ≠ 0 := abs_pos.mp ((abs_pos.mpr hj).trans_le (htemp j))
  let q (i : Fin 3) := d i / d k
  have hqk : q k = 1 := div_self hdk
  have hdenom := chartBilinear_lower v hv q k hqk
  refine ⟨q, k, hqk, ?_, hdenom, ?_⟩
  · intro i
    change |d i / d k| ≤ 1
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hdk)).2 (htemp i)
  have hpq : p = (fun i ↦ chartAnchor i + d k * q i) := by
    funext i
    dsimp only [q]
    field_simp
    dsimp only [d]
    ring
  let S := ∑ j, chartGram v 0 j * q j
  let Q := chartBilinear (chartGram v) q q
  have hQ : 0 < Q := (sq_pos_of_ne_zero hdet).trans_le hdenom
  have hn := chartChord_anchor_norm v q (d k)
  rw [← hpq, hp, hx, hv 0] at hn
  have hmul : d k * (2 * S + d k * Q) = 0 := by
    change 1 = 1 + 2 * d k * S + d k ^ 2 * Q at hn
    linear_combination -hn
  have hparam : d k = -(2 * S / Q) := by
    have h := (mul_eq_zero.mp hmul).resolve_left hdk
    rw [← neg_div]
    apply (eq_div_iff hQ.ne').2
    linear_combination h
  have hp' : chartChord (chartGram v) q = p := by
    rw [hpq]
    funext i
    change chartAnchor i - (2 * S / Q) * q i = chartAnchor i + d k * q i
    rw [hparam]
    ring
  rw [hp', hp]

private def chartBasisVector (k : Fin 3) : Fin 3 → ℝ :=
  fun i ↦ if i = k then 1 else 0

private lemma chartCombination_basis (v : Fin 3 → Vec3) (k : Fin 3) :
    chartCombination v (chartBasisVector k) = v k := by
  apply vec3_eq <;> simp [chartCombination, chartBasisVector, Finset.sum_ite_eq']

/-- Basis coordinates of the six labels in one chart. Only three of the
direction vectors enter the result because the pivot labels are fixed. -/
noncomputable def chartCoordinates (i j k : Fin 6) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (q : Fin 6 → Fin 3 → ℝ) (l : Fin 6) : Fin 3 → ℝ :=
  if l = i then chartBasisVector 0 else if l = j then chartBasisVector 1 else
    if l = k then chartBasisVector 2 else chartChord A (q l)

/-- A rational Gram parametrization with nine real coordinates, in finitely
many choices of pivot labels and direction patches. -/
theorem exists_rational_gram_chart (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (hpos : 0 < tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    ∃ (i j k : Fin 6) (a b c : ℝ) (q : Fin 6 → Fin 3 → ℝ) (patch : Fin 6 → Fin 3),
      let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, a, b; a, 1, c; b, c, 1]
      let coeff := chartCoordinates i j k A q
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧
      tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) / 240 ≤ gramDelta a b c ∧
      (∀ l, q l (patch l) = 1 ∧ (∀ m, |q l m| ≤ 1) ∧
        gramDelta a b c ≤ chartBilinear A (q l) (q l)) ∧
      (∀ l m, |coeff l m| ≤ 1) ∧
      (∀ l m, (x l).dot (x m) = chartBilinear A (coeff l) (coeff m)) ∧
      (∀ l m n p, tetDet (x l) (x m) (x n) (x p) ^ 2 = gramDelta a b c *
        tetDet (chartCoordVec (coeff l)) (chartCoordVec (coeff m))
          (chartCoordVec (coeff n)) (chartCoordVec (coeff p)) ^ 2) := by
  obtain ⟨i, j, k, hij, hik, hjk, hpivot, hpivotMax⟩ := exists_pivot_triple x hpos
  let v : Fin 3 → Vec3 := ![x i, x j, x k]
  have hv (l : Fin 3) : (v l).normSq = 1 := by
    fin_cases l
    · exact hu i
    · exact hu j
    · exact hu k
  have hD : det3 (v 0) (v 1) (v 2) ≠ 0 := by
    change det3 (x i) (x j) (x k) ≠ 0
    intro hz
    rw [hz] at hpivot
    nlinarith only [hpos, hpivot]
  let a := (v 0).dot (v 1)
  let b := (v 0).dot (v 2)
  let c := (v 1).dot (v 2)
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, a, b; a, 1, c; b, c, 1]
  have hbdd (l m : Fin 3) : |(v l).dot (v m)| ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one (by decide : 2 ≠ 0)).1
    simpa only [sq_abs, one_pow] using dot_sq_le_one (hv l) (hv m)
  have hdiag (l : Fin 3) : (v l).dot (v l) = 1 := by
    simpa [Vec3.dot, Vec3.normSq, pow_two] using hv l
  have hA : chartGram v = A := by
    ext l m
    change (v l).dot (v m) = A l m
    fin_cases l <;> fin_cases m
    all_goals first | exact rfl | exact hdiag _ | exact dot_comm _ _
  have hdelta : det3 (v 0) (v 1) (v 2) ^ 2 = gramDelta a b c :=
    det3_sq_eq_gramDelta (hv 0) (hv 1) (hv 2)
  choose q patch hqp hqbox hqdenom hqpoint using fun l ↦ exists_chart_chord v hv hD (x l) (hu l)
  have hcoord (l : Fin 6) : chartCombination v (chartCoordinates i j k A q l) = x l := by
    by_cases hi : l = i
    · subst l
      rw [chartCoordinates, ite_eq_left rfl, chartCombination_basis]
      rfl
    by_cases hj : l = j
    · subst l
      rw [chartCoordinates, ite_eq_right hi, ite_eq_left rfl, chartCombination_basis]
      rfl
    by_cases hk : l = k
    · subst l
      rw [chartCoordinates, ite_eq_right hi, ite_eq_right hj, ite_eq_left rfl,
        chartCombination_basis]
      rfl
    have h := hqpoint l
    rw [hA] at h
    simpa only [chartCoordinates, ite_eq_right hi, ite_eq_right hj, ite_eq_right hk] using h
  refine ⟨i, j, k, a, b, c, q, patch, hij, hik, hjk, hbdd 0 1, hbdd 0 2, hbdd 1 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdelta]
    exact hpivot
  · intro l
    have h := hqdenom l
    rw [hA, hdelta] at h
    exact ⟨hqp l, hqbox l, h⟩
  · intro l m
    let p := chartCoordinates i j k A q l
    let D := det3 (v 0) (v 1) (v 2)
    have hmul : (p m) ^ 2 * D ^ 2 ≤ D ^ 2 := by
      fin_cases m
      · have h : det3 (x l) (v 1) (v 2) ^ 2 ≤ D ^ 2 := hpivotMax l j k
        rw [← hcoord l, chartCombination_det_first, mul_pow] at h
        exact h
      · have h : det3 (x l) (v 0) (v 2) ^ 2 ≤ D ^ 2 := hpivotMax l i k
        rw [← hcoord l, chartCombination_det_second, neg_sq, mul_pow] at h
        exact h
      · have h : det3 (x l) (v 0) (v 1) ^ 2 ≤ D ^ 2 := hpivotMax l i j
        rw [← hcoord l, chartCombination_det_third, mul_pow] at h
        exact h
    have hsq : (p m) ^ 2 ≤ 1 := (le_of_mul_le_mul_right
      (by rw [one_mul]; exact hmul) (sq_pos_of_ne_zero hD))
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one (by decide : 2 ≠ 0)).1
    simpa only [sq_abs, one_pow] using hsq
  · intro l m
    rw [← hcoord l, ← hcoord m, chartCombination_dot, hA]
  · intro l m n p
    rw [← hcoord l, ← hcoord m, ← hcoord n, ← hcoord p, chartCombination_tetDet, mul_pow, hdelta]

end BaoFour
