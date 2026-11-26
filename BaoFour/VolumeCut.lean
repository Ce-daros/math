import BaoFour.AreaPolynomial
import BaoFour.Continuity
import BaoFour.Reduction

/-! A uniform bound at small tetrahedral volumes that still applies when an
interval contains a zero area. -/

namespace BaoFour

private theorem faceDoubleArea_le_three {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    faceDoubleArea a b c ≤ 3 := by
  unfold faceDoubleArea
  exact (Real.sqrt_le_iff).2 ⟨by norm_num, (faceAreaSq_le ha hb hc).trans (by norm_num)⟩

private theorem score_volume_longest {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hL : 0 < (b - a).normSq)
    (hca : (c - a).normSq ≤ (b - a).normSq)
    (hcb : (c - b).normSq ≤ (b - a).normSq)
    (hda : (d - a).normSq ≤ (b - a).normSq)
    (hdb : (d - b).normSq ≤ (b - a).normSq) :
    768 ^ 3 * tetScore a b c d ^ 10 ≤ tetDet a b c d ^ 2 := by
  let A := tetDoubleArea a b c d
  let L := (b - a).normSq
  let f := tetScore a b c d
  let D := tetDet a b c d
  change 768 ^ 3 * f ^ 10 ≤ D ^ 2
  have hf : 0 ≤ f := tetScore_nonneg _ _ _ _
  have hA : 0 ≤ A := tetDoubleArea_nonneg _ _ _ _
  by_cases hf0 : f = 0
  · simpa [hf0] using sq_nonneg D
  have hApos : 0 < A := by
    apply lt_of_le_of_ne hA
    intro hz
    apply hf0
    change D ^ 2 / A ^ 3 = 0
    simp [← hz]
  have hfirst : f ≤ A / (16 * L) := tetScore_le_area_div_edgeSq (c := c) (d := d) hL
  have hLpos : 0 < L := hL
  have hA₁ : f * (16 * L) ≤ A := (le_div_iff₀ (by positivity)).1 hfirst
  have hfL : 48 * f ^ 2 ≤ L := by
    by_cases hsmall : L ≤ 13 / 4
    · have hL₄ : L < 4 := by linarith only [hsmall]
      have hsecond : f ≤ Real.sqrt L / (8 * Real.sqrt (4 - L)) :=
        tetScore_le_chord_bound ha hb hc hd hL hL₄ hca hcb hda hdb
      have hden : 0 < 8 * Real.sqrt (4 - L) := by positivity
      have hmul := (le_div_iff₀ hden).1 hsecond
      have hsq := pow_le_pow_left₀ (mul_nonneg hf hden.le) hmul 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hL₄.le),
        Real.sq_sqrt hLpos.le] at hsq
      have hfR : 0 ≤ f ^ 2 * ((4 - L) - 3 / 4) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hsmall])
      nlinarith only [hfR, hsq]
    · have hL₁ : 13 / 4 ≤ L := (lt_of_not_ge hsmall).le
      have hA₁₂ : A ≤ 12 := by
        unfold A tetDoubleArea
        linarith only [faceDoubleArea_le_three ha hb hc, faceDoubleArea_le_three ha hb hd,
          faceDoubleArea_le_three ha hc hd, faceDoubleArea_le_three hb hc hd]
      have hprod : 52 * f ≤ f * (16 * L) := by
        calc
          _ = (16 * f) * (13 / 4) := by ring
          _ ≤ (16 * f) * L := mul_le_mul_of_nonneg_left hL₁ (by positivity)
          _ = _ := by ring
      have hf₁ : f ≤ 1 / 4 := by linarith only [hprod, hA₁, hA₁₂]
      have hsq := pow_le_pow_left₀ hf hf₁ 2
      linarith only [hsq, hL₁]
  have hA₃ : 768 * f ^ 3 ≤ A := by
    calc
      _ = (16 * f) * (48 * f ^ 2) := by ring
      _ ≤ (16 * f) * L := mul_le_mul_of_nonneg_left hfL (by positivity)
      _ = f * (16 * L) := by ring
      _ ≤ _ := hA₁
  have hcubed := pow_le_pow_left₀ (show 0 ≤ 768 * f ^ 3 by positivity) hA₃ 3
  have hident : f * A ^ 3 = D ^ 2 := by
    change D ^ 2 / A ^ 3 * A ^ 3 = D ^ 2
    field_simp
  calc
    _ = f * (768 * f ^ 3) ^ 3 := by ring
    _ ≤ f * A ^ 3 := mul_le_mul_of_nonneg_left hcubed hf
    _ = _ := hident

/-- The squared determinant controls the normalized score uniformly, even if
all four triangular areas vanish. -/
theorem tetScore_pow_ten_le_det_sq (x : Fin 4 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    768 ^ 3 * tetScore (x 0) (x 1) (x 2) (x 3) ^ 10 ≤
      tetDet (x 0) (x 1) (x 2) (x 3) ^ 2 := by
  let edges (i j : Fin 4) := sqDist (x i) (x j)
  obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4 × Fin 4)) (fun p ↦ edges p.1 p.2) Finset.univ_nonempty
  have hmax' (a b : Fin 4) : edges a b ≤ edges i j := hmax (a, b) (Finset.mem_univ _)
  by_cases hL : 0 < edges i j
  · have hij : i ≠ j := by
      intro h
      rw [h] at hL
      simp [edges, sqDist, Vec3.normSq] at hL
    obtain ⟨σ, h₀, h₁⟩ := exists_perm_first_pair_four i j hij
    have hdist : edges (σ 0) (σ 1) = edges i j := by rw [h₀, h₁]
    have hL' : 0 < edges (σ 0) (σ 1) := by simpa only [hdist] using hL
    have hlong (a b : Fin 4) : edges a b ≤ edges (σ 0) (σ 1) := hdist ▸ hmax' a b
    have hbound := score_volume_longest (hu (σ 0)) (hu (σ 1)) (hu (σ 2)) (hu (σ 3))
      hL' (hlong (σ 0) (σ 2)) (hlong (σ 1) (σ 2)) (hlong (σ 0) (σ 3)) (hlong (σ 1) (σ 3))
    have hscore := tetraExpression_perm tetScore tetScore_swap₁ tetScore_swap₂ tetScore_swap₃ x σ
    have hdet := tetraExpression_perm (fun a b c d ↦ tetDet a b c d ^ 2)
      (by intros; simp only [tetDet, det3, sub_x, sub_y, sub_z]; ring)
      (by intros; simp only [tetDet, det3, sub_x, sub_y, sub_z]; ring)
      (by intros; simp only [tetDet, det3, sub_x, sub_y, sub_z]; ring) x σ
    rw [hscore] at hbound
    exact hbound.trans_eq hdet
  · have hz : edges 0 1 ≤ 0 := (hmax' 0 1).trans (le_of_not_gt hL)
    let p := x 1 - x 0
    change p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ 0 at hz
    have hr₁ : p.x = 0 := by nlinarith only [hz, sq_nonneg p.y, sq_nonneg p.z]
    have hr₂ : p.y = 0 := by nlinarith only [hz, sq_nonneg p.x, sq_nonneg p.z]
    have hr₃ : p.z = 0 := by nlinarith only [hz, sq_nonneg p.x, sq_nonneg p.y]
    have hzero : tetDet (x 0) (x 1) (x 2) (x 3) = 0 := by
      change det3 p (x 2 - x 0) (x 3 - x 0) = 0
      simp [det3, hr₁, hr₂, hr₃]
    simp [tetScore, hzero]

/-- A bound that applies to a box whose area enclosure includes zero. -/
theorem tetScore_le_of_det_sq_bound {a b c d : Vec3} {q : ℝ}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hq : 0 ≤ q) (hdet : tetDet a b c d ^ 2 ≤ 768 ^ 3 * q ^ 10) :
    tetScore a b c d ≤ q := by
  have h₁ : 768 ^ 3 * tetScore a b c d ^ 10 ≤ tetDet a b c d ^ 2 := by
    apply tetScore_pow_ten_le_det_sq (![a, b, c, d] : Fin 4 → Vec3)
    intro i
    fin_cases i <;> assumption
  have h₂ := le_of_mul_le_mul_left (h₁.trans hdet) (by norm_num : (0 : ℝ) < 768 ^ 3)
  exact (pow_le_pow_iff_left₀ (tetScore_nonneg _ _ _ _) hq (by decide : 10 ≠ 0)).1 h₂

private theorem weighted_power_sum_bound {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (W : ℝ) (hW : 0 ≤ W) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hterm : ∀ i ∈ s, W * f i ^ 10 ≤ g i) :
    W * (∑ i ∈ s, f i) ^ 10 ≤ (s.card : ℝ) ^ 9 * ∑ i ∈ s, g i := by
  have jensen_d := pow_sum_le_card_mul_sum_pow hf 9
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  calc
    _ ≤ W * ((s.card : ℝ) ^ 9 * ∑ i ∈ s, f i ^ 10) := mul_le_mul_of_nonneg_left jensen_d hW
    _ = (s.card : ℝ) ^ 9 * (W * ∑ i ∈ s, f i ^ 10) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxRecDepth 4000 in
/-- A uniform upper bound for the objective at low total squared volume. -/
theorem sixScore_pow_ten_le_tetraSqSum (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    768 ^ 3 * sixScore x ^ 10 ≤ 15 ^ 9 *
      tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  let f (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)
  let g (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2
  have hterm (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) : (768 : ℝ) ^ 3 * f t ^ 10 ≤ g t := by
    apply tetScore_pow_ten_le_det_sq
      (![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3)
    intro i
    fin_cases i <;> exact hu _
  have hcard : fourLabels.card = 15 := by rw [fourLabels_eq]; decide
  have h := weighted_power_sum_bound fourLabels f g ((768 : ℝ) ^ 3) (by positivity)
    (fun _ _ ↦ tetScore_nonneg _ _ _ _) (fun t _ ↦ hterm t)
  rw [hcard] at h
  rw [tetraSqSum_eq_sum_fourLabels]
  exact h

set_option maxRecDepth 4000 in
/-- The explicit low-volume interval satisfies the strict conjectured bound. -/
theorem meanSphericity_lt_of_small_tetraSqSum (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    (hsmall : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) <
      (768 ^ 3 : ℝ) * (6 / (2 + Real.sqrt 3) ^ 3) ^ 10 / 15 ^ 9) :
    meanSphericity x < 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
  let target := 6 / (2 + Real.sqrt 3) ^ 3
  have htarget : 0 ≤ target := by dsimp [target]; positivity
  have hscore : sixScore x < target := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htarget h 10)
      (by norm_num : (0 : ℝ) ≤ 768 ^ 3)
    have hsum := hp.trans (sixScore_pow_ten_le_tetraSqSum x hu)
    change _ < (768 ^ 3 : ℝ) * target ^ 10 / 15 ^ 9 at hsmall
    have hcontr := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 15 ^ 9)).1 hsmall
    exact (not_lt_of_ge hsum) (by simpa only [mul_comm] using hcontr)
  have hscale : 0 < 8 * Real.pi / 15 := by positivity
  calc
    meanSphericity x < (8 * Real.pi / 15) * target :=
      mul_lt_mul_of_pos_left hscore hscale
    _ = _ := by
      dsimp [target]
      have hden : 2 + Real.sqrt 3 ≠ 0 := by positivity
      field_simp
      ring

end BaoFour
