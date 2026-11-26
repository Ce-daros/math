import BaoFour.FaceSeparation

/-! A quantitative exclusion of close pairs in configurations that compete
with the octahedral sphericity. -/

namespace BaoFour

private lemma face_swap_first (a b c : Vec3) : faceDoubleArea b a c = faceDoubleArea a b c := by
  unfold faceDoubleArea
  congr 1
  simp only [Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]
  ring

private lemma face_swap_last (a b c : Vec3) : faceDoubleArea a c b = faceDoubleArea a b c := by
  unfold faceDoubleArea
  congr 1
  simp only [Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]
  ring

private lemma area_swap_first (a b c d : Vec3) : tetDoubleArea b a c d = tetDoubleArea a b c d := by
  simp only [tetDoubleArea, face_swap_first a b c, face_swap_first a b d]
  ring

private lemma area_swap_middle (a b c d : Vec3) :
    tetDoubleArea a c b d = tetDoubleArea a b c d := by
  simp only [tetDoubleArea, face_swap_last a b c, face_swap_first b c d]
  ring

private lemma area_swap_last (a b c d : Vec3) : tetDoubleArea a b d c = tetDoubleArea a b c d := by
  simp only [tetDoubleArea, face_swap_last a c d, face_swap_last b c d]
  ring

private lemma tetScore_le_edgeSq_div_area (a b c d : Vec3) :
    tetScore a b c d ≤ sqDist a b / tetDoubleArea a b c d := by
  let w := b - a
  let n := (c - a).cross (d - a)
  let D := tetDet a b c d
  let N := tetDoubleArea a b c d
  have hD : w.dot n = D := by
    simp only [w, n, D, tetDet, det3, Vec3.dot, Vec3.cross]
    ring
  have hC := normSq_nonneg (w.cross n)
  rw [cross_normSq, hD] at hC
  have hface : (faceDoubleArea a c d) ^ 2 = n.normSq :=
    Real.sq_sqrt (normSq_nonneg _)
  have hfacele : faceDoubleArea a c d ≤ N := by
    dsimp [N, tetDoubleArea]
    linarith only [faceDoubleArea_nonneg a b c, faceDoubleArea_nonneg a b d,
      faceDoubleArea_nonneg b c d]
  have hfacele2 := pow_le_pow_left₀ (faceDoubleArea_nonneg a c d) hfacele 2
  have hL : 0 ≤ w.normSq := normSq_nonneg w
  have h : D ^ 2 ≤ w.normSq * N ^ 2 := by
    rw [hface] at hfacele2
    have hdet : D ^ 2 ≤ w.normSq * n.normSq := by linarith only [hC]
    exact hdet.trans (mul_le_mul_of_nonneg_left hfacele2 hL)
  change D ^ 2 / N ^ 3 ≤ w.normSq / N
  rcases (tetDoubleArea_nonneg a b c d).eq_or_lt with hz | hp
  · change 0 = N at hz
    rw [← hz]
    simp
  · apply (div_le_div_iff₀ (by positivity) hp).2
    have hmul := mul_le_mul_of_nonneg_right h hp.le
    nlinarith only [hmul]

private lemma sqDist_le_four {a b : Vec3} (ha : a.normSq = 1) (hb : b.normSq = 1) :
    sqDist a b ≤ 4 := by
  rw [sqDist_eq_two_sub_twice_dot ha hb]
  nlinarith only [dot_sq_le_one ha hb, sq_nonneg (a.dot b + 1)]

/-- A tetrahedron with a short edge has small score, uniformly over its
other two unit sphere vertices. -/
theorem sphereTetScore_le_shortChord (x : Fin 4 → UnitSpherePoint) :
    sphereTetScore x ≤ Real.sqrt (Real.sqrt (sqDist (sphereVec (x 0)) (sphereVec (x 1)))) / 4 := by
  let a (i : Fin 4) := sphereVec (x i)
  let E := sqDist (a 0) (a 1)
  let U := Real.sqrt E
  let T := Real.sqrt U
  let S := sphereTetScore x
  let N := tetDoubleArea (a 0) (a 1) (a 2) (a 3)
  have hu (i : Fin 4) : (a i).normSq = 1 := sphereVec_normSq (x i)
  have hE0 : 0 ≤ E := normSq_nonneg _
  have hE4 : E ≤ 4 := sqDist_le_four (hu 0) (hu 1)
  have hS0 : 0 ≤ S := tetScore_nonneg _ _ _ _
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU2 : U ^ 2 = E := Real.sq_sqrt hE0
  have hUle2 : U ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num; exact hE4)
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : T ^ 2 = U := Real.sq_sqrt hU0
  change S ≤ T / 4
  rcases hE0.eq_or_lt with hE | hE
  · have heq : a 0 = a 1 := (sqDist_eq_zero_iff _ _).1 hE.symm
    have hz : S = 0 := by
      change tetScore (a 0) (a 1) (a 2) (a 3) = 0
      rw [heq]
      apply tetScore_eq_zero_of_tetDet_eq_zero
      simp [tetDet, det3]
    rw [hz]
    positivity
  let edge (i j : Fin 4) := sqDist (a i) (a j)
  obtain ⟨⟨i, j⟩, -, hmaxIJ⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4 × Fin 4)) (fun p => edge p.1 p.2) Finset.univ_nonempty
  let L := edge i j
  have hmax (i j : Fin 4) : edge i j ≤ L := hmaxIJ (i, j) (Finset.mem_univ _)
  have hL : 0 < L := hE.trans_le (hmax 0 1)
  have hij : i ≠ j := by
    intro heq
    have hz : edge i j = 0 := (sqDist_eq_zero_iff _ _).2 (congrArg a heq)
    exact hL.ne' hz
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_first_pair_four i j hij
  have hL_eq : edge (σ 0) (σ 1) = L := by rw [hσ0, hσ1]
  have hLpos : 0 < edge (σ 0) (σ 1) := hL_eq ▸ hL
  have hperm : tetScore (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) = S :=
    sphereTetScore_perm x σ
  by_cases hcase : U ≤ L
  · have hNA : tetDoubleArea (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) = N :=
      tetraExpression_perm tetDoubleArea area_swap_first area_swap_middle area_swap_last a σ
    have h₁ := tetScore_le_area_div_edgeSq (c := a (σ 2)) (d := a (σ 3)) hLpos
    change tetScore (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) ≤
      tetDoubleArea (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) / (16 * edge (σ 0) (σ 1)) at h₁
    rw [hperm, hNA, hL_eq] at h₁
    have h₂ : S ≤ E / N := tetScore_le_edgeSq_div_area (a 0) (a 1) (a 2) (a 3)
    rcases (tetDoubleArea_nonneg (a 0) (a 1) (a 2) (a 3)).eq_or_lt with hN | hN
    · change 0 = N at hN
      rw [← hN] at h₂
      simp only [div_zero] at h₂
      exact h₂.trans (by positivity)
    · change 0 < N at hN
      have hProd : S ^ 2 ≤ E / (16 * L) := by
        calc
          _ = S * S := by ring
          _ ≤ (N / (16 * L)) * (E / N) := mul_le_mul h₁ h₂ hS0 (by positivity)
          _ = _ := by field_simp [hN.ne']
      apply (pow_le_pow_iff_left₀ hS0 (by positivity) (by decide : (2 : ℕ) ≠ 0)).1
      have hDen : E / (16 * L) ≤ U / 16 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        have hm := mul_le_mul_of_nonneg_left hcase hU0
        nlinarith only [hU2, hm]
      rw [div_pow, hT2]
      norm_num
      exact hProd.trans hDen
  · have hL2 : L < 2 := (lt_of_not_ge hcase).trans_le hUle2
    have hL4 : edge (σ 0) (σ 1) < 4 := by rw [hL_eq]; linarith only [hL2]
    have hm (i j : Fin 4) : edge (σ i) (σ j) ≤ edge (σ 0) (σ 1) := by
      rw [hL_eq]
      exact hmax _ _
    have hh := tetScore_le_chord_bound (hu (σ 0)) (hu (σ 1)) (hu (σ 2)) (hu (σ 3))
      hLpos hL4 (hm 0 2) (hm 1 2) (hm 0 3) (hm 1 3)
    change tetScore (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) ≤
      Real.sqrt (edge (σ 0) (σ 1)) / (8 * Real.sqrt (4 - edge (σ 0) (σ 1))) at hh
    rw [hperm, hL_eq] at hh
    have hsqrt : Real.sqrt L ≤ T := Real.sqrt_le_sqrt (le_of_not_ge hcase)
    have hden : (4 : ℝ) ≤ 8 * Real.sqrt (4 - L) := by
      have h := Real.sqrt_le_sqrt (show 1 ≤ 4 - L by linarith only [hL2])
      rw [Real.sqrt_one] at h
      linarith only [h]
    exact hh.trans ((div_le_div_of_nonneg_right hsqrt (by linarith only [hden])).trans
      (div_le_div_of_nonneg_left hT0 (by norm_num) hden))

set_option maxRecDepth 2048 in
-- The first two entries in the explicit tetrahedron are reduced in the score formula.
theorem tetScore_le_shortChord {a b c d : Vec3} (ha : a.normSq = 1) (hb : b.normSq = 1)
    (hc : c.normSq = 1) (hd : d.normSq = 1) :
    tetScore a b c d ≤ Real.sqrt (Real.sqrt (sqDist a b)) / 4 := by
  let y : Fin 4 → UnitSpherePoint :=
    ![unitSpherePointOfVec a ha, unitSpherePointOfVec b hb,
      unitSpherePointOfVec c hc, unitSpherePointOfVec d hd]
  have h := sphereTetScore_le_shortChord y
  change tetScore (sphereVec (y 0)) (sphereVec (y 1)) (sphereVec (y 2)) (sphereVec (y 3)) ≤ _ at h
  have h₀ : sphereVec (y 0) = a := sphereVec_unitSpherePointOfVec a ha
  have h₁ : sphereVec (y 1) = b := sphereVec_unitSpherePointOfVec b hb
  have h₂ : sphereVec (y 2) = c := sphereVec_unitSpherePointOfVec c hc
  have h₃ : sphereVec (y 3) = d := sphereVec_unitSpherePointOfVec d hd
  rwa [h₀, h₁, h₂, h₃] at h

set_option maxHeartbeats 1000000 in
-- The two types of tetrahedra are counted using the explicit tuple enumeration.
private lemma sixScore_le_first_chord (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    sixScore x ≤ 6 * (Real.sqrt (Real.sqrt (sqDist (x 0) (x 1))) / 4) +
      9 / (48 * Real.sqrt 3) := by
  let A := Real.sqrt (Real.sqrt (sqDist (x 0) (x 1))) / 4
  let B := 1 / (48 * Real.sqrt 3)
  let rhs (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) := if t.1 = 0 ∧ t.2.1 = 1 then A else B
  have hsum : (∑ t ∈ fourLabels, rhs t) = 6 * A + 9 / (48 * Real.sqrt 3) := by
    norm_num [rhs, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton]
    unfold B
    ring
  unfold sixScore
  change _ ≤ 6 * A + 9 / (48 * Real.sqrt 3)
  rw [← hsum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t.1 = 0 ∧ t.2.1 = 1
  · rw [show rhs t = A from ite_eq_left ht, ht.1, ht.2]
    exact tetScore_le_shortChord (hu 0) (hu 1) (hu _) (hu _)
  · rw [show rhs t = B from ite_eq_right ht]
    exact tetScore_le_regular _ _ _ _

private lemma short_pair_constant_lt : 6 * ((1 : ℝ) / 256 / 4) + 9 / (48 * Real.sqrt 3) <
    6 / (2 + Real.sqrt 3) ^ 3 := by
  let g := Real.sqrt 3
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hg2 : g ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgl : 17 / 10 ≤ g := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 10) hg0.le
      (by decide : (2 : ℕ) ≠ 0)).1
    rw [hg2]
    norm_num
  change 6 * ((1 : ℝ) / 256 / 4) + 9 / (48 * g) < 6 / (2 + g) ^ 3
  have hNum : 6 * ((1 : ℝ) / 256 / 4) + 9 / (48 * g) = (3 * g + 96) / (512 * g) := by
    field_simp [hg0.ne']
    ring
  rw [hNum]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hK : (2 + g) ^ 3 = 26 + 15 * g := by linear_combination (6 + g) * hg2
  rw [hK]
  nlinarith only [hgl, hg2]

set_option maxRecDepth 2048 in
-- Relabeling into the first two slots unfolds the finite score expression.
/-- An explicit short-chord condition forces a strictly suboptimal score. -/
theorem sixScore_lt_octahedron_of_short_chord (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    {i j : Fin 6} (hij : i ≠ j) (hlength : sqDist (x i) (x j) ≤ ((1 : ℝ) / 256) ^ 4) :
    sixScore x < 6 / (2 + Real.sqrt 3) ^ 3 := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_first_pair_six i j hij
  have hshort : Real.sqrt (Real.sqrt (sqDist (x i) (x j))) ≤ 1 / 256 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    convert hlength using 1
    ring
  have hbound := sixScore_le_first_chord (x ∘ σ) (fun i => hu (σ i))
  rw [sixScore_perm] at hbound
  simp only [Function.comp_apply, hσ0, hσ1] at hbound
  exact lt_of_le_of_lt (by linarith only [hbound, hshort]) short_pair_constant_lt

set_option maxRecDepth 2048 in
-- The comparison value expands to a finite sum if the elaborator unfolds it.
/-- All six points are explicitly separated in a sphere configuration
whose mean score is at least the octahedral value. -/
theorem sqDist_gt_of_octahedral_score (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    (hScore : 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ≤ meanSphericity x)
    {i j : Fin 6} (hij : i ≠ j) :
    ((1 : ℝ) / 256) ^ 4 < sqDist (x i) (x j) := by
  by_contra! h
  have hlt := sixScore_lt_octahedron_of_short_chord x hu hij h
  have hk : 0 < 8 * Real.pi / 15 := by positivity
  have hlt' : meanSphericity x < meanSphericity octahedron := by
    rw [meanSphericity, meanSphericity, octahedron_sixScore]
    exact mul_lt_mul_of_pos_left hlt hk
  rw [octahedron_meanSphericity] at hlt'
  exact (not_lt_of_ge hScore) hlt'

end BaoFour
