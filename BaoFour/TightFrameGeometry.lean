import BaoFour.GramScore
import BaoFour.TightFrameBound
import BaoFour.Relabeling

/-! Scoring the block Gram matrix of two orthonormal triples. -/

namespace BaoFour

/-- The Gram matrix for two orthonormal triples with a cyclic cross block. -/
def tightFrameGram (a b c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, -a, -b, -c;
     0, 1, 0, -c, -a, -b;
     0, 0, 1, -b, -c, -a;
     -a, -c, -b, 1, 0, 0;
     -b, -a, -c, 0, 1, 0;
     -c, -b, -a, 0, 0, 1]

private def params (a b c : ℝ) : Prop := a + b + c = 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 1

private lemma params_cycle {a b c : ℝ} (h : params a b c) : params b c a := by
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private lemma params_swap {a b c : ℝ} (h : params a b c) : params a c b := by
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private lemma face_mixed {a b c : ℝ} (h : params a b c) :
    Real.sqrt (faceAreaSqOfEdges 2 (2 + 2 * a) (2 + 2 * b)) = tightFrameFace c := by
  unfold tightFrameFace
  congr 1
  unfold faceAreaSqOfEdges
  linear_combination (3 + a + b - c) * h.1 - 2 * h.2

private lemma face_mixed' {a b c : ℝ} (h : params a b c) :
    Real.sqrt (faceAreaSqOfEdges (2 + 2 * a) (2 + 2 * b) 2) = tightFrameFace c := by
  unfold tightFrameFace
  congr 1
  unfold faceAreaSqOfEdges
  linear_combination (3 + a + b - c) * h.1 - 2 * h.2

private lemma face_orthogonal : Real.sqrt (faceAreaSqOfEdges 2 2 2) = Real.sqrt 3 := by
  norm_num [faceAreaSqOfEdges]

private lemma score_three_one {a b c : ℝ} (h : params a b c) :
    tetScoreOfEdges 2 2 (2 + 2 * a) 2 (2 + 2 * b) (2 + 2 * c) =
      4 / (Real.sqrt 3 + tightFrameFace a + tightFrameFace b + tightFrameFace c) ^ 3 := by
  have hd : tetDetSqOfEdges 2 2 (2 + 2 * a) 2 (2 + 2 * b) (2 + 2 * c) = 4 := by
    unfold tetDetSqOfEdges
    dsimp only
    linear_combination (3 + a + b + c) * h.1 - 3 * h.2
  rw [tetScoreOfEdges, hd, face_orthogonal, face_mixed h, face_mixed (params_swap h),
    face_mixed (params_cycle h)]
  ac_rfl

private lemma score_one_three {a b c : ℝ} (h : params a b c) :
    tetScoreOfEdges (2 + 2 * a) (2 + 2 * b) (2 + 2 * c) 2 2 2 =
      4 / (Real.sqrt 3 + tightFrameFace a + tightFrameFace b + tightFrameFace c) ^ 3 := by
  have hd : tetDetSqOfEdges (2 + 2 * a) (2 + 2 * b) (2 + 2 * c) 2 2 2 = 4 := by
    unfold tetDetSqOfEdges
    dsimp only
    linear_combination (3 + a + b + c) * h.1 - 3 * h.2
  rw [tetScoreOfEdges, hd, face_mixed' h, face_mixed' (params_swap h),
    face_mixed' (params_cycle h), face_orthogonal]
  ac_rfl

private lemma score_two_two {a b c : ℝ} (h : params a b c) :
    tetScoreOfEdges 2 (2 + 2 * a) (2 + 2 * b) (2 + 2 * c) (2 + 2 * a) 2 =
      ((1 - a) * (1 + 3 * a)) / (tightFrameFace b + tightFrameFace c) ^ 3 / 2 := by
  have hd : tetDetSqOfEdges 2 (2 + 2 * a) (2 + 2 * b) (2 + 2 * c) (2 + 2 * a) 2 =
      4 * ((1 - a) * (1 + 3 * a)) := by
    unfold tetDetSqOfEdges
    dsimp only
    linear_combination (1 - c - b - 2 * b * c + 8 * a + 3 * a * c + 3 * a * b - a ^ 2) * h.1 +
      (-1 - 3 * a) * h.2
  rw [tetScoreOfEdges, hd, face_mixed (params_swap h), face_mixed ((params_swap (params_cycle h))),
    face_mixed' h, face_mixed' (params_cycle (params_cycle h))]
  have hadd : tightFrameFace b + tightFrameFace c + tightFrameFace c + tightFrameFace b =
      2 * (tightFrameFace b + tightFrameFace c) := by ring
  rw [hadd, mul_pow]
  norm_num
  rw [div_mul_eq_div_div]
  ring

private lemma score_two_two' {a b c : ℝ} (h : params a b c) :
    tetScoreOfEdges 2 (2 + 2 * b) (2 + 2 * a) (2 + 2 * a) (2 + 2 * c) 2 =
      ((1 - a) * (1 + 3 * a)) / (tightFrameFace b + tightFrameFace c) ^ 3 / 2 := by
  have hd : tetDetSqOfEdges 2 (2 + 2 * b) (2 + 2 * a) (2 + 2 * a) (2 + 2 * c) 2 =
      4 * ((1 - a) * (1 + 3 * a)) := by
    unfold tetDetSqOfEdges
    dsimp only
    linear_combination (1 - c - b - 2 * b * c + 8 * a + 3 * a * c + 3 * a * b - a ^ 2) * h.1 +
      (-1 - 3 * a) * h.2
  rw [tetScoreOfEdges, hd, face_mixed (params_swap (params_cycle h)), face_mixed (params_swap h),
    face_mixed' (params_swap (params_cycle h)), face_mixed' (params_swap h)]
  have hadd : tightFrameFace c + tightFrameFace b + tightFrameFace c + tightFrameFace b =
      2 * (tightFrameFace b + tightFrameFace c) := by ring
  rw [hadd, mul_pow]
  norm_num
  rw [div_mul_eq_div_div]
  ring

set_option maxHeartbeats 2000000 in
-- The finite sum is simplified through all fifteen edge patterns.
/-- The six-point score of a cyclic Gram matrix equals its three-parameter formula. -/
theorem sixScoreOfGram_tightFrameGram {a b c : ℝ}
    (hs : a + b + c = 1) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    sixScoreOfGram (tightFrameGram a b c) = tightFrameScoreFormula a b c := by
  have h : params a b c := ⟨hs, hsq⟩
  have hB := params_cycle h
  have hC := params_cycle hB
  let A := tightFrameFace a
  let B := tightFrameFace b
  let C := tightFrameFace c
  let g := Real.sqrt 3
  change sixScoreOfGram (tightFrameGram a b c) =
    (3 / 2) * (16 / (g + A + (B + C)) ^ 3 + (1 - a) * (1 + 3 * a) / (B + C) ^ 3 +
    ((1 - b) * (1 + 3 * b) / (A + C) ^ 3 + (1 - c) * (1 + 3 * c) / (A + B) ^ 3))
  norm_num [sixScoreOfGram, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton, tightFrameGram]
  simp only [score_three_one (params_swap h), score_three_one (params_swap hB),
    score_three_one (params_swap hC), score_one_three h, score_one_three hB, score_one_three hC,
    score_two_two h, score_two_two (params_swap h), score_two_two hB, score_two_two hC,
    score_two_two' hB, score_two_two' (params_swap hB), score_two_two' hC,
    score_two_two' (params_swap hC)]
  dsimp only [g, A, B, C]
  simp only [add_assoc, add_comm, add_left_comm]
  ring

private lemma scoreFormula_cycle (a b c : ℝ) :
    tightFrameScoreFormula b c a = tightFrameScoreFormula a b c := by
  unfold tightFrameScoreFormula
  dsimp only
  simp only [add_assoc, add_comm, add_left_comm]

private lemma scoreFormula_le_unsorted {a b c : ℝ} (hs : a + b + c = 1)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    tightFrameScoreFormula a b c ≤ 6 / (2 + Real.sqrt 3) ^ 3 ∧
      (tightFrameScoreFormula a b c = 6 / (2 + Real.sqrt 3) ^ 3 →
        (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
          (a = 0 ∧ b = 0 ∧ c = 1)) := by
  have h : params a b c := ⟨hs, hsq⟩
  by_cases ha : b ≤ a ∧ c ≤ a
  · obtain ⟨hle, heq⟩ := tightFrameScoreFormula_le hs hsq ha.1 ha.2
    exact ⟨hle, fun hh => Or.inl (heq hh)⟩
  by_cases hb : c ≤ b ∧ a ≤ b
  · have hB := params_cycle h
    obtain ⟨hle, heq⟩ := tightFrameScoreFormula_le hB.1 hB.2 hb.1 hb.2
    rw [scoreFormula_cycle] at hle heq
    exact ⟨hle, fun hh => Or.inr (Or.inl ⟨(heq hh).2.2, (heq hh).1, (heq hh).2.1⟩)⟩
  · have hC := params_cycle (params_cycle h)
    have hac : a ≤ c := by
      by_contra! hc
      have hab : a < b := lt_of_not_ge (fun hba => ha ⟨hba, hc.le⟩)
      exact hb ⟨hc.le.trans hab.le, hab.le⟩
    have hbc : b ≤ c := by
      by_contra! hc
      exact hb ⟨hc.le, hac.trans hc.le⟩
    obtain ⟨hle, heq⟩ := tightFrameScoreFormula_le hC.1 hC.2 hac hbc
    rw [scoreFormula_cycle, scoreFormula_cycle] at hle heq
    exact ⟨hle, fun hh => Or.inr (Or.inr ⟨(heq hh).2.1, (heq hh).2.2, (heq hh).1⟩)⟩

private lemma neg_of_dot_neg_one {x y : Vec3} (hx : x.normSq = 1) (hy : y.normSq = 1)
    (hdot : x.dot y = -1) : y = -x := by
  simp only [Vec3.normSq, Vec3.dot] at hx hy hdot
  have h : (x.x + y.x) ^ 2 + (x.y + y.y) ^ 2 + (x.z + y.z) ^ 2 = 0 := by
    nlinarith only [hx, hy, hdot]
  have hX : y.x = -x.x := by
    nlinarith only [h, sq_nonneg (x.y + y.y), sq_nonneg (x.z + y.z)]
  have hY : y.y = -x.y := by
    nlinarith only [h, sq_nonneg (x.x + y.x), sq_nonneg (x.z + y.z)]
  have hZ : y.z = -x.z := by
    nlinarith only [h, sq_nonneg (x.x + y.x), sq_nonneg (x.y + y.y)]
  cases x
  cases y
  simp only at hX hY hZ
  congr 1

private lemma octa_of_pair_order {x : Fin 6 → Vec3}
    (hu : ∀ i, (x i).normSq = 1) (f : Fin 6 → Fin 6) (hf : Function.Bijective f)
    (h01 : (x (f 0)).dot (x (f 1)) = -1)
    (h23 : (x (f 2)).dot (x (f 3)) = -1)
    (h45 : (x (f 4)).dot (x (f 5)) = -1)
    (h02 : (x (f 0)).dot (x (f 2)) = 0)
    (h04 : (x (f 0)).dot (x (f 4)) = 0)
    (h24 : (x (f 2)).dot (x (f 4)) = 0) : IsOctahedron x := by
  have hp := neg_of_dot_neg_one (hu _) (hu _) h01
  have hq := neg_of_dot_neg_one (hu _) (hu _) h23
  have hr := neg_of_dot_neg_one (hu _) (hu _) h45
  refine ⟨x (f 0), x (f 2), x (f 4), Equiv.ofBijective f hf,
    hu _, hu _, hu _, h02, h04, h24, ?_⟩
  intro i
  fin_cases i <;> first | rfl | exact hp | exact hq | exact hr

private lemma octa_of_tightFrameGram {x : Fin 6 → Vec3} (hu : ∀ i, (x i).normSq = 1)
    {a b c : ℝ} (hG : (fun i j => (x i).dot (x j)) = tightFrameGram a b c)
    (he : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1)) : IsOctahedron x := by
  have entry (i j : Fin 6) := congrFun (congrFun hG i) j
  have h02 : (x 0).dot (x 1) = 0 := by simpa [tightFrameGram] using entry 0 1
  have h04 : (x 0).dot (x 2) = 0 := by simpa [tightFrameGram] using entry 0 2
  have h24 : (x 1).dot (x 2) = 0 := by simpa [tightFrameGram] using entry 1 2
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine octa_of_pair_order hu ![0, 3, 1, 4, 2, 5] (by decide +kernel) ?_ ?_ ?_ h02 h04 h24
    · simpa [tightFrameGram] using entry 0 3
    · simpa [tightFrameGram] using entry 1 4
    · simpa [tightFrameGram] using entry 2 5
  · refine octa_of_pair_order hu ![0, 4, 1, 5, 2, 3] (by decide +kernel) ?_ ?_ ?_ h02 h04 h24
    · simpa [tightFrameGram] using entry 0 4
    · simpa [tightFrameGram] using entry 1 5
    · simpa [tightFrameGram] using entry 2 3
  · refine octa_of_pair_order hu ![0, 5, 1, 3, 2, 4] (by decide +kernel) ?_ ?_ ?_ h02 h04 h24
    · simpa [tightFrameGram] using entry 0 5
    · simpa [tightFrameGram] using entry 1 3
    · simpa [tightFrameGram] using entry 2 4

/-- The sharp bound and its equality case for a sphere configuration whose Gram
matrix can be relabelled to the cyclic block form. -/
theorem cyclicGram_meanSphericity_le {x : Fin 6 → Vec3} (hu : ∀ i, (x i).normSq = 1)
    {σ : Equiv.Perm (Fin 6)} {a b c : ℝ} (hs : a + b + c = 1)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hG : (fun i j => (x (σ i)).dot (x (σ j))) = tightFrameGram a b c) :
    meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
      (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) := by
  have hu' : ∀ i, ((x ∘ σ) i).normSq = 1 := fun i => hu (σ i)
  have hScore : sixScore x = tightFrameScoreFormula a b c := by
    rw [← sixScore_perm x σ, sixScore_eq_gram_formula _ hu']
    change sixScoreOfGram (fun i j => (x (σ i)).dot (x (σ j))) = _
    rw [hG, sixScoreOfGram_tightFrameGram hs hsq]
  obtain ⟨hle, heq⟩ := scoreFormula_le_unsorted hs hsq
  let M := 6 / (2 + Real.sqrt 3) ^ 3
  let k := 8 * Real.pi / 15
  have hk : 0 < k := by dsimp [k]; positivity
  have hScale : 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) = k * M := by
    dsimp [k, M]
    have hK : 0 < 2 + Real.sqrt 3 := by positivity
    field_simp [hK.ne']
    ring
  refine ⟨?_, ⟨?_, meanSphericity_eq_of_isOctahedron⟩⟩
  · rw [meanSphericity, hScale, hScore]
    exact mul_le_mul_of_nonneg_left hle hk.le
  · intro hEq
    rw [meanSphericity, hScale, hScore] at hEq
    have hLean : tightFrameScoreFormula a b c = M :=
      mul_left_cancel₀ hk.ne' hEq
    obtain ⟨u, v, w, τ, h1, h2, h3, h12, h13, h23, h⟩ :=
      octa_of_tightFrameGram hu' hG (heq hLean)
    exact ⟨u, v, w, τ.trans σ, h1, h2, h3, h12, h13, h23, h⟩

end BaoFour
