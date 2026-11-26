import BaoFour.GlobalBound

/-! The planar orthogonal complement of the normalized coordinates and the
constant direction of a centered six-point tight frame. -/

namespace BaoFour

open scoped BigOperators ComplexConjugate

private abbrev E6 := EuclideanSpace ℝ (Fin 6)

private theorem real_inner_e6 (p q : E6) :
    inner ℝ p q = ∑ i, p.ofLp i * q.ofLp i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private theorem orthonormal_extend4 (v : Fin 4 → E6) (h : Orthonormal ℝ v) :
    ∃ B : OrthonormalBasis (Fin 6) ℝ E6, ∀ i : Fin 4, B (Fin.castLE (by decide) i) = v i := by
  let s : Set (Fin 6) := {i | i.val < 4}
  let w : Fin 6 → E6 := fun i ↦ if h : i.val < 4 then v ⟨i.val, h⟩ else 0
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : (i : Fin 6).val < 4 := i.property
    have hj : (j : Fin 6).val < 4 := j.property
    simp only [Set.domRestrict_apply, w, dite_eq_left hi, dite_eq_left hj, orthonormal_iff_ite.mp h]
    have heq : (⟨(i : Fin 6).val, hi⟩ : Fin 4) = ⟨(j : Fin 6).val, hj⟩ ↔ i = j := by
      simp only [Fin.ext_iff, Subtype.ext_iff]
    rw [if_congr heq rfl rfl]
  obtain ⟨B, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  refine ⟨B, fun i ↦ ?_⟩
  have hmem : Fin.castLE (by decide : 4 ≤ 6) i ∈ s := i.isLt
  simpa [w, i.isLt] using hb _ hmem

private theorem orthonormal_columns (B : OrthonormalBasis (Fin 6) ℝ E6) (i j : Fin 6) :
    (∑ k, (B k).ofLp i * (B k).ofLp j) = if i = j then 1 else 0 := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have h := B.repr.inner_map_map ei ej
  have hcoord (l k : Fin 6) :
      (B.repr (EuclideanSpace.single l (1 : ℝ))).ofLp k = (B k).ofLp l := by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [real_inner_e6] at h
  calc
    _ = inner ℝ ei ej := by simpa only [ei, ej, hcoord] using h
    _ = _ := by simp [ei, ej, EuclideanSpace.inner_single_right, eq_comm]

private lemma fin6_sum_apply (f : Fin 6 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- A centered six-point unit tight frame has a planar complement represented
by six unit phases with vanishing first and second power sums. -/
theorem exists_tightFrame_phases (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (hs : firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0)
    (hA : secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ z : Fin 6 → ℂ, (∀ i, ‖z i‖ = 1) ∧ (∑ i, z i) = 0 ∧
      (∑ i, (z i) ^ 2) = 0 ∧ ∀ i j,
        (x i).dot (x j) =
          2 * (if i = j then 1 else 0) - 1 / 3 - 2 / 3 * (z i * conj (z j)).re := by
  let a (i : Fin 6) := (x i).x
  let b (i : Fin 6) := (x i).y
  let c (i : Fin 6) := (x i).z
  have hsA : ∑ i, a i = 0 := by
    have h := congrFun hs 0
    simpa [fin6_sum_apply, a, firstMoment, sumX] using h
  have hsB : ∑ i, b i = 0 := by
    have h := congrFun hs 1
    simpa [fin6_sum_apply, b, firstMoment, sumY] using h
  have hsC : ∑ i, c i = 0 := by
    have h := congrFun hs 2
    simpa [fin6_sum_apply, c, firstMoment, sumZ] using h
  have hentry (i j : Fin 3) := congrArg (fun (M : Matrix (Fin 3) (Fin 3) ℝ) ↦ M i j) hA
  have hAA : ∑ i, a i * a i = 2 := by
    simpa [fin6_sum_apply, a, secondMoment, momentXX, pow_two] using hentry 0 0
  have hBB : ∑ i, b i * b i = 2 := by
    simpa [fin6_sum_apply, b, secondMoment, momentYY, pow_two] using hentry 1 1
  have hCC : ∑ i, c i * c i = 2 := by
    simpa [fin6_sum_apply, c, secondMoment, momentZZ, pow_two] using hentry 2 2
  have hAB : ∑ i, a i * b i = 0 := by
    simpa [fin6_sum_apply, a, b, secondMoment, momentXY] using hentry 0 1
  have hAC : ∑ i, a i * c i = 0 := by
    simpa [fin6_sum_apply, a, c, secondMoment, momentXZ] using hentry 0 2
  have hBC : ∑ i, b i * c i = 0 := by
    simpa [fin6_sum_apply, b, c, secondMoment, momentYZ] using hentry 1 2
  have hBA : ∑ i, b i * a i = 0 := by simpa only [mul_comm] using hAB
  have hCA : ∑ i, c i * a i = 0 := by simpa only [mul_comm] using hAC
  have hCB : ∑ i, c i * b i = 0 := by simpa only [mul_comm] using hBC
  let k := Real.sqrt (1 / 6)
  let l := Real.sqrt (1 / 2)
  have hk : k ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hl : l ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    norm_num at hk
  let w0 : E6 := WithLp.toLp 2 (fun _ ↦ k)
  let w1 : E6 := WithLp.toLp 2 (fun i ↦ l * a i)
  let w2 : E6 := WithLp.toLp 2 (fun i ↦ l * b i)
  let w3 : E6 := WithLp.toLp 2 (fun i ↦ l * c i)
  let w : Fin 4 → E6 := ![w0, w1, w2, w3]
  have hfactor (p q : Fin 6 → ℝ) (s t : ℝ) :
      (∑ i, (s * p i) * (t * q i)) = (s * t) * ∑ i, p i * q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hleft (p : Fin 6 → ℝ) :
      (∑ i, k * (l * p i)) = (k * l) * ∑ i, p i := by
    simp only [Finset.mul_sum, mul_assoc]
  have hright (p : Fin 6 → ℝ) :
      (∑ i, (l * p i) * k) = (k * l) * ∑ i, p i := by
    simpa only [mul_comm (l * _) k] using hleft p
  have hw : Orthonormal ℝ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j
    all_goals
      rw [real_inner_e6]
      norm_num [w, w0, w1, w2, w3, hleft, hright, hfactor,
        hsA, hsB, hsC, hAA, hBB, hCC, hAB, hAC, hBC, hBA, hCA, hCB, nsmul_eq_mul]
    all_goals
      rw [← pow_two]
      norm_num [hk, hl]
  obtain ⟨B, hB⟩ := orthonormal_extend4 w hw
  have hB0 : B 0 = w0 := hB 0
  have hB1 : B 1 = w1 := hB 1
  have hB2 : B 2 = w2 := hB 2
  have hB3 : B 3 = w3 := hB 3
  let p (i : Fin 6) := (B 4).ofLp i
  let q (i : Fin 6) := (B 5).ofLp i
  have hbinner (i j : Fin 6) := orthonormal_iff_ite.mp B.orthonormal i j
  have hpSum : ∑ i, p i = 0 := by
    have h := hbinner 0 4
    rw [real_inner_e6, hB0] at h
    change (∑ i, k * p i) = 0 at h
    rw [← Finset.mul_sum, mul_eq_zero] at h
    exact h.resolve_left hk0
  have hqSum : ∑ i, q i = 0 := by
    have h := hbinner 0 5
    rw [real_inner_e6, hB0] at h
    change (∑ i, k * q i) = 0 at h
    rw [← Finset.mul_sum, mul_eq_zero] at h
    exact h.resolve_left hk0
  have hpp : ∑ i, p i * p i = 1 := by
    have h := hbinner 4 4
    rw [real_inner_e6] at h
    exact h
  have hqq : ∑ i, q i * q i = 1 := by
    have h := hbinner 5 5
    rw [real_inner_e6] at h
    exact h
  have hpq : ∑ i, p i * q i = 0 := by
    have h := hbinner 4 5
    rw [real_inner_e6] at h
    exact h
  have hcol (i j : Fin 6) :
      1 / 6 + 1 / 2 * (x i).dot (x j) + p i * p j + q i * q j =
        if i = j then 1 else 0 := by
    have h := orthonormal_columns B i j
    rw [fin6_sum_apply] at h
    rw [hB0, hB1, hB2, hB3] at h
    change k * k + (l * a i) * (l * a j) + (l * b i) * (l * b j) +
      (l * c i) * (l * c j) + p i * p j + q i * q j = _ at h
    change 1 / 6 + 1 / 2 * (a i * a j + b i * b j + c i * c j) +
      p i * p j + q i * q j = _
    linear_combination h - hk - (a i * a j + b i * b j + c i * c j) * hl
  let ρ := Real.sqrt 3
  have hρ : ρ ^ 2 = 3 := by dsimp [ρ]; norm_num
  let z (i : Fin 6) : ℂ := ⟨ρ * p i, ρ * q i⟩
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro i
    have hdiag := hcol i i
    rw [ite_eq_left rfl] at hdiag
    have hs := hu i
    change a i ^ 2 + b i ^ 2 + c i ^ 2 = 1 at hs
    change 1 / 6 + 1 / 2 * (a i * a i + b i * b i + c i * c i) +
      p i * p i + q i * q i = 1 at hdiag
    have hnorm : Complex.normSq (z i) = 1 := by
      simp only [Complex.normSq_apply, z]
      linear_combination 3 * hdiag - 3 / 2 * hs + (p i ^ 2 + q i ^ 2) * hρ
    rw [Complex.norm_def, hnorm, Real.sqrt_one]
  · apply Complex.ext
    · simp [z, Complex.re_sum, ← Finset.mul_sum, hpSum]
    · simp [z, Complex.im_sum, ← Finset.mul_sum, hqSum]
  · apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.re_sum, Complex.zero_re, z]
      simp_rw [show ∀ i, (ρ * p i) * (ρ * p i) - (ρ * q i) * (ρ * q i) =
        ρ ^ 2 * (p i * p i - q i * q i) from fun i ↦ by ring]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hpp, hqq, sub_self, mul_zero]
    · simp only [pow_two, Complex.mul_im, Complex.im_sum, Complex.zero_im, z]
      simp_rw [show ∀ i, (ρ * p i) * (ρ * q i) + (ρ * q i) * (ρ * p i) =
        (2 * ρ ^ 2) * (p i * q i) from fun i ↦ by ring]
      rw [← Finset.mul_sum, hpq, mul_zero]
  · intro i j
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change (x i).dot (x j) = 2 * (if i = j then 1 else 0) - 1 / 3 -
      2 / 3 * ((ρ * p i) * (ρ * p j) - (ρ * q i) * -(ρ * q j))
    linear_combination 2 * hcol i j + (2 / 3 * (p i * p j + q i * q j)) * hρ

end BaoFour
