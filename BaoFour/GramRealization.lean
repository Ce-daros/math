import BaoFour.GramScore
import BaoFour.Octahedron

/-! Realization of rank-at-most-three correlation matrices on the unit sphere. -/

namespace BaoFour

/-- Every positive semidefinite unit-diagonal matrix of rank at most three is
the Gram matrix of six unit vectors in three dimensions. -/
theorem exists_configuration_of_gram (G : Matrix (Fin 6) (Fin 6) ℝ)
    (hP : G.PosSemidef) (hR : G.rank ≤ 3) (hD : ∀ i, G i i = 1) :
    ∃ x : Fin 6 → Vec3, (∀ i, (x i).normSq = 1) ∧ configurationGram x = G := by
  classical
  let hH := hP.isHermitian
  let eig := hH.eigenvalues
  let U : Matrix (Fin 6) (Fin 6) ℝ := hH.eigenvectorUnitary.val
  let S := {k : Fin 6 // eig k ≠ 0}
  have hcard : Fintype.card S ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_fin, ← hH.rank_eq_card_non_zero_eigs]
    exact hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let C (i : Fin 6) (k : S) : ℝ := U i k.1 * Real.sqrt (eig k.1)
  let B (i : Fin 6) : Fin 3 → ℝ := Function.extend e (C i) (fun _ => 0)
  let x (i : Fin 6) : Vec3 := ⟨B i 0, B i 1, B i 2⟩
  have hSpect : G = U * Matrix.diagonal eig * U.transpose := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U, eig]
      using hH.spectral_theorem
  have heig (k : Fin 6) : 0 ≤ eig k := hP.eigenvalues_nonneg k
  have hDot (i j : Fin 6) : (x i).dot (x j) = G i j := by
    have h₁ : (x i).dot (x j) = ∑ k : Fin 3, B i k * B j k := by
      simp [x, Vec3.dot, Fin.sum_univ_three]
    rw [h₁, hSpect, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    calc
      _ = ∑ k ∈ Finset.univ.image e, B i k * B j k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hOutside : ¬ ∃ a, e a = k := by simpa using hk
        simp only [B, Function.extend_apply' _ _ _ hOutside, zero_mul]
      _ = ∑ k : S, U i k.1 * eig k.1 * U j k.1 := by
        rw [Finset.sum_image e.injective.injOn]
        apply Finset.sum_congr rfl
        intro k _
        have hB (i : Fin 6) : B i (e k) = C i k := e.injective.extend_apply _ _ k
        rw [hB, hB]
        dsimp [C]
        calc
          _ = U i k.1 * (Real.sqrt (eig k.1)) ^ 2 * U j k.1 := by ring
          _ = _ := by rw [Real.sq_sqrt (heig _)]
      _ = ∑ k : Fin 6, U i k * eig k * U j k := by
        have hFilter : (∑ k ∈ (Finset.univ.filter fun k : Fin 6 => eig k ≠ 0),
              U i k * eig k * U j k) = ∑ k : S, U i k.1 * eig k.1 * U j k.1 :=
          Finset.sum_subtype _ (by simp) _
        rw [← hFilter]
        apply Finset.sum_filter_of_ne
        intro k _ hn hz
        apply hn
        rw [hz, mul_zero, zero_mul]
  refine ⟨x, fun i => ?_, ?_⟩
  · simpa [Vec3.normSq, Vec3.dot, pow_two] using (hDot i i).trans (hD i)
  · exact funext (fun i => funext (hDot i))


/-- Equality in the Gram formulation means a simultaneous relabeling of
the rows and columns of the standard octahedral Gram matrix. -/
def IsOctahedralGram (G : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 6), G.submatrix σ σ = configurationGram octahedron

private lemma neg_of_dot_eq_neg_one {u v : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (h : u.dot v = -1) : v = -u := by
  simp only [Vec3.normSq, Vec3.dot] at hu hv h
  have hsum : (v.x + u.x) ^ 2 + (v.y + u.y) ^ 2 + (v.z + u.z) ^ 2 = 0 := by
    nlinarith only [hu, hv, h]
  have hx : v.x = -u.x := by
    nlinarith only [hsum, sq_nonneg (v.y + u.y), sq_nonneg (v.z + u.z)]
  have hy : v.y = -u.y := by
    nlinarith only [hsum, sq_nonneg (v.x + u.x), sq_nonneg (v.z + u.z)]
  have hz : v.z = -u.z := by
    nlinarith only [hsum, sq_nonneg (v.x + u.x), sq_nonneg (v.y + u.y)]
  cases v with
  | mk vx vy vz =>
    change vx = -u.x at hx
    change vy = -u.y at hy
    change vz = -u.z at hz
    rw [hx, hy, hz]
    rfl

theorem isOctahedron_iff_octahedralGram (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1) :
    IsOctahedron x ↔ IsOctahedralGram (configurationGram x) := by
  constructor
  · rintro ⟨u, v, w, σ, hu', hv', hw', huv, huw, hvw, hx⟩
    refine ⟨σ, ?_⟩
    ext i j
    have hself (a : Vec3) : a.dot a = a.normSq := by simp [Vec3.dot, Vec3.normSq, pow_two]
    change (x (σ i)).dot (x (σ j)) = (octahedron i).dot (octahedron j)
    rw [hx, hx]
    have hvu : v.dot u = 0 := by rwa [dot_comm v u]
    have hwu : w.dot u = 0 := by rwa [dot_comm w u]
    have hwv : w.dot v = 0 := by rwa [dot_comm w v]
    fin_cases i <;> fin_cases j <;> norm_num [octahedron] <;>
      simp only [dot_neg_left, dot_neg_right, hself, normSq_neg, hu', hv', hw',
        huv, huw, hvw, hvu, hwu, hwv] <;>
      norm_num [e₁, e₂, e₃, ne₁, ne₂, ne₃, Vec3.dot, Vec3.normSq]
  · rintro ⟨σ, h⟩
    have hentry (i j : Fin 6) :
        (x (σ i)).dot (x (σ j)) = (octahedron i).dot (octahedron j) := by
      exact congrFun (congrFun h i) j
    have hab : (x (σ 0)).dot (x (σ 2)) = 0 := by
      simpa [octahedron, e₁, e₂, Vec3.dot] using hentry 0 2
    have hac : (x (σ 0)).dot (x (σ 4)) = 0 := by
      simpa [octahedron, e₁, e₃, Vec3.dot] using hentry 0 4
    have hbc : (x (σ 2)).dot (x (σ 4)) = 0 := by
      simpa [octahedron, e₂, e₃, Vec3.dot] using hentry 2 4
    have hneg₁ : x (σ 1) = -x (σ 0) := by
      apply neg_of_dot_eq_neg_one (hu _) (hu _)
      simpa [octahedron, e₁, ne₁, Vec3.dot] using hentry 0 1
    have hneg₂ : x (σ 3) = -x (σ 2) := by
      apply neg_of_dot_eq_neg_one (hu _) (hu _)
      simpa [octahedron, e₂, ne₂, Vec3.dot] using hentry 2 3
    have hneg₃ : x (σ 5) = -x (σ 4) := by
      apply neg_of_dot_eq_neg_one (hu _) (hu _)
      simpa [octahedron, e₃, ne₃, Vec3.dot] using hentry 4 5
    refine ⟨x (σ 0), x (σ 2), x (σ 4), σ, hu _, hu _, hu _, hab, hac, hbc, ?_⟩
    intro i
    fin_cases i <;> first | rfl | exact hneg₁ | exact hneg₂ | exact hneg₃

/-- The exact matrix optimization equivalent to the original six-point conjecture. -/
theorem conjecture_iff_gram :
    BaoFourConjecture ↔
      ∀ G : Matrix (Fin 6) (Fin 6) ℝ, G.PosSemidef → G.rank ≤ 3 → (∀ i, G i i = 1) →
        sixScoreOfGram G ≤ 6 / (2 + Real.sqrt 3) ^ 3 ∧
        (sixScoreOfGram G = 6 / (2 + Real.sqrt 3) ^ 3 ↔ IsOctahedralGram G) := by
  let k := 8 * Real.pi / 15
  have hk : 0 < k := by dsimp [k]; positivity
  have hscale : 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) =
      k * (6 / (2 + Real.sqrt 3) ^ 3) := by
    have hkden : 0 < 2 + Real.sqrt 3 := by positivity
    dsimp [k]
    field_simp
    ring
  have transfer (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
      meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) ↔
      sixScoreOfGram (configurationGram x) ≤ 6 / (2 + Real.sqrt 3) ^ 3 ∧
        (sixScoreOfGram (configurationGram x) = 6 / (2 + Real.sqrt 3) ^ 3 ↔
          IsOctahedralGram (configurationGram x)) := by
    rw [meanSphericity, sixScore_eq_gram_formula x hu, hscale]
    change k * sixScoreOfGram (configurationGram x) ≤ _ ∧ _ ↔ _
    rw [mul_le_mul_iff_right₀ hk, mul_right_inj' hk.ne', isOctahedron_iff_octahedralGram x hu]
    rfl
  constructor
  · intro h G hP hR hD
    obtain ⟨x, hu, hG⟩ := exists_configuration_of_gram G hP hR hD
    rw [← hG]
    exact (transfer x hu).mp (h x hu)
  · intro h x hu
    exact (transfer x hu).mpr
      (h _ (configurationGram_posSemidef x) (configurationGram_rank_le x)
        (configurationGram_diagonal x hu))

end BaoFour
