import BaoFour.GlobalBound

/-! The sum of the fifteen tetrahedral shape deficits. -/

namespace BaoFour

open scoped BigOperators

/-- The squared deviations of the six pairwise inner products from those
of a regular tetrahedron on the unit sphere. -/
noncomputable def shapeDeficit (a b c d : Vec3) : ℝ :=
  (a.dot b + 1 / 3) ^ 2 + (a.dot c + 1 / 3) ^ 2 + (a.dot d + 1 / 3) ^ 2 +
    (b.dot c + 1 / 3) ^ 2 + (b.dot d + 1 / 3) ^ 2 + (c.dot d + 1 / 3) ^ 2

noncomputable def sixShapeDeficit (x : Fin 6 → Vec3) : ℝ :=
  ∑ t ∈ fourLabels, shapeDeficit (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)

private lemma edge_incidence (p : Fin 6 → Fin 6 → ℝ) :
    (∑ t ∈ fourLabels, (p t.1 t.2.1 + p t.1 t.2.2.1 + p t.1 t.2.2.2 +
      p t.2.1 t.2.2.1 + p t.2.1 t.2.2.2 + p t.2.2.1 t.2.2.2)) =
    6 * ∑ i : Fin 6, ∑ j : Fin 6, if i < j then p i j else 0 := by
  rw [fourLabels_eq]
  norm_num [Fin.sum_univ_succ, Finset.sum_insert]
  ring

private lemma ordered_edges (p : Fin 6 → Fin 6 → ℝ) (hp : ∀ i j, p j i = p i j) :
    (∑ i, ∑ j, p i j) =
      (∑ i, p i i) + 2 * (∑ i : Fin 6, ∑ j : Fin 6, if i < j then p i j else 0) := by
  norm_num [Fin.sum_univ_succ]
  rw [hp 0 1, hp 0 2, hp 0 3, hp 0 4, hp 0 5, hp 1 2, hp 1 3, hp 1 4, hp 1 5,
    hp 2 3, hp 2 4, hp 2 5, hp 3 4, hp 3 5, hp 4 5]
  ring

private lemma dot_comm (a b : Vec3) : a.dot b = b.dot a := by
  unfold Vec3.dot
  ring

private lemma dot_self (a : Vec3) : a.dot a = a.normSq := by
  simp [Vec3.dot, Vec3.normSq, pow_two]

private lemma sum_dot (x : Fin 6 → Vec3) :
    (∑ i, ∑ j, (x i).dot (x j)) =
      (∑ i, (x i).x) ^ 2 + (∑ i, (x i).y) ^ 2 + (∑ i, (x i).z) ^ 2 := by
  simp only [Vec3.dot, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← pow_two]

private lemma sum_dot_sq (x : Fin 6 → Vec3) :
    (∑ i, ∑ j, ((x i).dot (x j)) ^ 2) =
      (∑ i, (x i).x ^ 2) ^ 2 + (∑ i, (x i).y ^ 2) ^ 2 + (∑ i, (x i).z ^ 2) ^ 2 +
      2 * ((∑ i, (x i).x * (x i).y) ^ 2 + (∑ i, (x i).x * (x i).z) ^ 2 +
        (∑ i, (x i).y * (x i).z) ^ 2) := by
  have expand (a b : Vec3) :
      (a.dot b) ^ 2 = a.x ^ 2 * b.x ^ 2 + a.y ^ 2 * b.y ^ 2 + a.z ^ 2 * b.z ^ 2 +
        2 * ((a.x * a.y) * (b.x * b.y) + (a.x * a.z) * (b.x * b.z) +
          (a.y * a.z) * (b.y * b.z)) := by
    unfold Vec3.dot
    ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← pow_two]

private lemma sum_shifted_dot_sq (x : Fin 6 → Vec3) :
    (∑ i, ∑ j, ((x i).dot (x j) + 1 / 3) ^ 2) =
      (∑ i, ∑ j, ((x i).dot (x j)) ^ 2) +
      (2 / 3) * (∑ i, ∑ j, (x i).dot (x j)) + 4 := by
  have expand (a : ℝ) : (a + 1 / 3) ^ 2 = a ^ 2 + (2 / 3) * a + 1 / 9 := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- The global shape deficit expressed in the first and second moments. -/
theorem sixShapeDeficit_eq (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    sixShapeDeficit x = 16 +
      3 * (∑ i, ∑ j,
        (secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j -
          ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) ^ 2) +
      2 * (∑ i, (firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i) ^ 2) := by
  let p : Fin 6 → Fin 6 → ℝ := fun i j ↦ ((x i).dot (x j) + 1 / 3) ^ 2
  have hdiag : (∑ i, p i i) = 32 / 3 := by
    norm_num [p, dot_self, hu]
  have hedges := ordered_edges p (fun i j ↦ by dsimp [p]; rw [dot_comm])
  rw [hdiag] at hedges
  have hfull := sum_shifted_dot_sq x
  change (∑ i, ∑ j, p i j) = _ at hfull
  unfold sixShapeDeficit shapeDeficit
  change (∑ t ∈ fourLabels, (p t.1 t.2.1 + p t.1 t.2.2.1 + p t.1 t.2.2.2 +
    p t.2.1 t.2.2.1 + p t.2.1 t.2.2.2 + p t.2.2.1 t.2.2.2)) = _
  rw [edge_incidence]
  rw [sum_dot_sq, sum_dot] at hfull
  let a := momentXX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let b := momentYY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let c := momentZZ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let u := momentXY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let v := momentXZ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let w := momentYZ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let sx := sumX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let sy := sumY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let sz := sumZ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  generalize htotal : (∑ i, ∑ j, p i j) = total at hedges hfull
  rw [hedges] at hfull
  generalize he : (∑ i : Fin 6, ∑ j : Fin 6, if i < j then p i j else 0) = e at hfull ⊢
  simp only [sum_fin6] at hfull
  change 32 / 3 + 2 * e =
    a ^ 2 + b ^ 2 + c ^ 2 + 2 * (u ^ 2 + v ^ 2 + w ^ 2) +
      2 / 3 * (sx ^ 2 + sy ^ 2 + sz ^ 2) + 4 at hfull
  have htrace : a + b + c = 6 :=
    moment_trace_eq_six (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hu 0) (hu 1) (hu 2)
      (hu 3) (hu 4) (hu 5)
  norm_num [Fin.sum_univ_succ, firstMoment, secondMoment]
  change 6 * e = 16 + 3 * (((a - 2) ^ 2 + (u ^ 2 + v ^ 2)) +
      ((u ^ 2 + ((b - 2) ^ 2 + w ^ 2)) + (v ^ 2 + (w ^ 2 + (c - 2) ^ 2)))) +
      2 * (sx ^ 2 + (sy ^ 2 + sz ^ 2))
  nlinarith only [hfull, htrace]

theorem sixShapeDeficit_ge_16 (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    16 ≤ sixShapeDeficit x := by
  rw [sixShapeDeficit_eq x hu]
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem sixShapeDeficit_eq_16_iff (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    sixShapeDeficit x = 16 ↔
      firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0 ∧
      secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
        (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let s := firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let A := secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let target : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [sixShapeDeficit_eq x hu]
  change 16 + 3 * (∑ i, ∑ j, (A i j - target i j) ^ 2) +
    2 * (∑ i, (s i) ^ 2) = 16 ↔ s = 0 ∧ A = target
  have hnA (i j : Fin 3) (_ : j ∈ Finset.univ) : 0 ≤ (A i j - target i j) ^ 2 :=
    sq_nonneg _
  have hnRow (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ ∑ j, (A i j - target i j) ^ 2 :=
    Finset.sum_nonneg (hnA i)
  have hns (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ (s i) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hAsum : (∑ i, ∑ j, (A i j - target i j) ^ 2) = 0 := by
      linarith only [h, Finset.sum_nonneg hnRow, Finset.sum_nonneg hns]
    have hssum : (∑ i, (s i) ^ 2) = 0 := by
      linarith only [h, Finset.sum_nonneg hnRow, Finset.sum_nonneg hns]
    constructor
    · funext i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg hns).mp hssum i (Finset.mem_univ i)
      change s i = 0
      nlinarith only [hsq]
    · ext i j
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg hnRow).mp hAsum i (Finset.mem_univ i)
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (hnA i)).mp hrow j (Finset.mem_univ j)
      nlinarith only [hsq]
  · rintro ⟨hs, hA⟩
    simp [hs, hA]

end BaoFour
