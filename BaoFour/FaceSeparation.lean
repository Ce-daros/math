import BaoFour.Continuity
import BaoFour.RepeatedLabels

/-! Shape parameters of tetrahedra stay away from collapsed faces on the
closed set competing with the octahedron. -/

namespace BaoFour

theorem sqDist_eq_zero_iff (a b : Vec3) : sqDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z] at h
    have hx : a.x = b.x := by nlinarith only [h, sq_nonneg (b.y - a.y), sq_nonneg (b.z - a.z)]
    have hy : a.y = b.y := by nlinarith only [h, sq_nonneg (b.x - a.x), sq_nonneg (b.z - a.z)]
    have hz : a.z = b.z := by nlinarith only [h, sq_nonneg (b.x - a.x), sq_nonneg (b.y - a.y)]
    cases a
    cases b
    simp only at hx hy hz
    congr 1
  · rintro rfl
    simp [sqDist, Vec3.normSq]

/-- The squared double area of a sphere triangle is its squared determinant
through the origin plus one quarter of the product of its squared chord lengths. -/
theorem faceDoubleArea_sq_eq_det_add_edges {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    faceDoubleArea a b c ^ 2 = det3 a b c ^ 2 +
      sqDist a b * sqDist a c * sqDist b c / 4 := by
  have hcos : (b - a).dot (c - a) =
      (sqDist a b + sqDist a c - sqDist b c) / 2 := by
    simp only [Vec3.dot, sqDist, Vec3.normSq, sub_x, sub_y, sub_z]
    ring
  have hface : faceDoubleArea a b c ^ 2 =
      faceAreaSqOfEdges (sqDist a b) (sqDist a c) (sqDist b c) := by
    rw [faceDoubleArea, Real.sq_sqrt (normSq_nonneg _), cross_normSq, hcos]
    rfl
  rw [hface, det3_sq_eq_gramDelta ha hb hc, sqDist_eq_two_sub_twice_dot ha hb,
    sqDist_eq_two_sub_twice_dot ha hc, sqDist_eq_two_sub_twice_dot hb hc]
  unfold faceAreaSqOfEdges gramDelta
  ring

set_option maxRecDepth 2048 in
-- The comparison value expands to a finite sum if the elaborator unfolds it.
private lemma injective_of_octahedron_score {x : Fin 6 → Vec3}
    (hx : 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ≤ meanSphericity x) :
    Function.Injective x := by
  intro i j hij
  by_contra h
  have hlt := repeatedLabels_sixScore_lt x h hij
  have hk : 0 < 8 * Real.pi / 15 := by positivity
  have hlt' : meanSphericity x < meanSphericity octahedron := by
    rw [meanSphericity, meanSphericity, octahedron_sixScore]
    exact mul_lt_mul_of_pos_left hlt hk
  rw [octahedron_meanSphericity] at hlt'
  exact (not_lt_of_ge hx) hlt'

/-- There is a positive uniform lower bound for all squared chord lengths
among configurations at least as spherical on average as the octahedron. -/
theorem exists_uniform_sqDist_lower_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → UnitSpherePoint,
      16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ≤ meanSphericity (sphereVec ∘ x) →
        ∀ i j : Fin 6, i ≠ j → δ ≤ sqDist (sphereVec (x i)) (sphereVec (x j)) := by
  let K := 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3)
  let C : Set (Fin 6 → UnitSpherePoint) := {x | K ≤ meanSphericity (sphereVec ∘ x)}
  have hc : IsClosed C := isClosed_le continuous_const continuous_sphereMeanSphericity
  let xOct (i : Fin 6) := unitSpherePointOfVec (octahedron i) (octahedron_unit i)
  have hOct : sphereVec ∘ xOct = octahedron := by
    funext i
    exact sphereVec_unitSpherePointOfVec (octahedron i) (octahedron_unit i)
  have hn : C.Nonempty := by
    refine ⟨xOct, ?_⟩
    change K ≤ meanSphericity (sphereVec ∘ xOct)
    rw [hOct, octahedron_meanSphericity]
  let L (x : Fin 6 → UnitSpherePoint) := sqDist (sphereVec (x 0)) (sphereVec (x 1))
  have hL : Continuous L := continuous_sphereSqDist 0 1
  obtain ⟨xm, hxm, hm⟩ := hc.isCompact.exists_isMinOn hn hL.continuousOn
  have hinj := injective_of_octahedron_score (show K ≤ meanSphericity (sphereVec ∘ xm) from hxm)
  have hmin : 0 < L xm := by
    have hnz : L xm ≠ 0 := by
      intro h
      have hEq := (sqDist_eq_zero_iff _ _).1 h
      exact (by decide : (0 : Fin 6) ≠ 1) (hinj hEq)
    exact lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hnz)
  refine ⟨L xm, hmin, ?_⟩
  intro x hx i j hij
  obtain ⟨σ, h0, h1⟩ := exists_perm_first_pair_six i j hij
  have hp : x ∘ σ ∈ C := by
    change K ≤ meanSphericity ((sphereVec ∘ x) ∘ σ)
    rwa [meanSphericity_perm]
  have hle : L xm ≤ L (x ∘ σ) := hm hp
  change L xm ≤ sqDist (sphereVec (x (σ 0))) (sphereVec (x (σ 1))) at hle
  rwa [h0, h1] at hle

/-- All triangle areas, and hence the tetrahedral score denominators, have
a uniform positive lower bound on the same compact set. -/
theorem exists_uniform_faceDoubleArea_lower_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 6 → UnitSpherePoint,
      16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ≤ meanSphericity (sphereVec ∘ x) →
        ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
          η ≤ faceDoubleArea (sphereVec (x i)) (sphereVec (x j)) (sphereVec (x k)) := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_sqDist_lower_bound
  refine ⟨Real.sqrt (δ ^ 3 / 4), by positivity, ?_⟩
  intro x hx i j k hij hik hjk
  let a := sphereVec (x i)
  let b := sphereVec (x j)
  let c := sphereVec (x k)
  have h₁ : δ ≤ sqDist a b := h x hx i j hij
  have h₂ : δ ≤ sqDist a c := h x hx i k hik
  have h₃ : δ ≤ sqDist b c := h x hx j k hjk
  have hprod : δ ^ 3 ≤ sqDist a b * sqDist a c * sqDist b c := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul h₁ h₂ hδ.le (hδ.le.trans h₁)) h₃ hδ.le
      (mul_nonneg (hδ.le.trans h₁) (hδ.le.trans h₂))
  have hSq := faceDoubleArea_sq_eq_det_add_edges (sphereVec_normSq (x i))
    (sphereVec_normSq (x j)) (sphereVec_normSq (x k))
  change faceDoubleArea a b c ^ 2 = det3 a b c ^ 2 + sqDist a b * sqDist a c * sqDist b c / 4 at hSq
  apply (Real.sqrt_le_iff).2
  exact ⟨faceDoubleArea_nonneg _ _ _, by linarith only [hprod, hSq, sq_nonneg (det3 a b c)]⟩

end BaoFour
