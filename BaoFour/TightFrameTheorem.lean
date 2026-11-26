import BaoFour.TightFrameClassification
import BaoFour.TightFrameGeometry

/-! The sharp mean sphericity bound on the maximum-volume six-point stratum. -/

namespace BaoFour

/-- The sharp sphericity bound for a centered six-point unit tight frame. -/
theorem tightFrame_meanSphericity_le (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    (hs : firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0)
    (hA : secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
      (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) := by
  obtain ⟨σ, a, b, c, h₁, h₂, hG⟩ := tightFrame_cyclic_gram x hu hs hA
  exact cyclicGram_meanSphericity_le hu h₁ h₂ hG

/-- Any maximizer of the total squared tetrahedral volume obeys the sharp
sphericity bound, with equality exactly for an octahedron. -/
theorem meanSphericity_le_of_tetraSqSum_eq_48 (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (h : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 48) :
    meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
      (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) := by
  obtain ⟨hs, hA⟩ := (tetraSqSum_eq_48_iff (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) (hu 5)).mp h
  exact tightFrame_meanSphericity_le x hu hs hA

end BaoFour
