import BaoFour.TightFrameTheorem

/-! The strict inequality on the configurations outside the two established strata. -/

namespace BaoFour

/-- The labelled configuration consists of three antipodal pairs. -/
def IsCentrallySymmetric (x : Fin 6 → Vec3) : Prop :=
  ∃ (a b c : Vec3) (σ : Equiv.Perm (Fin 6)), x ∘ σ = antipodalConfiguration a b c

theorem IsOctahedron.isCentrallySymmetric {x : Fin 6 → Vec3} (h : IsOctahedron x) :
    IsCentrallySymmetric x := by
  obtain ⟨a, b, c, σ, _, _, _, _, _, _, hz⟩ := h
  exact ⟨a, b, c, σ, funext hz⟩

/-- The sum of squared volume determinants indexed by increasing four-tuples. -/
theorem tetraSqSum_eq_sum_fourLabels (x : Fin 6 → Vec3) :
    tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      ∑ t ∈ fourLabels, tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2 := by
  classical
  norm_num [tetraSqSum, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton]
  ring

theorem meanSphericity_eq_zero_of_tetraSqSum_eq_zero {x : Fin 6 → Vec3}
    (h : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0) :
    meanSphericity x = 0 := by
  rw [tetraSqSum_eq_sum_fourLabels] at h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
  unfold meanSphericity sixScore
  have hsum : (∑ t ∈ fourLabels, tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hsq := hs t ht
    apply tetScore_eq_zero_of_tetDet_eq_zero
    nlinarith only [hsq]
  rw [hsum, mul_zero]

set_option maxRecDepth 4000 in
/-- Proving a strict inequality on the configurations with intermediate squared
volume sum and without three antipodal pairs suffices for the full conjecture. -/
theorem conjecture_iff_strict_for_remaining_configurations :
    BaoFourConjecture ↔
      ∀ x : Fin 6 → Vec3, (∀ i, (x i).normSq = 1) →
        ¬ IsCentrallySymmetric x →
        0 < tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
        tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 48 →
        meanSphericity x < 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
  constructor
  · intro h x hu hcentral _ _
    obtain ⟨hle, heq⟩ := h x hu
    exact lt_of_le_of_ne hle (fun he => hcentral (heq.mp he).isCentrallySymmetric)
  · intro h x hu
    by_cases hcentral : IsCentrallySymmetric x
    · exact centrallySymmetric_meanSphericity_le hcentral hu
    let total := tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    by_cases hmax : total = 48
    · exact meanSphericity_le_of_tetraSqSum_eq_48 x hu hmax
    have hupper : total ≤ 48 := tetraSqSum_le_48 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) (hu 5)
    have hlower : 0 ≤ total := tetraSqSum_nonneg _ _ _ _ _ _
    have hstrict : meanSphericity x < 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
      rcases hlower.eq_or_lt with hz | ht
      · rw [meanSphericity_eq_zero_of_tetraSqSum_eq_zero hz.symm]
        positivity
      · exact h x hu hcentral ht (lt_of_le_of_ne hupper hmax)
    exact ⟨hstrict.le, ⟨fun he => (hstrict.ne he).elim, meanSphericity_eq_of_isOctahedron⟩⟩

end BaoFour
