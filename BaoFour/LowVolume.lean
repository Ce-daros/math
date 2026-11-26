import BaoFour.Reduction
import BaoFour.NearVolume

/-! Configurations of sufficiently small summed squared volume have strict sphericity loss. -/

namespace BaoFour

/-- Every configuration whose mean sphericity reaches any fixed positive
threshold has a uniformly positive sum of squared volume determinants. -/
theorem positive_volume_threshold (t : ℝ) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → UnitSpherePoint,
      t ≤ meanSphericity (sphereVec ∘ x) → δ ≤ sphereVolumeSqSum x := by
  let s : Set (Fin 6 → UnitSpherePoint) := {x | t ≤ meanSphericity (sphereVec ∘ x)}
  have hs : IsClosed s := isClosed_le continuous_const continuous_sphereMeanSphericity
  by_cases hn : s.Nonempty
  · have hc : Continuous sphereVolumeSqSum := continuous_sphereTetraSqSum
    obtain ⟨y, hy, hmin⟩ := hs.isCompact.exists_isMinOn hn hc.continuousOn
    have hvol : 0 ≤ sphereVolumeSqSum y := tetraSqSum_nonneg _ _ _ _ _ _
    rcases hvol.eq_or_lt with hz | hp
    · have heq : meanSphericity (sphereVec ∘ y) = 0 :=
        meanSphericity_eq_zero_of_tetraSqSum_eq_zero hz.symm
      have h : t ≤ meanSphericity (sphereVec ∘ y) := hy
      exact False.elim (by linarith only [heq, h, ht])
    · exact ⟨sphereVolumeSqSum y, hp, fun x hx => hmin hx⟩
  · exact ⟨1, by norm_num, fun x hx => (hn ⟨x, hx⟩).elim⟩

end BaoFour
