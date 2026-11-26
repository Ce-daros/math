import BaoFour.Continuity
import BaoFour.TightFrameTheorem

/-! Compactness transfers the strict comparison on the volume-maximizing
family to configurations near that family and away from the octahedra. -/

namespace BaoFour

/-- The sum of squared volume determinants for a label-preserving sphere configuration. -/
def sphereVolumeSqSum (x : Fin 6 → UnitSpherePoint) : ℝ :=
  tetraSqSum (sphereVec (x 0)) (sphereVec (x 1)) (sphereVec (x 2))
    (sphereVec (x 3)) (sphereVec (x 4)) (sphereVec (x 5))

private lemma volume_le_48 (x : Fin 6 → UnitSpherePoint) : sphereVolumeSqSum x ≤ 48 :=
  tetraSqSum_le_48 _ _ _ _ _ _ (sphereVec_normSq (x 0)) (sphereVec_normSq (x 1))
    (sphereVec_normSq (x 2)) (sphereVec_normSq (x 3)) (sphereVec_normSq (x 4))
    (sphereVec_normSq (x 5))

private lemma volume_gap_on_closed_set {s : Set (Fin 6 → UnitSpherePoint)}
    (hs : IsClosed s) (h : ∀ x ∈ s, sphereVolumeSqSum x ≠ 48) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, sphereVolumeSqSum x ≤ 48 - δ := by
  by_cases hn : s.Nonempty
  · have hc : Continuous sphereVolumeSqSum := continuous_sphereTetraSqSum
    obtain ⟨x, hx, hm⟩ := hs.isCompact.exists_isMaxOn hn hc.continuousOn
    have hlt := lt_of_le_of_ne (volume_le_48 x) (h x hx)
    refine ⟨48 - sphereVolumeSqSum x, sub_pos.mpr hlt, ?_⟩
    intro y hy
    have hle : sphereVolumeSqSum y ≤ sphereVolumeSqSum x := hm hy
    linarith only [hle]
  · exact ⟨1, by norm_num, fun x hx => (hn ⟨x, hx⟩).elim⟩

/-- Near the maximal squared volume sum, configurations outside any open
neighborhood of the octahedra have strictly smaller mean sphericity. -/
theorem nearMaxVolume_strict_off_octahedron_neighborhood
    (U : Set (Fin 6 → UnitSpherePoint)) (hU : IsOpen U)
    (hOct : ∀ x : Fin 6 → UnitSpherePoint, IsOctahedron (sphereVec ∘ x) → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → UnitSpherePoint, x ∉ U →
      48 - δ < sphereVolumeSqSum x →
        meanSphericity (sphereVec ∘ x) < 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
  let K := 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3)
  let s : Set (Fin 6 → UnitSpherePoint) :=
    {x | K ≤ meanSphericity (sphereVec ∘ x)} ∩ Uᶜ
  have hs : IsClosed s :=
    (isClosed_le continuous_const continuous_sphereMeanSphericity).inter hU.isClosed_compl
  have h48 (x : Fin 6 → UnitSpherePoint) (hx : x ∈ s) : sphereVolumeSqSum x ≠ 48 := by
    intro hv
    have hscore := meanSphericity_le_of_tetraSqSum_eq_48 (sphereVec ∘ x)
      (fun i => sphereVec_normSq (x i)) hv
    have hK : K ≤ meanSphericity (sphereVec ∘ x) := hx.1
    have hoct : IsOctahedron (sphereVec ∘ x) := hscore.2.mp (le_antisymm hscore.1 hK)
    exact hx.2 (hOct x hoct)
  obtain ⟨δ, hδ, hvol⟩ := volume_gap_on_closed_set hs h48
  refine ⟨δ, hδ, ?_⟩
  intro x hx hv
  change meanSphericity (sphereVec ∘ x) < K
  by_contra! hk
  exact (not_lt_of_ge (hvol x ⟨hk, hx⟩)) hv

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
-- The ambient compact function space is unfolded during elaboration.
/-- Any strict comparison in an open neighborhood of the octahedra extends
to all configurations near the maximal squared volume sum. -/
theorem nearMaxVolume_le_of_local
    (U : Set (Fin 6 → UnitSpherePoint)) (hU : IsOpen U)
    (hOct : ∀ x : Fin 6 → UnitSpherePoint, IsOctahedron (sphereVec ∘ x) → x ∈ U)
    (hLocal : ∀ x ∈ U,
      meanSphericity (sphereVec ∘ x) ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity (sphereVec ∘ x) = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) →
          IsOctahedron (sphereVec ∘ x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → UnitSpherePoint, 48 - δ < sphereVolumeSqSum x →
      meanSphericity (sphereVec ∘ x) ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity (sphereVec ∘ x) = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔
          IsOctahedron (sphereVec ∘ x)) := by
  obtain ⟨δ, hδ, h⟩ := nearMaxVolume_strict_off_octahedron_neighborhood U hU hOct
  refine ⟨δ, hδ, ?_⟩
  intro x hv
  by_cases hx : x ∈ U
  · exact ⟨(hLocal x hx).1, ⟨(hLocal x hx).2, meanSphericity_eq_of_isOctahedron⟩⟩
  · have hf : meanSphericity (sphereVec ∘ x) <
        16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := h x hx hv
    refine ⟨hf.le, ⟨?_, meanSphericity_eq_of_isOctahedron⟩⟩
    intro he
    exact ((ne_of_lt hf) he).elim

end BaoFour
