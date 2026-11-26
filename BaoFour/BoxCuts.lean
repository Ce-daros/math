import BaoFour.AreaPolynomial
import BaoFour.GramChart
import BaoFour.VolumeCut

/-! Interval bounds on the six-point objective with a shared budget on
the squared tetrahedral determinants. -/

namespace BaoFour

open scoped BigOperators

/-- Doubled face areas squared, in face order (012,013,023,123) and
edge order (01,02,03,12,13,23). -/
noncomputable def edgeAreaSquares (e : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![faceAreaSqOfEdges (e 0) (e 1) (e 3), faceAreaSqOfEdges (e 0) (e 2) (e 4),
    faceAreaSqOfEdges (e 1) (e 2) (e 5), faceAreaSqOfEdges (e 3) (e 4) (e 5)]

/-- A certified lower area bound from lower endpoints for the squared
faces, using a positive reference scale that encloses the four squares. -/
theorem box_lower_tetArea {a b c d : Vec3} {L : Fin 4 → ℝ} {m : ℝ}
    (hm : 0 < m) (hL : ∀ i, 0 ≤ L i)
    (hlo : ∀ i, L i ≤ edgeAreaSquares
      ![sqDist a b, sqDist a c, sqDist a d, sqDist b c, sqDist b d, sqDist c d] i)
    (hhi : ∀ i, edgeAreaSquares
      ![sqDist a b, sqDist a c, sqDist a d, sqDist b c, sqDist b d, sqDist c d] i ≤ m) :
    (∑ i, areaScaledMinorant m (L i)) ≤ tetDoubleArea a b c d := by
  let Q := edgeAreaSquares
    ![sqDist a b, sqDist a c, sqDist a d, sqDist b c, sqDist b d, sqDist c d]
  have hstep (i : Fin 4) : areaScaledMinorant m (L i) ≤ Real.sqrt (Q i) :=
    (areaScaledMinorant_mono hm (hlo i) (hhi i)).trans
      (areaScaledMinorant_le_sqrt ((hL i).trans (hlo i)))
  calc
    _ ≤ ∑ i, Real.sqrt (Q i) := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = _ := by
      rw [tetDoubleArea, faceDoubleArea_eq_sqrt_edge_formula, faceDoubleArea_eq_sqrt_edge_formula,
        faceDoubleArea_eq_sqrt_edge_formula, faceDoubleArea_eq_sqrt_edge_formula]
      norm_num [Q, edgeAreaSquares, Fin.sum_univ_succ, add_assoc]

/-- Allocate the shared determinant budget with any nonnegative multiplier.
Choosing the multiplier between the reciprocal area bounds yields a sharper
bound than summing the constituent upper bounds independently. -/
theorem sum_score_le_of_budget {ι : Type*} (s : Finset ι)
    (score vol w cap : ι → ℝ) (C β : ℝ)
    (hβ : 0 ≤ β) (hvol : ∀ i ∈ s, 0 ≤ vol i)
    (hcap : ∀ i ∈ s, vol i ≤ cap i)
    (hpoint : ∀ i ∈ s, score i ≤ w i * vol i)
    (hbudget : (∑ i ∈ s, vol i) ≤ C) :
    (∑ i ∈ s, score i) ≤ β * C + ∑ i ∈ s, max (w i - β) 0 * cap i := by
  calc
    _ ≤ ∑ i ∈ s, (β * vol i + max (w i - β) 0 * cap i) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (hpoint i hi).trans
      have hmax : 0 ≤ max (w i - β) 0 := le_max_right _ _
      calc
        _ = β * vol i + (w i - β) * vol i := by ring
        _ ≤ β * vol i + max (w i - β) 0 * cap i := by
          gcongr
          · exact hvol i hi
          · exact le_max_left _ _
          · exact hcap i hi
    _ = β * (∑ i ∈ s, vol i) + ∑ i ∈ s, max (w i - β) 0 * cap i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbudget hβ) le_rfl

/-- An upper bound on a six-point box using tetrahedral area lower bounds,
individual volume square upper bounds, and a shared volume square bound. -/
theorem sixScore_le_weighted_box (x : Fin 6 → Vec3)
    (lowerArea upperVol : (Fin 6 × Fin 6 × Fin 6 × Fin 6) → ℝ) (C β : ℝ)
    (hβ : 0 ≤ β) (hvolSum : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ C)
    (hareaPos : ∀ t ∈ fourLabels, 0 < lowerArea t)
    (harea : ∀ t ∈ fourLabels, lowerArea t ≤
      tetDoubleArea (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2))
    (hvol : ∀ t ∈ fourLabels,
      tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2 ≤ upperVol t) :
    sixScore x ≤ β * C +
      ∑ t ∈ fourLabels, max ((lowerArea t ^ 3)⁻¹ - β) 0 * upperVol t := by
  unfold sixScore
  rw [tetraSqSum_eq_sum_fourLabels] at hvolSum
  refine sum_score_le_of_budget fourLabels _ _ _ _ C β hβ
    (fun _ _ ↦ sq_nonneg _) hvol (fun t ht ↦ ?_) hvolSum
  unfold tetScore
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hareaPos t ht; positivity)
    (pow_le_pow_left₀ (hareaPos t ht).le (harea t ht) 3)

/-- The weighted box bound with a separate volume-only estimate on each
term for which the computed area interval begins at zero. -/
theorem sixScore_le_box_with_zero_area (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    (good : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6)) (hgood : good ⊆ fourLabels)
    (lowerArea upperVol zeroAreaScore : (Fin 6 × Fin 6 × Fin 6 × Fin 6) → ℝ) (C β : ℝ)
    (hβ : 0 ≤ β) (hvolSum : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ C)
    (hareaPos : ∀ t ∈ good, 0 < lowerArea t)
    (harea : ∀ t ∈ good, lowerArea t ≤
      tetDoubleArea (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2))
    (hvol : ∀ t ∈ good,
      tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2 ≤ upperVol t)
    (hsmall : ∀ t ∈ fourLabels \ good, 0 ≤ zeroAreaScore t ∧
      tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2 ≤ 768 ^ 3 * zeroAreaScore t ^ 10) :
    sixScore x ≤ β * C + (∑ t ∈ good, max ((lowerArea t ^ 3)⁻¹ - β) 0 * upperVol t) +
      ∑ t ∈ fourLabels \ good, zeroAreaScore t := by
  let vol (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2
  let score (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)
  let weight (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) := (lowerArea t ^ 3)⁻¹
  have hgoodVol : (∑ t ∈ good, vol t) ≤ C := by
    rw [tetraSqSum_eq_sum_fourLabels] at hvolSum
    exact (Finset.sum_le_sum_of_subset_of_nonneg hgood (fun t _ _ ↦ sq_nonneg _)).trans hvolSum
  have hsmallScore : (∑ t ∈ fourLabels \ good, score t) ≤ ∑ t ∈ fourLabels \ good, zeroAreaScore t := by
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨h₀, hV⟩ := hsmall t ht
    exact tetScore_le_of_det_sq_bound (hu _) (hu _) (hu _) (hu _) h₀ hV
  have hgoodScore := sum_score_le_of_budget good score vol weight upperVol C β hβ
    (fun _ _ ↦ sq_nonneg _) hvol
    (fun t ht ↦ by
      dsimp only [score, vol, weight, tetScore]
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hareaPos t ht; positivity)
        (pow_le_pow_left₀ (hareaPos t ht).le (harea t ht) 3)) hgoodVol
  change (∑ t ∈ fourLabels, score t) ≤ _
  rw [← Finset.sum_sdiff hgood, add_comm (∑ t ∈ fourLabels \ good, score t)]
  exact add_le_add hgoodScore hsmallScore

end BaoFour
