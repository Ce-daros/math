import BaoFour.GramScore

/-! Sums of opposite-edge terms appearing in symmetric polynomial bounds. -/

namespace BaoFour

/-- One term for each way to pair the four vertices of a tetrahedron. -/
def sixOppositeEdgeSum (G : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ t ∈ fourLabels,
    (G t.1 t.2.1 * G t.2.2.1 t.2.2.2 +
      G t.1 t.2.2.1 * G t.2.1 t.2.2.2 +
      G t.1 t.2.2.2 * G t.2.1 t.2.2.1)

def upperEntrySum (G : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, if i < j then G i j else 0

def offDiagonalRowSum (G : Matrix (Fin 6) (Fin 6) ℝ) (i : Fin 6) : ℝ :=
  ∑ j : Fin 6, if i ≠ j then G i j else 0

/-- In the square of the edge sum, the terms sharing a vertex are exactly
those counted by the squares of the off-diagonal row sums. -/
theorem twice_sixOppositeEdgeSum (G : Matrix (Fin 6) (Fin 6) ℝ)
    (hG : ∀ i j, G j i = G i j) :
    2 * sixOppositeEdgeSum G =
      upperEntrySum G ^ 2 +
        (∑ i : Fin 6, ∑ j : Fin 6, if i < j then G i j ^ 2 else 0) -
          ∑ i : Fin 6, offDiagonalRowSum G i ^ 2 := by
  classical
  rw [sixOppositeEdgeSum, fourLabels_eq]
  norm_num [upperEntrySum, offDiagonalRowSum, Fin.sum_univ_succ, Finset.sum_insert]
  rw [hG 0 1, hG 0 2, hG 0 3, hG 0 4, hG 0 5, hG 1 2, hG 1 3, hG 1 4, hG 1 5,
    hG 2 3, hG 2 4, hG 2 5, hG 3 4, hG 3 5, hG 4 5]
  ring

end BaoFour
