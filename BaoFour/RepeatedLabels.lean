import BaoFour.TetrahedronBound
import BaoFour.Relabeling
import BaoFour.Octahedron

/-! A maximizing sphere configuration has six distinct points. -/

namespace BaoFour

private lemma tetScore_duplicate_first (a c d : Vec3) : tetScore a a c d = 0 := by
  apply tetScore_eq_zero_of_tetDet_eq_zero
  simp [tetDet, det3]

theorem exists_perm_first_pair_six (i j : Fin 6) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = i ∧ σ 1 = j := by
  let p := Equiv.swap (0 : Fin 6) i
  have hpi : p 0 = i := Equiv.swap_apply_left _ _
  have hpj : p.symm j ≠ 0 := by
    intro h
    have he := congrArg p h
    exact hij.symm (by simpa only [Equiv.apply_symm_apply, hpi] using he)
  let q := Equiv.swap (1 : Fin 6) (p.symm j)
  refine ⟨q.trans p, ?_, ?_⟩
  · change p (q 0) = i
    rw [show q 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) hpj.symm, hpi]
  · change p (q 1) = j
    rw [show q 1 = p.symm j from Equiv.swap_apply_left _ _, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
-- The finite sum counts the nine subsets not containing both repeated labels.
private theorem sixScore_le_repeat_first (x : Fin 6 → Vec3) (h : x 0 = x 1) :
    sixScore x ≤ 9 / (48 * Real.sqrt 3) := by
  let K := 1 / (48 * Real.sqrt 3)
  let bound (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    if t.1 = 0 ∧ t.2.1 = 1 then 0 else K
  have hsum : (∑ t ∈ fourLabels, bound t) = 9 / (48 * Real.sqrt 3) := by
    norm_num [bound, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton]
    unfold K
    ring
  unfold sixScore
  rw [← hsum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t.1 = 0 ∧ t.2.1 = 1
  · rw [show bound t = 0 from ite_eq_left ht, ht.1, ht.2, h, tetScore_duplicate_first]
  · rw [show bound t = K from ite_eq_right ht]
    exact tetScore_le_regular _ _ _ _

private theorem repeat_constant_lt : (9 : ℝ) / (48 * Real.sqrt 3) <
    6 / (2 + Real.sqrt 3) ^ 3 := by
  let g := Real.sqrt 3
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hgsq : g ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hg : 5 / 3 ≤ g := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 3) hg0.le
      (by decide : (2 : ℕ) ≠ 0)).1
    rw [hgsq]
    norm_num
  have hk : (2 + g) ^ 3 = 26 + 15 * g := by
    linear_combination (6 + g) * hgsq
  change (9 : ℝ) / (48 * g) < 6 / (2 + g) ^ 3
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  rw [hk]
  linarith only [hg]

set_option maxRecDepth 2048 in
-- Relabeling reduces a sum over the explicit tuple enumeration.
/-- A repeated pair makes at least six of the fifteen tetrahedra degenerate,
forcing the total score strictly below the octahedral value. -/
theorem repeatedLabels_sixScore_lt (x : Fin 6 → Vec3) {i j : Fin 6}
    (hij : i ≠ j) (heq : x i = x j) :
    sixScore x < 6 / (2 + Real.sqrt 3) ^ 3 := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_first_pair_six i j hij
  have hr : (x ∘ σ) 0 = (x ∘ σ) 1 := by simpa only [Function.comp_apply, h0, h1] using heq
  rw [← sixScore_perm x σ]
  exact (sixScore_le_repeat_first (x ∘ σ) hr).trans_lt repeat_constant_lt

set_option maxRecDepth 2048 in
-- The coordinate scores are reducible through the explicit tetrahedra.
/-- Any maximizer on the sphere has no repeated vertices. -/
theorem injective_of_global_meanMax {x : Fin 6 → Vec3}
    (hMax : ∀ y : Fin 6 → Vec3, (∀ i, (y i).normSq = 1) →
      meanSphericity y ≤ meanSphericity x) : Function.Injective x := by
  intro i j heq
  by_contra hij
  have hlt := repeatedLabels_sixScore_lt x hij heq
  have hM := hMax octahedron octahedron_unit
  rw [meanSphericity, meanSphericity, octahedron_sixScore] at hM
  have hk : 0 < 8 * Real.pi / 15 := by positivity
  exact (not_lt_of_ge hM) (mul_lt_mul_of_pos_left hlt hk)

end BaoFour
