import BaoFour.Sphericity
import Mathlib.Tactic.Inclusion.Extension.Interval.Basic

/-! An exact interval certificate for failure of chord antipodalisation. -/

namespace BaoFour
namespace MatchingCounterexample

open Inclusion

private abbrev contains (I : Inclusion.Interval ℚ) (x : ℝ) : Prop :=
  x ∈ I.map (Rat.castOrderEmbedding (K := ℝ))

private def sqrtIndex (q : ℚ) : ℕ := Nat.sqrt ⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊

private def sqrtLower (q : ℚ) : ℚ := sqrtIndex q / (10 ^ 10 : ℚ)

private def sqrtUpper (q : ℚ) : ℚ := (sqrtIndex q + 1 : ℕ) / (10 ^ 10 : ℚ)

private theorem sqrtLower_le (q : ℚ) : (sqrtLower q : ℝ) ≤ Real.sqrt q := by
  by_cases hq : 0 ≤ q
  · have hfloor : (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℚ) ≤
      max 0 q * (10 ^ 10 : ℚ) ^ 2 := Nat.floor_le (by positivity)
    have hindex : (sqrtIndex q : ℚ) ^ 2 ≤ (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℚ) := by
      have h := Nat.sqrt_le' (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℕ)
      unfold sqrtIndex
      exact_mod_cast h
    have hsq : (sqrtLower q) ^ 2 ≤ q := by
      unfold sqrtLower
      rw [div_pow, div_le_iff₀ (by positivity : 0 < ((10 : ℚ) ^ 10) ^ 2)]
      simpa only [max_eq_right hq] using hindex.trans hfloor
    exact (Real.le_sqrt (by unfold sqrtLower; positivity) (by exact_mod_cast hq)).2
      (by exact_mod_cast hsq)
  · simp [sqrtLower, sqrtIndex, max_eq_left (le_of_not_ge hq)]

private theorem le_sqrtUpper (q : ℚ) : Real.sqrt q ≤ (sqrtUpper q : ℝ) := by
  have hfloor : max 0 q * (10 ^ 10 : ℚ) ^ 2 <
      (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
  have hindex : (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℚ) + 1 ≤
      ((sqrtIndex q + 1 : ℕ) : ℚ) ^ 2 := by
    have h := Nat.succ_le_succ_sqrt' (⌊max 0 q * (10 ^ 10 : ℚ) ^ 2⌋₊ : ℕ)
    unfold sqrtIndex
    exact_mod_cast h
  have hsq : q ≤ (sqrtUpper q) ^ 2 := by
    unfold sqrtUpper
    rw [div_pow, le_div_iff₀ (by positivity : 0 < ((10 : ℚ) ^ 10) ^ 2)]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (hfloor.le.trans hindex)
  exact (Real.sqrt_le_left (by unfold sqrtUpper; positivity)).2 (by exact_mod_cast hsq)

private def sqrtInterval (I : Inclusion.Interval ℚ) : Inclusion.Interval ℚ :=
  ⟨match I.lb with | none => some 0 | some l => some (sqrtLower l),
    match I.ub with | none => none | some u => some (sqrtUpper u)⟩

private theorem sqrtInterval_contains {I : Inclusion.Interval ℚ} {x : ℝ} (hx : contains I x) :
    contains (sqrtInterval I) (Real.sqrt x) := by
  obtain ⟨l, u⟩ := I
  have bounds := (Interval.mem_map_iff _).mp hx
  apply (Interval.mem_map_iff _).2
  constructor
  · intro a ha
    cases l with
    | bot =>
      change some (0 : ℚ) = some a at ha
      obtain rfl := Option.some.inj ha
      simpa only [Rat.castOrderEmbedding_apply, Rat.cast_zero] using Real.sqrt_nonneg x
    | coe l =>
      change some (sqrtLower l) = some a at ha
      obtain rfl := Option.some.inj ha
      exact (sqrtLower_le l).trans (Real.sqrt_le_sqrt (bounds.1 l rfl))
  · intro a ha
    cases u with
    | top => cases ha
    | coe u =>
      change some (sqrtUpper u) = some a at ha
      obtain rfl := Option.some.inj ha
      exact (Real.sqrt_le_sqrt (bounds.2 u rfl)).trans (le_sqrtUpper u)

private def invInterval (I : Inclusion.Interval ℚ) : Inclusion.Interval ℚ :=
  match I.lb with
  | some l =>
    let lb : ℚ := match I.ub with | none => 0 | some u => u⁻¹
    if 0 < l then Interval.Icc (lb : WithBot ℚ) (l⁻¹ : ℚ) else Interval.univ ℚ
  | none => Interval.univ ℚ

private theorem invInterval_contains {I : Inclusion.Interval ℚ} {x : ℝ} (hx : contains I x) :
    contains (invInterval I) x⁻¹ := by
  obtain ⟨l, u⟩ := I
  have bounds := (Interval.mem_map_iff _).mp hx
  cases l with
  | bot => exact Interval.mem_map_univ _ _
  | coe l =>
    by_cases hl : 0 < l
    · have hlx : (l : ℝ) ≤ x := bounds.1 l rfl
      have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
      have hx' := hl'.trans_le hlx
      have ub : x⁻¹ ≤ ((l⁻¹ : ℚ) : ℝ) := by
        rw [Rat.cast_inv]
        exact (inv_le_inv₀ hx' hl').2 hlx
      cases u with
      | top =>
        simpa only [invInterval, ite_eq_left hl] using
          (Interval.mem_map_Icc (Rat.castOrderEmbedding (K := ℝ)) (by positivity) ub)
      | coe u =>
        have hxu : x ≤ (u : ℝ) := bounds.2 u rfl
        have lb : ((u⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact (inv_le_inv₀ (hx'.trans_le hxu) hx').2 hxu
        simpa only [invInterval, ite_eq_left hl] using
          (Interval.mem_map_Icc (Rat.castOrderEmbedding (K := ℝ)) lb ub)
    · simpa only [invInterval, ite_eq_right hl] using
        (Interval.mem_map_univ (Rat.castOrderEmbedding (K := ℝ)) x⁻¹)

private inductive Expr
  | const (q : ℚ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | inv (x : Expr)
  | sqrt (x : Expr)

private noncomputable def Expr.real : Expr → ℝ
  | .const q => q
  | .add x y => x.real + y.real
  | .sub x y => x.real - y.real
  | .mul x y => x.real * y.real
  | .neg x => -x.real
  | .inv x => x.real⁻¹
  | .sqrt x => Real.sqrt x.real

private def Expr.bounds : Expr → Inclusion.Interval ℚ
  | .const q => Interval.singleton q
  | .add x y => x.bounds.add y.bounds
  | .sub x y => x.bounds.sub y.bounds
  | .mul x y => x.bounds.mul y.bounds
  | .neg x => x.bounds.neg
  | .inv x => invInterval x.bounds
  | .sqrt x => sqrtInterval x.bounds

private theorem Expr.bounds_contains (e : Expr) : contains e.bounds e.real := by
  induction e with
  | const q => exact Interval.mem_map_singleton _ _
  | add x y hx hy => exact Interval.add_mem (Rat.castHom ℝ).toAddMonoidHom hx hy
  | sub x y hx hy => exact Interval.sub_mem (Rat.castHom ℝ).toAddMonoidHom hx hy
  | mul x y hx hy =>
    exact Interval.mul_mem (Rat.castOrderEmbedding (K := ℝ)) Rat.cast_zero Rat.cast_mul hx hy
  | neg x hx => exact Interval.neg_mem (Rat.castHom ℝ).toAddMonoidHom hx
  | inv x hx => exact invInterval_contains hx
  | sqrt x hx => exact sqrtInterval_contains hx

private instance : Add Expr := ⟨Expr.add⟩
private instance : Sub Expr := ⟨Expr.sub⟩
private instance : Mul Expr := ⟨Expr.mul⟩
private instance : Neg Expr := ⟨Expr.neg⟩
private instance : Inv Expr := ⟨Expr.inv⟩
private instance : OfNat Expr 0 := ⟨Expr.const 0⟩

private theorem real_add (a b : Expr) : (a + b).real = a.real + b.real := rfl
private theorem real_sub (a b : Expr) : (a - b).real = a.real - b.real := rfl
private theorem real_mul (a b : Expr) : (a * b).real = a.real * b.real := rfl
private theorem real_neg (a : Expr) : (-a).real = -a.real := rfl
private theorem real_inv (a : Expr) : (a⁻¹).real = a.real⁻¹ := rfl

private structure ExprVec where
  x : Expr
  y : Expr
  z : Expr

private noncomputable def ExprVec.real (a : ExprVec) : Vec3 := ⟨a.x.real, a.y.real, a.z.real⟩

private def ExprVec.sub (a b : ExprVec) : ExprVec := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

private def ExprVec.neg (a : ExprVec) : ExprVec := ⟨-a.x, -a.y, -a.z⟩

private def ExprVec.cross (a b : ExprVec) : ExprVec :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

private def ExprVec.norm (a : ExprVec) : Expr :=
  .sqrt (a.x * a.x + a.y * a.y + a.z * a.z)

private theorem real_norm (a : ExprVec) :
    a.norm.real = Real.sqrt a.real.normSq := by
  simp only [ExprVec.norm, ExprVec.real, Expr.real, Vec3.normSq, pow_two]

private theorem real_subVec (a b : ExprVec) : (a.sub b).real = a.real - b.real := rfl
private theorem real_negVec (a : ExprVec) : a.neg.real = -a.real := rfl
private theorem real_crossVec (a b : ExprVec) :
    (a.cross b).real = a.real.cross b.real := rfl

private def exprDet (a b c : ExprVec) : Expr :=
  a.x * (b.y * c.z - b.z * c.y) -
    a.y * (b.x * c.z - b.z * c.x) +
    a.z * (b.x * c.y - b.y * c.x)

private theorem real_exprDet (a b c : ExprVec) :
    (exprDet a b c).real = det3 a.real b.real c.real := rfl

private def exprFace (a b c : ExprVec) : Expr := ((b.sub a).cross (c.sub a)).norm

private theorem real_exprFace (a b c : ExprVec) :
    (exprFace a b c).real = faceDoubleArea a.real b.real c.real := by
  simp only [exprFace, real_norm, real_crossVec, real_subVec, faceDoubleArea]

private def exprTet (a b c d : ExprVec) : Expr :=
  let vol := exprDet (b.sub a) (c.sub a) (d.sub a)
  let area := exprFace a b c + exprFace a b d + exprFace a c d + exprFace b c d
  vol * vol * (area * area * area)⁻¹

private theorem real_exprTet (a b c d : ExprVec) :
    (exprTet a b c d).real = tetScore a.real b.real c.real d.real := by
  simp only [exprTet, real_mul, real_inv, real_exprDet, real_subVec, real_add, real_exprFace,
    tetScore, tetDet, tetDoubleArea, pow_succ', pow_zero, mul_one, div_eq_mul_inv, mul_assoc]

private def fourTuples : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,3,4), (0,1,3,5),
   (0,1,4,5), (0,2,3,4), (0,2,3,5), (0,2,4,5), (0,3,4,5),
   (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,3,4,5), (2,3,4,5)]

private theorem fourTuples_eq : fourTuples.toFinset = fourLabels := by
  rw [fourLabels_eq]
  rfl

private def exprSum : List Expr → Expr
  | [] => 0
  | x :: xs => x + exprSum xs

private theorem real_exprSum (xs : List Expr) : (exprSum xs).real = (xs.map Expr.real).sum := by
  induction xs with
  | nil => exact Rat.cast_zero
  | cons x xs ih => simp only [exprSum, real_add, ih, List.map_cons, List.sum_cons]

private def exprScore (x : Fin 6 → ExprVec) : Expr :=
  exprSum (fourTuples.map fun t => exprTet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2))

private theorem real_exprScore (x : Fin 6 → ExprVec) :
    (exprScore x).real = sixScore (fun i => (x i).real) := by
  have hn : fourTuples.Nodup := by decide +kernel
  simp only [exprScore, real_exprSum, List.map_map, Function.comp_def, real_exprTet, sixScore,
    ← fourTuples_eq, List.sum_toFinset _ hn]

private def stereographic (a b : ℚ) : ExprVec :=
  let d := 1600 + a ^ 2 + b ^ 2
  ⟨.const (80 * a / d), .const (80 * b / d), .const ((1600 - a ^ 2 - b ^ 2) / d)⟩

private def witnessExpr : Fin 6 → ExprVec :=
  ![stereographic (-33) (-2), stereographic (-29) 1, stereographic (-3) (-2),
    stereographic (-6) (-2), stereographic 9 1, stereographic 12 0]

/-- Six rational points on the unit sphere obtained by inverse stereographic projection. -/
noncomputable def witness (i : Fin 6) : Vec3 := (witnessExpr i).real

theorem witness_unit (i : Fin 6) : (witness i).normSq = 1 := by
  fin_cases i <;>
    norm_num [witness, witnessExpr, stereographic, ExprVec.real, Expr.real, Vec3.normSq]

theorem witness_injective : Function.Injective witness := by
  intro i j h
  have hx := congrArg Vec3.x h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | norm_num [witness, witnessExpr, stereographic, ExprVec.real, Expr.real] at hx

private def exprUnit (a : ExprVec) : ExprVec :=
  let invNorm := a.norm⁻¹
  ⟨a.x * invNorm, a.y * invNorm, a.z * invNorm⟩

/-- The unit direction of a nonzero chord, expressed in coordinates. -/
noncomputable def unitDirection (a : Vec3) : Vec3 :=
  let invNorm := (Real.sqrt a.normSq)⁻¹
  ⟨a.x * invNorm, a.y * invNorm, a.z * invNorm⟩

private theorem real_exprUnit (a : ExprVec) : (exprUnit a).real = unitDirection a.real := by
  unfold exprUnit unitDirection
  simp only [ExprVec.real, real_mul, real_inv, real_norm]

private def exprAntipodalise (m : Fin 6 → Fin 6) : Fin 6 → ExprVec :=
  let a := exprUnit ((witnessExpr (m 0)).sub (witnessExpr (m 1)))
  let b := exprUnit ((witnessExpr (m 2)).sub (witnessExpr (m 3)))
  let c := exprUnit ((witnessExpr (m 4)).sub (witnessExpr (m 5)))
  ![a, a.neg, b, b.neg, c, c.neg]

/-- Replace the chords `m 0,m 1`, `m 2,m 3`, and `m 4,m 5` with antipodal unit pairs. -/
noncomputable def antipodalise (x : Fin 6 → Vec3) (m : Fin 6 → Fin 6) : Fin 6 → Vec3 :=
  let a := unitDirection (x (m 0) - x (m 1))
  let b := unitDirection (x (m 2) - x (m 3))
  let c := unitDirection (x (m 4) - x (m 5))
  ![a, -a, b, -b, c, -c]

private theorem real_exprAntipodalise (m : Fin 6 → Fin 6) :
    (fun i => (exprAntipodalise m i).real) = antipodalise witness m := by
  funext i
  fin_cases i <;> simp [exprAntipodalise, antipodalise, witness,
    real_exprUnit, real_negVec, real_subVec]

private theorem lower_of_bound (e : Expr) (bound : ℚ)
    (h : (bound : WithBot ℚ) ≤ e.bounds.lb) : (bound : ℝ) ≤ e.real := by
  have hb := (Rat.castOrderEmbedding (K := ℝ)).monotone.withBot_map h
  exact WithBot.coe_le_coe.1 (hb.trans e.bounds_contains.1)

private theorem upper_of_bound (e : Expr) (bound : ℚ)
    (h : e.bounds.ub ≤ (bound : WithTop ℚ)) : e.real ≤ (bound : ℝ) := by
  have hb := (Rat.castOrderEmbedding (K := ℝ)).monotone.withTop_map h
  exact WithTop.coe_le_coe.1 (e.bounds_contains.2.trans hb)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel evaluates all fifteen interval contributions for the original configuration.
theorem witness_score : (1 : ℝ) / 100 ≤ sixScore witness := by
  have h := lower_of_bound (exprScore witnessExpr) (1/100) (by decide +kernel)
  rw [real_exprScore] at h
  change (1 : ℝ) / 100 ≤ sixScore (fun i => (witnessExpr i).real)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

private def canonicalMatchings : List (Fin 6 → Fin 6) :=
  [![0,1,2,3,4,5], ![0,1,2,4,3,5], ![0,1,2,5,3,4],
   ![0,2,1,3,4,5], ![0,2,1,4,3,5], ![0,2,1,5,3,4],
   ![0,3,1,2,4,5], ![0,3,1,4,2,5], ![0,3,1,5,2,4],
   ![0,4,1,2,3,5], ![0,4,1,3,2,5], ![0,4,1,5,2,3],
   ![0,5,1,2,3,4], ![0,5,1,3,2,4], ![0,5,1,4,2,3]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel evaluates all fifteen interval contributions for each matching.
private theorem all_upper_bounds (m : Fin 6 → Fin 6) (hm : m ∈ canonicalMatchings) :
    (exprScore (exprAntipodalise m)).bounds.ub ≤ ((19 / 2000 : ℚ) : WithTop ℚ) := by
  have h : canonicalMatchings.all (fun n => decide
      ((exprScore (exprAntipodalise n)).bounds.ub ≤ ((19 / 2000 : ℚ) : WithTop ℚ))) = true := by
    decide +kernel
  simpa only [decide_eq_true_eq] using (List.all_eq_true.1 h m hm)

set_option maxRecDepth 10000 in
private theorem antipodalise_score (m : Fin 6 → Fin 6) (hm : m ∈ canonicalMatchings) :
    sixScore (antipodalise witness m) ≤ (19 : ℝ) / 2000 := by
  have h := upper_of_bound (exprScore (exprAntipodalise m)) (19 / 2000) (all_upper_bounds m hm)
  rw [real_exprScore, real_exprAntipodalise] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The pairs of a perfect matching are written in increasing order of their lower labels,
with the lower label of each pair recorded first. -/
def InPairOrder (m : Equiv.Perm (Fin 6)) : Prop :=
  m 0 < m 1 ∧ m 2 < m 3 ∧ m 4 < m 5 ∧ m 0 < m 2 ∧ m 2 < m 4

private instance (m : Equiv.Perm (Fin 6)) : Decidable (InPairOrder m) := by
  unfold InPairOrder
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel exhausts the permutations of six labels to check the canonical list.
private theorem pair_order_complete :
    ∀ m : Equiv.Perm (Fin 6), InPairOrder m → (m : Fin 6 → Fin 6) ∈ canonicalMatchings := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- Every perfect matching yields a strict decrease of the sum of tetrahedral scores. -/
theorem counterexample (m : Equiv.Perm (Fin 6)) (hm : InPairOrder m) :
    sixScore (antipodalise witness m) < sixScore witness := by
  calc
    _ ≤ (19 : ℝ) / 2000 := antipodalise_score m (pair_order_complete m hm)
    _ < 1 / 100 := by norm_num
    _ ≤ _ := witness_score

set_option maxRecDepth 10000 in
/-- Among six distinct unit vectors there need not be an antipodalising perfect
matching which increases mean sphericity. -/
theorem not_exists_monotone_matching :
    ¬ (∀ x : Fin 6 → Vec3, Function.Injective x → (∀ i, (x i).normSq = 1) →
      ∃ m : Equiv.Perm (Fin 6), InPairOrder m ∧
        meanSphericity x ≤ meanSphericity (antipodalise x m)) := by
  intro h
  obtain ⟨m, hm, hmono⟩ := h witness witness_injective witness_unit
  exact (not_lt_of_ge hmono) (mul_lt_mul_of_pos_left (counterexample m hm) (by positivity))

end MatchingCounterexample
end BaoFour
