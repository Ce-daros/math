import BaoFour.FirstVariation
import BaoFour.GramScore

/-! Forward-mode expressions for the first variation using only the Gram matrix. -/

namespace BaoFour
namespace Local

open Filter Topology

noncomputable section

private def constJet (r : ℝ) : Jet := ⟨r, 0, 0⟩

private lemma hasConstJet (r : ℝ) : HasJet (fun _ => r) (constJet r) :=
  (HasJet.of_eval _).congr (Eventually.of_forall (fun t => by simp [constJet, Jet.eval]))

private def Jet.scale (s : ℝ) (j : Jet) : Jet := (constJet s).mul j

private lemma HasJet.scale {f : ℝ → ℝ} {j : Jet} (hf : HasJet f j) (s : ℝ) :
    HasJet (fun t => s * f t) (j.scale s) := (hasConstJet s).mul hf

private def averageJet (a b c : Jet) : Jet := ((a.add b).sub c).scale (1 / 2)

private lemma hasAverageJet {a b c : Jet} {f g h : ℝ → ℝ}
    (ha : HasJet f a) (hb : HasJet g b) (hc : HasJet h c) :
    HasJet (fun t => (f t + g t - h t) / 2) (averageJet a b c) := by
  apply (((ha.add hb).sub hc).scale (1 / 2)).congr
  exact Eventually.of_forall (fun t => by ring)

private def faceSqEdgeJet (a b c : Jet) : Jet :=
  let x := averageJet a b c
  (a.mul b).sub (x.mul x)

private lemma hasFaceSqEdgeJet {a b c : Jet} {f g h : ℝ → ℝ}
    (ha : HasJet f a) (hb : HasJet g b) (hc : HasJet h c) :
    HasJet (fun t => faceAreaSqOfEdges (f t) (g t) (h t)) (faceSqEdgeJet a b c) := by
  have hx := hasAverageJet ha hb hc
  simpa only [faceSqEdgeJet, faceAreaSqOfEdges, pow_two] using (ha.mul hb).sub (hx.mul hx)

private def volumeSqEdgeJet (a b c d e f : Jet) : Jet :=
  let x := averageJet a b d
  let y := averageJet a c e
  let z := averageJet b c f
  ((((a.mul b).mul c).sub (a.mul (z.mul z))).sub (b.mul (y.mul y))).sub
    (c.mul (x.mul x)) |>.add ((((constJet 2).mul x).mul y).mul z)

private lemma hasVolumeSqEdgeJet {a b c d e f : Jet} {u v w p q r : ℝ → ℝ}
    (ha : HasJet u a) (hb : HasJet v b) (hc : HasJet w c)
    (hd : HasJet p d) (he : HasJet q e) (hf : HasJet r f) :
    HasJet (fun t => tetDetSqOfEdges (u t) (v t) (w t) (p t) (q t) (r t))
      (volumeSqEdgeJet a b c d e f) := by
  have hx := hasAverageJet ha hb hd
  have hy := hasAverageJet ha hc he
  have hz := hasAverageJet hb hc hf
  simpa only [tetDetSqOfEdges, volumeSqEdgeJet, pow_two] using
    (((((ha.mul hb).mul hc).sub (ha.mul (hz.mul hz))).sub (hb.mul (hy.mul hy))).sub
      (hc.mul (hx.mul hx))).add (((hasConstJet 2).mul hx).mul hy |>.mul hz)

private noncomputable def areaEdgeJet (a b c d e f : Jet) : Jet :=
  ((((faceSqEdgeJet a b d).sqrt).add (faceSqEdgeJet a c e).sqrt).add
    (faceSqEdgeJet b c f).sqrt).add (faceSqEdgeJet d e f).sqrt

private noncomputable def scoreEdgeJet (a b c d e f : Jet) : Jet :=
  let A := areaEdgeJet a b c d e f
  (volumeSqEdgeJet a b c d e f).mul (((A.mul A).mul A).inv)

private lemma hasScoreEdgeJet {a b c d e f : Jet} {u v w p q r : ℝ → ℝ}
    (ha : HasJet u a) (hb : HasJet v b) (hc : HasJet w c)
    (hd : HasJet p d) (he : HasJet q e) (hf : HasJet r f)
    (h₁ : 0 < (faceSqEdgeJet a b d).constant) (h₂ : 0 < (faceSqEdgeJet a c e).constant)
    (h₃ : 0 < (faceSqEdgeJet b c f).constant) (h₄ : 0 < (faceSqEdgeJet d e f).constant) :
    HasJet (fun t => tetScoreOfEdges (u t) (v t) (w t) (p t) (q t) (r t))
      (scoreEdgeJet a b c d e f) := by
  have hA := ((((hasFaceSqEdgeJet ha hb hd).sqrt h₁).add
    ((hasFaceSqEdgeJet ha hc he).sqrt h₂)).add ((hasFaceSqEdgeJet hb hc hf).sqrt h₃)).add
      ((hasFaceSqEdgeJet hd he hf).sqrt h₄)
  have hpos : 0 < (areaEdgeJet a b c d e f).constant := by
    simp only [areaEdgeJet, Jet.add, Jet.sqrt]
    positivity
  let A := areaEdgeJet a b c d e f
  have hne : ((A.mul A).mul A).constant ≠ 0 := by
    change A.constant * A.constant * A.constant ≠ 0
    change 0 < A.constant at hpos
    positivity
  have hA' := ((hA.mul hA).mul hA).inv hne
  simpa only [scoreEdgeJet, tetScoreOfEdges, areaEdgeJet, div_eq_mul_inv, pow_succ, pow_zero,
    one_mul, mul_assoc] using (hasVolumeSqEdgeJet ha hb hc hd he hf).mul hA'

private def projection (a b : Vec3) : Vec3 :=
  ⟨b.x - (a.dot b) * a.x, b.y - (a.dot b) * a.y, b.z - (a.dot b) * a.z⟩

private def tangentAt (x : Fin 6 → Vec3) (i j k : Fin 6) : Vec3 :=
  if k = i then projection (x i) (x j) else ⟨0, 0, 0⟩

private lemma projection_dot (a b c : Vec3) :
    (projection a b).dot c = b.dot c - (a.dot b) * (a.dot c) := by
  simp only [projection, Vec3.dot]
  ring

private lemma dot_projection (a b c : Vec3) :
    c.dot (projection a b) = c.dot b - (a.dot b) * (c.dot a) := by
  simp only [projection, Vec3.dot]
  ring

private lemma dot_self (a : Vec3) : a.dot a = a.normSq := by
  simp only [Vec3.dot, Vec3.normSq, pow_two]

private lemma projection_normSq {a b : Vec3} (ha : a.normSq = 1) (hb : b.normSq = 1) :
    (projection a b).normSq = 1 - (a.dot b) ^ 2 := by
  calc
    _ = b.normSq - 2 * (a.dot b) ^ 2 + (a.dot b) ^ 2 * a.normSq := by
      simp only [projection, Vec3.normSq, Vec3.dot]
      ring
    _ = _ := by rw [ha, hb]; ring

private lemma tangentAt_isTangent (x : Fin 6 → Vec3) (hu : ∀ k, (x k).normSq = 1)
    (i j k : Fin 6) : (x k).dot (tangentAt x i j k) = 0 := by
  by_cases h : k = i
  · subst k
    simp only [tangentAt, ite_true, dot_projection, dot_self (x i), hu i, mul_one, sub_self]
  · simp [tangentAt, h, Vec3.dot]

private def dotJet (a b : VecJet) : Jet :=
  ((a.x.mul b.x).add (a.y.mul b.y)).add (a.z.mul b.z)

private lemma hasDotJet {f g : ℝ → Vec3} {a b : VecJet} (ha : HasVecJet f a)
    (hb : HasVecJet g b) : HasJet (fun t => (f t).dot (g t)) (dotJet a b) :=
  ((ha.1.mul hb.1).add (ha.2.1.mul hb.2.1)).add (ha.2.2.mul hb.2.2)

private lemma dotJet_chart_formula (a b u v : Vec3) :
    dotJet (chartJet a u) (chartJet b v) =
      ⟨a.dot b, u.dot b + a.dot v, u.dot v - (u.normSq + v.normSq) / 2 * a.dot b⟩ := by
  simp only [dotJet, chartJet, Jet.mul, Jet.add, Vec3.dot]
  congr 1 <;> ring

/-- The Gram entry jet for moving vertex `i` toward the tangent projection
of vertex `j`. Its coefficients are polynomials in the base Gram entries. -/
def directionalDotJet (G : Matrix (Fin 6) (Fin 6) ℝ) (i j k l : Fin 6) : Jet :=
  let sk : ℝ := if k = i then 1 else 0
  let sl : ℝ := if l = i then 1 else 0
  ⟨G k l,
   sk * (G j l - G i j * G i l) + sl * (G k j - G i j * G k i),
   (sk * sl - (sk + sl) / 2 * G k l) * (1 - G i j ^ 2)⟩

private lemma directedDotJet_eq_chart (x : Fin 6 → Vec3) (hu : ∀ k, (x k).normSq = 1)
    (i j k l : Fin 6) :
    dotJet (chartJet (x k) (tangentAt x i j k)) (chartJet (x l) (tangentAt x i j l)) =
      directionalDotJet (fun p q => (x p).dot (x q)) i j k l := by
  rw [dotJet_chart_formula]
  have hzero1 (a : Vec3) : (⟨0, 0, 0⟩ : Vec3).dot a = 0 := by simp [Vec3.dot]
  have hzero2 (a : Vec3) : a.dot (⟨0, 0, 0⟩ : Vec3) = 0 := by simp [Vec3.dot]
  have hzero : (⟨0, 0, 0⟩ : Vec3).normSq = 0 := by norm_num [Vec3.normSq]
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst k
    subst l
    simp only [tangentAt, directionalDotJet, ite_true, projection_dot, dot_projection,
      dot_self (projection (x i) (x j)), projection_normSq (hu i) (hu j)]
    congr 1 <;> ring
  · subst k
    simp only [tangentAt, directionalDotJet, ite_true, ite_eq_right hl, projection_dot,
      projection_normSq (hu i) (hu j), hzero2, hzero]
    congr 1 <;> ring
  · subst l
    simp only [tangentAt, directionalDotJet, ite_true, ite_eq_right hk, dot_projection,
      projection_normSq (hu i) (hu j), hzero1, hzero]
    congr 1 <;> ring
  · simp only [tangentAt, directionalDotJet, ite_eq_right hk, ite_eq_right hl,
      hzero1, hzero2, hzero]
    congr 1 <;> ring

private def directionalEdgeJet (G : Matrix (Fin 6) (Fin 6) ℝ) (i j k l : Fin 6) : Jet :=
  (constJet 2).sub ((directionalDotJet G i j k l).scale 2)

/-- The jet of the six-point score under the chosen one-vertex variation. -/
def directionalGramScoreJet (G : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) : Jet :=
  let e := directionalEdgeJet G i j
  sumJet fourLabels (fun t =>
    scoreEdgeJet (e t.1 t.2.1) (e t.1 t.2.2.1) (e t.1 t.2.2.2)
      (e t.2.1 t.2.2.1) (e t.2.1 t.2.2.2) (e t.2.2.1 t.2.2.2))

private lemma hasDirectionalEdgeJet (x : Fin 6 → Vec3) (hu : ∀ k, (x k).normSq = 1)
    (i j k l : Fin 6) :
    HasJet (fun t => sqDist (sphereChart (x k) (tangentAt x i j k) t)
      (sphereChart (x l) (tangentAt x i j l) t))
      (directionalEdgeJet (fun p q => (x p).dot (x q)) i j k l) := by
  let z (k : Fin 6) (t : ℝ) := sphereChart (x k) (tangentAt x i j k) t
  have hnorm (k : Fin 6) : ∀ᶠ t in 𝓝 (0 : ℝ), (z k t).normSq = 1 := by
    have hc : ContinuousAt (fun t : ℝ => 1 - t ^ 2 * (tangentAt x i j k).normSq) 0 := by fun_prop
    have hp := continuousAt_const.eventually_lt hc (by simp : 0 < 1 - (0 : ℝ) ^ 2 *
      (tangentAt x i j k).normSq)
    exact hp.mono (fun _ ht => sphereChart_unit (hu k) (tangentAt_isTangent x hu i j k) ht.le)
  have hdot := hasDotJet (hasChartJet (x k) (tangentAt x i j k))
    (hasChartJet (x l) (tangentAt x i j l))
  rw [directedDotJet_eq_chart x hu i j k l] at hdot
  change HasJet (fun t => sqDist (z k t) (z l t)) _
  apply ((hasConstJet 2).sub (hdot.scale 2)).congr
  filter_upwards [hnorm k, hnorm l] with t hkt hlt
  exact (sqDist_eq_two_sub_twice_dot hkt hlt).symm

private lemma hasDirectionalGramScoreJet (x : Fin 6 → Vec3) (hu : ∀ k, (x k).normSq = 1)
    (hinj : Function.Injective x) (i j : Fin 6) :
    HasJet (fun t => sixScore (fun k => sphereChart (x k) (tangentAt x i j k) t))
      (directionalGramScoreJet (fun p q => (x p).dot (x q)) i j) := by
  let z (k : Fin 6) (t : ℝ) := sphereChart (x k) (tangentAt x i j k) t
  let e := directionalEdgeJet (fun p q => (x p).dot (x q)) i j
  have hEdge (k l : Fin 6) : HasJet (fun t => sqDist (z k t) (z l t)) (e k l) :=
    hasDirectionalEdgeJet x hu i j k l
  have hEdgePos (k l : Fin 6) (hkl : k ≠ l) : 0 < sqDist (x k) (x l) :=
    lt_of_le_of_ne (normSq_nonneg _)
      (Ne.symm ((sqDist_eq_zero_iff _ _).not.mpr (fun heq => hkl (hinj heq))))
  have hp (k l m : Fin 6) (hkl : k < l) (hlm : l < m) :
      0 < (faceSqEdgeJet (e k l) (e k m) (e l m)).constant := by
    have hF := (hasFaceSqEdgeJet (hEdge k l) (hEdge k m) (hEdge l m)).value
    change faceAreaSqOfEdges (sqDist (z k 0) (z l 0)) (sqDist (z k 0) (z m 0))
      (sqDist (z l 0) (z m 0)) = _ at hF
    simp only [z, sphereChart_zero] at hF
    rw [← hF]
    apply Real.sqrt_pos.mp
    rw [← faceDoubleArea_eq_sqrt_edge_formula]
    have hN : 0 < faceDoubleArea (x k) (x l) (x m) ^ 2 := by
      rw [faceDoubleArea_sq_eq_det_add_edges (hu k) (hu l) (hu m)]
      have hk := hEdgePos k l hkl.ne
      have hl := hEdgePos k m (hkl.trans hlm).ne
      have hm := hEdgePos l m hlm.ne
      positivity
    apply (pow_lt_pow_iff_left₀ (by norm_num) (faceDoubleArea_nonneg _ _ _)
      (by decide : (2 : ℕ) ≠ 0)).1
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hN
  apply hasSumJet
  intro T hT
  obtain ⟨h01, h12, h23⟩ := (mem_fourLabels T).1 hT
  let a := T.1
  let b := T.2.1
  let c := T.2.2.1
  let d := T.2.2.2
  have hJ := hasScoreEdgeJet (hEdge a b) (hEdge a c) (hEdge a d)
    (hEdge b c) (hEdge b d) (hEdge c d) (hp a b c h01 h12) (hp a b d h01 (h12.trans h23))
    (hp a c d (h01.trans h12) h23) (hp b c d h12 h23)
  exact hJ.congr (Eventually.of_forall (fun t =>
    (tetScore_eq_edge_formula (z a t) (z b t) (z c t) (z d t)).symm))

set_option maxRecDepth 2048 in
-- The derivative rule expands the sum over the fifteen tetrahedra.
/-- A necessary stationary condition stated entirely in the Gram entries,
so it can be checked within a rank-three Gram chart. -/
theorem globalMeanMax_directionalGram_linear_zero (x : Fin 6 → Vec3) (hu : ∀ k, (x k).normSq = 1)
    (hmax : ∀ y : Fin 6 → Vec3, (∀ k, (y k).normSq = 1) →
      meanSphericity y ≤ meanSphericity x) (i j : Fin 6) :
    (directionalGramScoreJet (fun p q => (x p).dot (x q)) i j).linear = 0 := by
  have hG := hasDirectionalGramScoreJet x hu (injective_of_global_meanMax hmax) i j
  have hJ := hasSphereVariationJet (h := tangentAt x i j) hu (injective_of_global_meanMax hmax)
  have h := hG.hasDerivAt.unique hJ.hasDerivAt
  rw [h, globalMeanMax_tangentVariation_zero hu hmax (tangentAt x i j)
    (tangentAt_isTangent x hu i j)]

set_option maxRecDepth 2048 in
-- The second-order rule elaborates the same finite score expression.
/-- The Gram-matrix second derivative in each one-vertex direction cannot be
positive at a global maximum. -/
theorem globalMeanMax_directionalGram_quadratic_nonpos (x : Fin 6 → Vec3)
    (hu : ∀ k, (x k).normSq = 1)
    (hmax : ∀ y : Fin 6 → Vec3, (∀ k, (y k).normSq = 1) →
      meanSphericity y ≤ meanSphericity x) (i j : Fin 6) :
    (directionalGramScoreJet (fun p q => (x p).dot (x q)) i j).quadratic ≤ 0 := by
  have hG := hasDirectionalGramScoreJet x hu (injective_of_global_meanMax hmax) i j
  exact hG.quadratic_nonpos_of_isLocalMax
    (globalMeanMax_isLocalMax_tangentCurve hu hmax (tangentAt x i j)
      (tangentAt_isTangent x hu i j))

end

end Local

end BaoFour
