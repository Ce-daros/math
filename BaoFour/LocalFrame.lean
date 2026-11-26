import BaoFour.Continuity
import BaoFour.GramRealization

/-! Orthonormal coordinates and a frame obtained from the first two opposite chords. -/

namespace BaoFour.Local

open Filter Topology Matrix

def vectorCoordinates (x : Vec3) : Fin 3 → ℝ := ![x.x, x.y, x.z]

def orthonormalRows (b : Fin 3 → Vec3) : Prop :=
  ∀ i j, (b i).dot (b j) = if i = j then 1 else 0

def inFrame (b : Fin 3 → Vec3) (x : Vec3) : Vec3 :=
  ⟨(b 0).dot x, (b 1).dot x, (b 2).dot x⟩

private def basisMatrix (b : Fin 3 → Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => vectorCoordinates (b i) j)

private theorem dot_coordinates (x y : Vec3) :
    vectorCoordinates x ⬝ᵥ vectorCoordinates y = x.dot y := by
  simp [dotProduct, vectorCoordinates, Vec3.dot, Fin.sum_univ_three, add_assoc]

private theorem inFrame_mulVec (b : Fin 3 → Vec3) (x : Vec3) :
    vectorCoordinates (inFrame b x) = (basisMatrix b).mulVec (vectorCoordinates x) := by
  funext i
  change vectorCoordinates (inFrame b x) i = vectorCoordinates (b i) ⬝ᵥ vectorCoordinates x
  rw [dot_coordinates]
  fin_cases i <;> rfl

theorem inFrame_dot {b : Fin 3 → Vec3} (hb : orthonormalRows b) (x y : Vec3) :
    (inFrame b x).dot (inFrame b y) = x.dot y := by
  let M := basisMatrix b
  have hrow : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change vectorCoordinates (b i) ⬝ᵥ vectorCoordinates (b j) = _
    exact (dot_coordinates _ _).trans (hb i j)
  have hcol : M.transpose * M = 1 := mul_eq_one_comm.mp hrow
  rw [← dot_coordinates, inFrame_mulVec, inFrame_mulVec]
  change M.mulVec (vectorCoordinates x) ⬝ᵥ M.mulVec (vectorCoordinates y) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hcol,
    Matrix.one_mulVec, dot_coordinates]

private lemma dot_self (x : Vec3) : x.dot x = x.normSq := by simp [Vec3.dot, Vec3.normSq, pow_two]

theorem inFrame_normSq {b : Fin 3 → Vec3} (hb : orthonormalRows b) (x : Vec3) :
    (inFrame b x).normSq = x.normSq := by
  simpa only [dot_self] using inFrame_dot hb x x

theorem inFrame_gram {b : Fin 3 → Vec3} (hb : orthonormalRows b) (x : Fin 6 → Vec3) :
    configurationGram (inFrame b ∘ x) = configurationGram x :=
  funext fun i => funext fun j => inFrame_dot hb (x i) (x j)

theorem inFrame_sixScore {b : Fin 3 → Vec3} (hb : orthonormalRows b) (x : Fin 6 → Vec3)
    (hx : ∀ i, (x i).normSq = 1) : sixScore (inFrame b ∘ x) = sixScore x := by
  calc
    _ = sixScoreOfGram (configurationGram (inFrame b ∘ x)) :=
      sixScore_eq_gram_formula _ (fun i => (inFrame_normSq hb _).trans (hx i))
    _ = sixScoreOfGram (configurationGram x) := congrArg _ (inFrame_gram hb x)
    _ = _ := (sixScore_eq_gram_formula _ hx).symm

private def scale (k : ℝ) (x : Vec3) : Vec3 := ⟨k * x.x, k * x.y, k * x.z⟩

private noncomputable def normalized (x : Vec3) : Vec3 := scale (Real.sqrt x.normSq)⁻¹ x

private lemma scale_dot (k : ℝ) (x y : Vec3) :
    (scale k x).dot y = k * x.dot y := by simp [scale, Vec3.dot]; ring

private lemma sub_dot (x y z : Vec3) : (x - y).dot z = x.dot z - y.dot z := by
  simp [Vec3.dot]
  ring

private lemma normalized_normSq {x : Vec3} (hx : 0 < x.normSq) : (normalized x).normSq = 1 := by
  have hs : Real.sqrt x.normSq ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have he : (normalized x).normSq = ((Real.sqrt x.normSq)⁻¹) ^ 2 * x.normSq := by
    simp [normalized, scale, Vec3.normSq]
    ring
  rw [he, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private lemma cross_dot_left (x y : Vec3) : (x.cross y).dot x = 0 := by
  simp [Vec3.cross, Vec3.dot]
  ring

private lemma cross_dot_right (x y : Vec3) : (x.cross y).dot y = 0 := by
  simp [Vec3.cross, Vec3.dot]
  ring

def firstChord (x : Fin 6 → Vec3) : Vec3 := x 0 - x 1

private def secondChord (x : Fin 6 → Vec3) : Vec3 := x 2 - x 3

noncomputable def firstFrameAxis (x : Fin 6 → Vec3) : Vec3 := normalized (firstChord x)

noncomputable def secondRemainder (x : Fin 6 → Vec3) : Vec3 :=
  secondChord x - scale ((secondChord x).dot (firstFrameAxis x)) (firstFrameAxis x)

noncomputable def secondFrameAxis (x : Fin 6 → Vec3) : Vec3 := normalized (secondRemainder x)

/-- A continuously selected orthonormal frame near the standard octahedron. -/
noncomputable def chordFrame (x : Fin 6 → Vec3) : Fin 3 → Vec3 :=
  ![firstFrameAxis x, secondFrameAxis x, (firstFrameAxis x).cross (secondFrameAxis x)]

theorem chordFrame_orthonormal {x : Fin 6 → Vec3}
    (ha : 0 < (firstChord x).normSq) (hb : 0 < (secondRemainder x).normSq) :
    orthonormalRows (chordFrame x) := by
  let a := firstFrameAxis x
  let b := secondFrameAxis x
  have ha' : a.normSq = 1 := normalized_normSq ha
  have hb' : b.normSq = 1 := normalized_normSq hb
  have hab : b.dot a = 0 := by
    have hp : (secondRemainder x).dot a = 0 := by
      unfold secondRemainder
      change (secondChord x - scale ((secondChord x).dot a) a).dot a = 0
      rw [sub_dot, scale_dot, dot_self, ha']
      ring
    unfold b secondFrameAxis normalized
    rw [scale_dot, hp, mul_zero]
  have hba : a.dot b = 0 := by rwa [dot_comm]
  have hc : (a.cross b).normSq = 1 := by rw [cross_normSq, ha', hb', hba]; norm_num
  have hca := cross_dot_left a b
  have hcb := cross_dot_right a b
  have hac : a.dot (a.cross b) = 0 := by rwa [dot_comm]
  have hbc : b.dot (a.cross b) = 0 := by rwa [dot_comm]
  intro i j
  change ((![a, b, a.cross b] : Fin 3 → Vec3) i).dot
    ((![a, b, a.cross b] : Fin 3 → Vec3) j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [dot_self, ha', hb', hc, hab, hba, hca, hcb, hac, hbc]

private lemma dot_normalized_left (x y : Vec3) :
    (normalized x).dot y = (Real.sqrt x.normSq)⁻¹ * x.dot y := scale_dot _ _ _

theorem chordFrame_gauge {x : Fin 6 → Vec3}
    (ha : 0 < (firstChord x).normSq) (hb : 0 < (secondRemainder x).normSq) :
    let y := inFrame (chordFrame x) ∘ x
    (y 0).y = (y 1).y ∧ (y 0).z = (y 1).z ∧ (y 2).z = (y 3).z := by
  let b := chordFrame x
  have hB := chordFrame_orthonormal ha hb
  have hs₁ : (Real.sqrt (firstChord x).normSq)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 ha).ne'
  have hs₂ : (Real.sqrt (secondRemainder x).normSq)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 hb).ne'
  have hFirst (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : (firstChord x).dot (b j) = 0 := by
    have h := hB 0 j
    rw [ite_eq_right hj] at h
    change (normalized (firstChord x)).dot (b j) = 0 at h
    rw [dot_normalized_left] at h
    exact (mul_eq_zero.mp h).resolve_left hs₁
  have hSecondRem : (secondRemainder x).dot (b 2) = 0 := by
    have h := hB 1 2
    norm_num at h
    change (normalized (secondRemainder x)).dot (b 2) = 0 at h
    rw [dot_normalized_left] at h
    exact (mul_eq_zero.mp h).resolve_left hs₂
  have hSecond : (secondChord x).dot (b 2) = 0 := by
    unfold secondRemainder at hSecondRem
    rw [sub_dot, scale_dot] at hSecondRem
    change _ - _ * (firstFrameAxis x).dot (b 2) = 0 at hSecondRem
    have h := hB 0 2
    norm_num at h
    change (firstFrameAxis x).dot (b 2) = 0 at h
    rw [h, mul_zero, sub_zero] at hSecondRem
    exact hSecondRem
  change (b 1).dot (x 0) = (b 1).dot (x 1) ∧ (b 2).dot (x 0) = (b 2).dot (x 1) ∧
    (b 2).dot (x 2) = (b 2).dot (x 3)
  have h₁ := hFirst 1 (by decide)
  have h₂ := hFirst 2 (by decide)
  rw [firstChord, sub_dot, dot_comm (x 0), dot_comm (x 1)] at h₁ h₂
  rw [secondChord, sub_dot, dot_comm (x 2), dot_comm (x 3)] at hSecond
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, sub_eq_zero.mp hSecond⟩

theorem chordFrame_atOctahedron :
    chordFrame octahedron = (![e₁, e₂, e₃] : Fin 3 → Vec3) := by
  funext i
  fin_cases i <;> norm_num [chordFrame, secondFrameAxis, secondRemainder, secondChord, firstFrameAxis,
    firstChord, normalized, scale, Vec3.normSq, Vec3.dot, Vec3.cross,
    octahedron, e₁, ne₁, e₂, ne₂, e₃, ne₃]

theorem firstChord_octahedron_pos : 0 < (firstChord octahedron).normSq := by
  norm_num [firstChord, octahedron, e₁, ne₁, Vec3.normSq]

theorem secondRemainder_octahedron_pos : 0 < (secondRemainder octahedron).normSq := by
  norm_num [secondRemainder, secondChord, firstFrameAxis, firstChord, normalized, scale,
    Vec3.dot, Vec3.normSq, octahedron, e₁, ne₁, e₂, ne₂]

structure CoordinatesContinuousAt {P : Type*} [TopologicalSpace P] (f : P → Vec3) (p : P) : Prop where
  x : ContinuousAt (fun y => (f y).x) p
  y : ContinuousAt (fun y => (f y).y) p
  z : ContinuousAt (fun y => (f y).z) p

section Continuity

variable {P : Type*} [TopologicalSpace P] {f g : P → Vec3} {p : P}

theorem CoordinatesContinuousAt.const (v : Vec3) : CoordinatesContinuousAt (fun _ : P => v) p :=
  ⟨continuousAt_const, continuousAt_const, continuousAt_const⟩

theorem CoordinatesContinuousAt.sub (hf : CoordinatesContinuousAt f p)
    (hg : CoordinatesContinuousAt g p) :
    CoordinatesContinuousAt (fun x => f x - g x) p :=
  ⟨hf.x.sub hg.x, hf.y.sub hg.y, hf.z.sub hg.z⟩

theorem CoordinatesContinuousAt.dot (hf : CoordinatesContinuousAt f p)
    (hg : CoordinatesContinuousAt g p) : ContinuousAt (fun x => (f x).dot (g x)) p :=
  ((hf.x.mul hg.x).add (hf.y.mul hg.y)).add (hf.z.mul hg.z)

theorem CoordinatesContinuousAt.normSq (hf : CoordinatesContinuousAt f p) :
    ContinuousAt (fun x => (f x).normSq) p :=
  ((hf.x.pow 2).add (hf.y.pow 2)).add (hf.z.pow 2)

private theorem CoordinatesContinuousAt.scale {r : P → ℝ} (hr : ContinuousAt r p)
    (hf : CoordinatesContinuousAt f p) : CoordinatesContinuousAt (fun x => scale (r x) (f x)) p :=
  ⟨hr.mul hf.x, hr.mul hf.y, hr.mul hf.z⟩

private theorem CoordinatesContinuousAt.normalize (hf : CoordinatesContinuousAt f p)
    (h₀ : 0 < (f p).normSq) :
    CoordinatesContinuousAt (fun x => normalized (f x)) p :=
  CoordinatesContinuousAt.scale (hf.normSq.sqrt.inv₀ (Real.sqrt_pos.2 h₀).ne') hf

private theorem CoordinatesContinuousAt.cross (hf : CoordinatesContinuousAt f p)
    (hg : CoordinatesContinuousAt g p) :
    CoordinatesContinuousAt (fun x => (f x).cross (g x)) p :=
  ⟨(hf.y.mul hg.z).sub (hf.z.mul hg.y), (hf.z.mul hg.x).sub (hf.x.mul hg.z),
    (hf.x.mul hg.y).sub (hf.y.mul hg.x)⟩

theorem CoordinatesContinuousAt.inFrame {b : P → Fin 3 → Vec3}
    (hb : ∀ j, CoordinatesContinuousAt (fun x => b x j) p) (hf : CoordinatesContinuousAt f p) :
    CoordinatesContinuousAt (fun x => inFrame (b x) (f x)) p :=
  ⟨(hb 0).dot hf, (hb 1).dot hf, (hb 2).dot hf⟩

theorem chordFrame_continuity {x : P → Fin 6 → Vec3}
    (hc : ∀ j, CoordinatesContinuousAt (fun q => x q j) p) (h₀ : x p = octahedron) :
    (∀ j, CoordinatesContinuousAt (fun q => chordFrame (x q) j) p) ∧
      (∀ᶠ q in 𝓝 p, 0 < (firstChord (x q)).normSq ∧ 0 < (secondRemainder (x q)).normSq) := by
  have hf : CoordinatesContinuousAt (fun q => firstChord (x q)) p := (hc 0).sub (hc 1)
  have hf₀ : 0 < (firstChord (x p)).normSq := by rw [h₀]; exact firstChord_octahedron_pos
  have hb₀ : 0 < (secondRemainder (x p)).normSq := by rw [h₀]; exact secondRemainder_octahedron_pos
  have ha : CoordinatesContinuousAt (fun q => firstFrameAxis (x q)) p := hf.normalize hf₀
  have hs : CoordinatesContinuousAt (fun q => secondChord (x q)) p := (hc 2).sub (hc 3)
  have hr : CoordinatesContinuousAt (fun q => secondRemainder (x q)) p :=
    hs.sub (CoordinatesContinuousAt.scale (hs.dot ha) ha)
  have hb : CoordinatesContinuousAt (fun q => secondFrameAxis (x q)) p := hr.normalize hb₀
  constructor
  · intro j
    fin_cases j <;> first | exact ha | exact hb | exact ha.cross hb
  · exact (continuousAt_const.eventually_lt hf.normSq hf₀).and
      (continuousAt_const.eventually_lt hr.normSq hb₀)

end Continuity

theorem standardFrame_identity (x : Vec3) : inFrame ![e₁, e₂, e₃] x = x := by
  cases x
  simp [inFrame, Vec3.dot, e₁, e₂, e₃]

theorem orthonormalRows_of_three {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :
    orthonormalRows ![u,v,w] := by
  have hvu : v.dot u = 0 := by rwa [dot_comm]
  have hwu : w.dot u = 0 := by rwa [dot_comm]
  have hwv : w.dot v = 0 := by rwa [dot_comm]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dot_self, hu, hv, hw, huv, huw, hvw, hvu, hwu, hwv]

theorem orthonormalRows_coordinates {u v w : Vec3}
    (hb : orthonormalRows ![u, v, w]) :
    (fun i => inFrame ![u, v, w] ((![u, -u, v, -v, w, -w] : Fin 6 → Vec3) i)) = octahedron := by
  have entry (i j : Fin 3) := hb i j
  have h00 : u.dot u = 1 := by simpa using entry 0 0
  have h01 : u.dot v = 0 := by simpa using entry 0 1
  have h02 : u.dot w = 0 := by simpa using entry 0 2
  have h10 : v.dot u = 0 := by simpa using entry 1 0
  have h11 : v.dot v = 1 := by simpa using entry 1 1
  have h12 : v.dot w = 0 := by simpa using entry 1 2
  have h20 : w.dot u = 0 := by simpa using entry 2 0
  have h21 : w.dot v = 0 := by simpa using entry 2 1
  have h22 : w.dot w = 1 := by simpa using entry 2 2
  funext i
  fin_cases i <;> norm_num [inFrame, octahedron, dot_neg_right, e₁, e₂, e₃, ne₁, ne₂, ne₃,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]

end BaoFour.Local
