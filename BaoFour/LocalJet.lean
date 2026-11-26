import BaoFour.Octahedron

/-! Quadratic expansions of the six-point score along curves through an octahedron. -/

namespace BaoFour
namespace Local

open Filter Topology

/-- Coefficients through order two in the curve parameter. -/
structure Jet where
  constant : ℝ
  linear : ℝ
  quadratic : ℝ

def Jet.eval (a : Jet) (t : ℝ) : ℝ :=
  a.constant + a.linear * t + a.quadratic * t ^ 2

def Jet.add (a b : Jet) : Jet :=
  ⟨a.constant + b.constant, a.linear + b.linear, a.quadratic + b.quadratic⟩

def Jet.sub (a b : Jet) : Jet :=
  ⟨a.constant - b.constant, a.linear - b.linear, a.quadratic - b.quadratic⟩

def Jet.mul (a b : Jet) : Jet :=
  ⟨a.constant * b.constant,
    a.linear * b.constant + a.constant * b.linear,
    a.quadratic * b.constant + a.linear * b.linear + a.constant * b.quadratic⟩

noncomputable def Jet.inv (a : Jet) : Jet :=
  ⟨a.constant⁻¹, -a.linear / a.constant ^ 2,
    a.linear ^ 2 / a.constant ^ 3 - a.quadratic / a.constant ^ 2⟩

noncomputable def Jet.sqrt (a : Jet) : Jet :=
  let s := Real.sqrt a.constant
  let b := a.linear / (2 * s)
  ⟨s, b, (a.quadratic - b ^ 2) / (2 * s)⟩

/-- A polynomial expansion with a continuous, vanishing remainder after division by (t^2). -/
def HasJet (f : ℝ → ℝ) (a : Jet) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ r 0 = 0 ∧ f =ᶠ[𝓝 0] fun t => a.eval t + t ^ 2 * r t

theorem HasJet.of_eval (a : Jet) : HasJet a.eval a :=
  ⟨fun _ => 0, continuousAt_const, rfl, Filter.Eventually.of_forall (by simp)⟩

theorem HasJet.congr {f g : ℝ → ℝ} {a : Jet} (hf : HasJet f a) (hfg : f =ᶠ[𝓝 0] g) :
    HasJet g a := by
  obtain ⟨r, hr, hr₀, he⟩ := hf
  exact ⟨r, hr, hr₀, hfg.symm.trans he⟩

theorem HasJet.value {f : ℝ → ℝ} {a : Jet} (h : HasJet f a) : f 0 = a.constant := by
  obtain ⟨r, _, _, hr⟩ := h
  simpa only [Jet.eval, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_mul]
    using hr.self_of_nhds

theorem HasJet.continuous {f : ℝ → ℝ} {a : Jet} (h : HasJet f a) : ContinuousAt f 0 := by
  obtain ⟨r, hr, _, he⟩ := h
  apply ContinuousAt.congr _ he.symm
  unfold Jet.eval
  fun_prop

theorem HasJet.add {f g : ℝ → ℝ} {a b : Jet}
    (ha : HasJet f a) (hb : HasJet g b) : HasJet (fun t => f t + g t) (a.add b) := by
  obtain ⟨r, hr, r0, hfr⟩ := ha
  obtain ⟨s, hs, s0, hgs⟩ := hb
  refine ⟨fun t => r t + s t, hr.add hs, by simp only [r0, s0, add_zero], ?_⟩
  filter_upwards [hfr, hgs] with t hf hg
  rw [hf, hg]
  simp only [Jet.eval, Jet.add]
  ring

theorem HasJet.sub {f g : ℝ → ℝ} {a b : Jet}
    (ha : HasJet f a) (hb : HasJet g b) : HasJet (fun t => f t - g t) (a.sub b) := by
  obtain ⟨r, hr, r0, hfr⟩ := ha
  obtain ⟨s, hs, s0, hgs⟩ := hb
  refine ⟨fun t => r t - s t, hr.sub hs, by simp only [r0, s0, sub_zero], ?_⟩
  filter_upwards [hfr, hgs] with t hf hg
  rw [hf, hg]
  simp only [Jet.eval, Jet.sub]
  ring

theorem HasJet.mul {f g : ℝ → ℝ} {a b : Jet}
    (ha : HasJet f a) (hb : HasJet g b) : HasJet (fun t => f t * g t) (a.mul b) := by
  obtain ⟨r, hr, r0, hfr⟩ := ha
  obtain ⟨s, hs, s0, hgs⟩ := hb
  let rem := fun t : ℝ => a.eval t * s t + b.eval t * r t + t ^ 2 * r t * s t +
    t * (a.quadratic * b.linear + a.linear * b.quadratic) + t ^ 2 * a.quadratic * b.quadratic
  refine ⟨rem, ?_, ?_, ?_⟩
  · unfold rem Jet.eval
    fun_prop
  · simp [rem, r0, s0]
  · filter_upwards [hfr, hgs] with t hf hg
    rw [hf, hg]
    simp only [rem, Jet.eval, Jet.mul]
    ring

theorem HasJet.inv {f : ℝ → ℝ} {a : Jet} (ha : HasJet f a) (h₀ : a.constant ≠ 0) :
    HasJet (fun t => (f t)⁻¹) a.inv := by
  have hprod : a.mul a.inv = (⟨1, 0, 0⟩ : Jet) := by
    cases a
    simp only [Jet.inv, Jet.mul] at h₀ ⊢
    congr 1 <;> field_simp <;> ring
  have hm := ha.mul (HasJet.of_eval a.inv)
  rw [hprod] at hm
  obtain ⟨r, hr, r₀, he⟩ := hm
  have hf₀ : f 0 ≠ 0 := by rw [ha.value]; exact h₀
  refine ⟨fun t => -r t / f t, hr.neg.div ha.continuous hf₀, by simp [r₀], ?_⟩
  filter_upwards [he, ha.continuous.eventually_ne hf₀] with t ht hf
  simp only [Jet.eval, zero_mul, add_zero] at ht
  field_simp [hf]
  simp only [Jet.eval]
  nlinarith only [ht]

theorem HasJet.sqrt {f : ℝ → ℝ} {a : Jet} (ha : HasJet f a) (h₀ : 0 < a.constant) :
    HasJet (fun t => Real.sqrt (f t)) a.sqrt := by
  have hsq : a.sqrt.mul a.sqrt = a := by
    obtain ⟨a₀, a₁, a₂⟩ := a
    change 0 < a₀ at h₀
    let u := Real.sqrt a₀
    have hu : u ≠ 0 := (Real.sqrt_pos.2 h₀).ne'
    have hu₂ : u ^ 2 = a₀ := Real.sq_sqrt h₀.le
    change Jet.mk (u * u) (a₁ / (2 * u) * u + u * (a₁ / (2 * u))) _ = _
    congr 1
    · nlinarith only [hu₂]
    · field_simp
      ring
    · change (a₂ - (a₁ / (2 * u)) ^ 2) / (2 * u) * u +
        a₁ / (2 * u) * (a₁ / (2 * u)) + u * ((a₂ - (a₁ / (2 * u)) ^ 2) / (2 * u)) = a₂
      field_simp
      ring
  have hm := (HasJet.of_eval a.sqrt).mul (HasJet.of_eval a.sqrt)
  rw [hsq] at hm
  obtain ⟨r, hr, r₀, he⟩ := ha.sub hm
  have hfp : 0 < f 0 := by rw [ha.value]; exact h₀
  let den := fun t => Real.sqrt (f t) + a.sqrt.eval t
  have hd : ContinuousAt den 0 := ha.continuous.sqrt.add (HasJet.of_eval _).continuous
  have hd₀ : den 0 ≠ 0 := by
    have hs := Real.sqrt_pos.2 h₀
    simp only [den, Jet.eval, Jet.sqrt, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, ha.value]
    exact (add_pos hs hs).ne'
  refine ⟨fun t => r t / den t, hr.div hd hd₀, by simp [r₀], ?_⟩
  filter_upwards [he, continuousAt_const.eventually_lt ha.continuous hfp, hd.eventually_ne hd₀]
    with t ht hf hn
  have hprod : (Real.sqrt (f t) - a.sqrt.eval t) * den t = t ^ 2 * r t := by
    change (Real.sqrt (f t) - a.sqrt.eval t) * (Real.sqrt (f t) + a.sqrt.eval t) = _
    have hzero : (a.sub a).eval t = 0 := by simp [Jet.eval, Jet.sub]
    rw [hzero, zero_add] at ht
    have hs := Real.sq_sqrt hf.le
    nlinarith only [hs, ht]
  change Real.sqrt (f t) = a.sqrt.eval t + t ^ 2 * (r t / den t)
  field_simp [hn]
  nlinarith only [hprod]

/-- A negative quadratic coefficient gives strict decrease on a punctured interval. -/
theorem HasJet.strict_near_zero {f : ℝ → ℝ} {a : Jet} (h : HasJet f a)
    (hl : a.linear = 0) (hq : a.quadratic < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → f t < f 0 := by
  have hvalue := h.value
  obtain ⟨r, hr, hr₀, he⟩ := h
  have hc : ContinuousAt (fun t => a.quadratic + r t) 0 := continuousAt_const.add hr
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), a.quadratic + r t < 0 :=
    hc.eventually_lt continuousAt_const (by simpa only [hr₀, add_zero] using hq)
  filter_upwards [he, hsmall] with t ht hqt
  intro hn
  have hp : 0 < t ^ 2 := sq_pos_of_ne_zero hn
  have hprod := mul_neg_of_pos_of_neg hp hqt
  calc
    f t = a.constant + t ^ 2 * (a.quadratic + r t) := by
      rw [ht]
      simp only [Jet.eval, hl, zero_mul, add_zero]
      ring
    _ < a.constant := by linarith only [hprod]
    _ = f 0 := hvalue.symm

/-- Coordinatewise expansions of a curve in three-space. -/
structure VecJet where
  x : Jet
  y : Jet
  z : Jet

def HasVecJet (f : ℝ → Vec3) (a : VecJet) : Prop :=
  HasJet (fun t => (f t).x) a.x ∧ HasJet (fun t => (f t).y) a.y ∧ HasJet (fun t => (f t).z) a.z

def VecJet.sub (a b : VecJet) : VecJet := ⟨a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩

theorem HasVecJet.sub {f g : ℝ → Vec3} {a b : VecJet}
    (ha : HasVecJet f a) (hb : HasVecJet g b) :
    HasVecJet (fun t => f t - g t) (a.sub b) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.sub hb.2.2⟩

def VecJet.cross (a b : VecJet) : VecJet :=
  ⟨(a.y.mul b.z).sub (a.z.mul b.y), (a.z.mul b.x).sub (a.x.mul b.z),
    (a.x.mul b.y).sub (a.y.mul b.x)⟩

theorem HasVecJet.cross {f g : ℝ → Vec3} {a b : VecJet}
    (ha : HasVecJet f a) (hb : HasVecJet g b) :
    HasVecJet (fun t => (f t).cross (g t)) (a.cross b) :=
  ⟨(ha.2.1.mul hb.2.2).sub (ha.2.2.mul hb.2.1),
    (ha.2.2.mul hb.1).sub (ha.1.mul hb.2.2), (ha.1.mul hb.2.1).sub (ha.2.1.mul hb.1)⟩

def VecJet.normSq (a : VecJet) : Jet :=
  ((a.x.mul a.x).add (a.y.mul a.y)).add (a.z.mul a.z)

theorem HasVecJet.normSq {f : ℝ → Vec3} {a : VecJet} (ha : HasVecJet f a) :
    HasJet (fun t => (f t).normSq) a.normSq := by
  simpa only [Vec3.normSq, VecJet.normSq, pow_two] using
    ((ha.1.mul ha.1).add (ha.2.1.mul ha.2.1)).add (ha.2.2.mul ha.2.2)

def detJet (a b c : VecJet) : Jet :=
  ((a.x.mul ((b.y.mul c.z).sub (b.z.mul c.y))).sub
    (a.y.mul ((b.x.mul c.z).sub (b.z.mul c.x)))).add
      (a.z.mul ((b.x.mul c.y).sub (b.y.mul c.x)))

theorem hasDetJet {f g h : ℝ → Vec3} {a b c : VecJet}
    (ha : HasVecJet f a) (hb : HasVecJet g b) (hc : HasVecJet h c) :
    HasJet (fun t => det3 (f t) (g t) (h t)) (detJet a b c) :=
  ((ha.1.mul ((hb.2.1.mul hc.2.2).sub (hb.2.2.mul hc.2.1))).sub
    (ha.2.1.mul ((hb.1.mul hc.2.2).sub (hb.2.2.mul hc.1)))).add
      (ha.2.2.mul ((hb.1.mul hc.2.1).sub (hb.2.1.mul hc.1)))

def faceSqJet (a b c : VecJet) : Jet := ((b.sub a).cross (c.sub a)).normSq

noncomputable def faceJet (a b c : VecJet) : Jet := (faceSqJet a b c).sqrt

theorem hasFaceJet {f g h : ℝ → Vec3} {a b c : VecJet}
    (ha : HasVecJet f a) (hb : HasVecJet g b) (hc : HasVecJet h c)
    (hpos : 0 < (faceSqJet a b c).constant) :
    HasJet (fun t => faceDoubleArea (f t) (g t) (h t)) (faceJet a b c) :=
  (((hb.sub ha).cross (hc.sub ha)).normSq).sqrt hpos

noncomputable def areaJet (a b c d : VecJet) : Jet :=
  (((faceJet a b c).add (faceJet a b d)).add (faceJet a c d)).add (faceJet b c d)

noncomputable def tetJet (a b c d : VecJet) : Jet :=
  let det := detJet (b.sub a) (c.sub a) (d.sub a)
  let area := areaJet a b c d
  (det.mul det).mul (((area.mul area).mul area).inv)

private theorem scoreJet_quadratic (d n : Jet) :
    ((d.mul d).mul (((n.mul n).mul n).inv)).quadratic =
      (d.linear ^ 2 + 2 * d.constant * d.quadratic) / n.constant ^ 3 +
      (-6 * d.constant * d.linear * n.linear - 3 * d.constant ^ 2 * n.quadratic) /
        n.constant ^ 4 + 6 * d.constant ^ 2 * n.linear ^ 2 / n.constant ^ 5 := by
  by_cases h : n.constant = 0
  · simp [Jet.mul, Jet.inv, h]
  · simp only [Jet.mul, Jet.inv]
    field_simp
    ring

theorem tetJet_quadratic (a b c d : VecJet) :
    (tetJet a b c d).quadratic =
      let vol := detJet (b.sub a) (c.sub a) (d.sub a)
      let area := areaJet a b c d
      (vol.linear ^ 2 + 2 * vol.constant * vol.quadratic) / area.constant ^ 3 +
      (-6 * vol.constant * vol.linear * area.linear - 3 * vol.constant ^ 2 * area.quadratic) /
        area.constant ^ 4 + 6 * vol.constant ^ 2 * area.linear ^ 2 / area.constant ^ 5 :=
  scoreJet_quadratic _ _

private theorem scoreJet_linear (d n : Jet) :
    ((d.mul d).mul (((n.mul n).mul n).inv)).linear =
      2 * d.constant * d.linear / n.constant ^ 3 -
        3 * d.constant ^ 2 * n.linear / n.constant ^ 4 := by
  by_cases h : n.constant = 0
  · simp [Jet.mul, Jet.inv, h]
  · simp only [Jet.mul, Jet.inv]
    field_simp
    ring

theorem tetJet_linear (a b c d : VecJet) :
    (tetJet a b c d).linear =
      let vol := detJet (b.sub a) (c.sub a) (d.sub a)
      let area := areaJet a b c d
      2 * vol.constant * vol.linear / area.constant ^ 3 -
        3 * vol.constant ^ 2 * area.linear / area.constant ^ 4 := scoreJet_linear _ _

theorem hasTetJet {f g h i : ℝ → Vec3} {a b c d : VecJet}
    (ha : HasVecJet f a) (hb : HasVecJet g b) (hc : HasVecJet h c) (hd : HasVecJet i d)
    (h₁ : 0 < (faceSqJet a b c).constant) (h₂ : 0 < (faceSqJet a b d).constant)
    (h₃ : 0 < (faceSqJet a c d).constant) (h₄ : 0 < (faceSqJet b c d).constant) :
    HasJet (fun t => tetScore (f t) (g t) (h t) (i t)) (tetJet a b c d) := by
  have hvol := hasDetJet (hb.sub ha) (hc.sub ha) (hd.sub ha)
  have harea := (((hasFaceJet ha hb hc h₁).add (hasFaceJet ha hb hd h₂)).add
    (hasFaceJet ha hc hd h₃)).add (hasFaceJet hb hc hd h₄)
  have hpos : 0 < (areaJet a b c d).constant := by
    change 0 < Real.sqrt (faceSqJet a b c).constant + Real.sqrt (faceSqJet a b d).constant +
      Real.sqrt (faceSqJet a c d).constant + Real.sqrt (faceSqJet b c d).constant
    positivity
  have hne : (((areaJet a b c d).mul (areaJet a b c d)).mul
    (areaJet a b c d)).constant ≠ 0 := by
    change (areaJet a b c d).constant * (areaJet a b c d).constant *
      (areaJet a b c d).constant ≠ 0
    positivity
  have hproduct := (hvol.mul hvol).mul (((harea.mul harea).mul harea).inv hne)
  simpa only [tetJet, areaJet, tetScore, tetDoubleArea, tetDet, pow_succ, pow_zero, one_mul,
    div_eq_mul_inv]
    using hproduct

def sumJet {ι : Type} (s : Finset ι) (v : ι → Jet) : Jet :=
  ⟨∑ i ∈ s, (v i).constant, ∑ i ∈ s, (v i).linear, ∑ i ∈ s, (v i).quadratic⟩

theorem hasSumJet {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → Jet}
    (hv : ∀ i ∈ s, HasJet (f i) (v i)) :
    HasJet (fun t => ∑ i ∈ s, f i t) (sumJet s v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sumJet, Finset.sum_empty]
    refine ⟨fun _ => 0, continuousAt_const, rfl, Filter.Eventually.of_forall ?_⟩
    simp [Jet.eval]
  | @insert i s hi ih =>
    have hhead := hv i (Finset.mem_insert_self i s)
    have htail := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, sumJet, Jet.add] using hhead.add htail

/-- The actual spherical chart whose quadratic coefficients are computed below. -/
noncomputable def sphereChart (e h : Vec3) (t : ℝ) : Vec3 :=
  let radial := Real.sqrt (1 - t ^ 2 * h.normSq)
  ⟨e.x * radial + t * h.x, e.y * radial + t * h.y, e.z * radial + t * h.z⟩

theorem sphereChart_zero (e h : Vec3) : sphereChart e h 0 = e := by
  cases e
  simp [sphereChart]

theorem sphereChart_unit {e h : Vec3} (he : e.normSq = 1) (ho : e.dot h = 0)
    {t : ℝ} (ht : 0 ≤ 1 - t ^ 2 * h.normSq) : (sphereChart e h t).normSq = 1 := by
  have hid : (sphereChart e h t).normSq =
      e.normSq * (Real.sqrt (1 - t ^ 2 * h.normSq)) ^ 2 +
        2 * (e.dot h) * t * Real.sqrt (1 - t ^ 2 * h.normSq) + t ^ 2 * h.normSq := by
    simp only [sphereChart, Vec3.normSq, Vec3.dot]
    ring
  rw [hid, he, ho, Real.sq_sqrt ht]
  ring

noncomputable def chartJet (e h : Vec3) : VecJet :=
  ⟨⟨e.x, h.x, -h.normSq * e.x / 2⟩, ⟨e.y, h.y, -h.normSq * e.y / 2⟩,
    ⟨e.z, h.z, -h.normSq * e.z / 2⟩⟩

theorem hasChartJet (e h : Vec3) : HasVecJet (sphereChart e h) (chartJet e h) := by
  have hrad : HasJet (fun t : ℝ => 1 - t ^ 2 * h.normSq) ⟨1, 0, -h.normSq⟩ := by
    refine ⟨fun _ => 0, continuousAt_const, rfl, Filter.Eventually.of_forall ?_⟩
    intro t
    simp only [Jet.eval]
    ring
  have hsqrt := hrad.sqrt (by norm_num : 0 < (⟨1, 0, -h.normSq⟩ : Jet).constant)
  have hc (a b : ℝ) : HasJet (fun t => a * Real.sqrt (1 - t ^ 2 * h.normSq) + t * b)
      ⟨a, b, -h.normSq * a / 2⟩ := by
    have ha : HasJet (fun _ => a) ⟨a, 0, 0⟩ :=
      (HasJet.of_eval _).congr (Filter.Eventually.of_forall fun t => by simp [Jet.eval])
    have hb : HasJet (fun t => t * b) ⟨0, b, 0⟩ := by
      exact (HasJet.of_eval _).congr (Filter.Eventually.of_forall fun t => by
        simp [Jet.eval, mul_comm])
    convert (ha.mul hsqrt).add hb using 1
    simp [Jet.mul, Jet.add, Jet.sqrt]
    ring
  exact ⟨hc e.x h.x, hc e.y h.y, hc e.z h.z⟩

noncomputable def chartScoreJet (h : Fin 6 → Vec3) : Jet :=
  let v := fun i => chartJet (octahedron i) (h i)
  sumJet fourLabels (fun t => tetJet (v t.1) (v t.2.1) (v t.2.2.1) (v t.2.2.2))

private theorem chartFace_pos {i j k : Fin 6} (h : Fin 6 → Vec3) (hij : i < j) (hjk : j < k) :
    0 < (faceSqJet (chartJet (octahedron i) (h i)) (chartJet (octahedron j) (h j))
      (chartJet (octahedron k) (h k))).constant := by
  change 0 < (VecJet.normSq (((chartJet (octahedron j) (h j)).sub
    (chartJet (octahedron i) (h i))).cross ((chartJet (octahedron k) (h k)).sub
    (chartJet (octahedron i) (h i))))).constant
  have hid : (faceSqJet (chartJet (octahedron i) (h i)) (chartJet (octahedron j) (h j))
      (chartJet (octahedron k) (h k))).constant =
      (((octahedron j - octahedron i).cross (octahedron k - octahedron i)).normSq) := by
    simp only [faceSqJet, VecJet.normSq, VecJet.cross, VecJet.sub, chartJet,
      Vec3.normSq, Vec3.cross, sub_x, sub_y, sub_z, Jet.mul, Jet.add, Jet.sub, pow_two]
  change 0 < (faceSqJet _ _ _).constant
  rw [hid]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hjk <;>
    norm_num [octahedron, Vec3.normSq, Vec3.cross, e₁, ne₁, e₂, ne₂, e₃, ne₃]

/-- The Taylor coefficient expression applies to the actual six-point score. -/
theorem hasChartScoreJet (h : Fin 6 → Vec3) :
    HasJet (fun t => sixScore (fun i => sphereChart (octahedron i) (h i) t)) (chartScoreJet h) := by
  apply hasSumJet
  intro t ht
  obtain ⟨h01, h12, h23⟩ := (mem_fourLabels t).1 ht
  exact hasTetJet (hasChartJet ..) (hasChartJet ..) (hasChartJet ..) (hasChartJet ..)
    (chartFace_pos h h01 h12) (chartFace_pos h h01 (h12.trans h23))
    (chartFace_pos h (h01.trans h12) h23) (chartFace_pos h h12 h23)

def tangentModes (m a : Fin 3 → Fin 3 → ℝ) : Fin 6 → Vec3 :=
  ![⟨0, m 0 1 + a 0 1, m 0 2 + a 0 2⟩, ⟨0, m 0 1 - a 0 1, m 0 2 - a 0 2⟩,
    ⟨m 1 0 + a 1 0, 0, m 1 2 + a 1 2⟩, ⟨m 1 0 - a 1 0, 0, m 1 2 - a 1 2⟩,
    ⟨m 2 0 + a 2 0, m 2 1 + a 2 1, 0⟩, ⟨m 2 0 - a 2 0, m 2 1 - a 2 1, 0⟩]

noncomputable def tangentQuadratic (m a : Fin 3 → Fin 3 → ℝ) : ℝ :=
  let g := Real.sqrt 3;
  -(18 + 12 * g) * ((m 1 0 + m 2 0) ^ 2 + (m 0 1 + m 2 1) ^ 2 + (m 0 2 + m 1 2) ^ 2) -
    (67 / 4 + 143 / 8 * g) * ((m 1 0 - m 2 0) ^ 2 + (m 0 1 - m 2 1) ^ 2 + (m 0 2 - m 1 2) ^ 2) -
    (56 + 40 * g) * ((a 0 1 + a 1 0) ^ 2 + (a 0 2 + a 2 0) ^ 2 + (a 1 2 + a 2 1) ^ 2)


private def coordinate (v : Vec3) : Fin 3 → ℝ := ![v.x, v.y, v.z]

private def pairCoordinates (h : Fin 6 → Vec3) (combine : ℝ → ℝ → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![fun j => combine (coordinate (h 0) j) (coordinate (h 1) j),
    fun j => combine (coordinate (h 2) j) (coordinate (h 3) j),
    fun j => combine (coordinate (h 4) j) (coordinate (h 5) j)]

private theorem vec_ext {v w : Vec3} (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) :
    v = w := by
  cases v
  cases w
  simp_all

/-- The midpoint and axis coordinates cover every tangent direction at the octahedron. -/
theorem tangentModes_surj {h : Fin 6 → Vec3} (hh : ∀ i, (octahedron i).dot (h i) = 0) :
    ∃ m a, h = tangentModes m a := by
  refine ⟨pairCoordinates h (fun x y => (x + y) / 2),
    pairCoordinates h (fun x y => (x - y) / 2), ?_⟩
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hh 4
  have h₅ := hh 5
  norm_num [octahedron, Vec3.dot, e₁, ne₁, e₂, ne₂, e₃, ne₃] at h₀ h₁ h₂ h₃ h₄ h₅
  funext i
  fin_cases i <;> apply vec_ext <;>
    norm_num [tangentModes, pairCoordinates, coordinate, h₀, h₁, h₂, h₃, h₄, h₅] <;> ring

local macro "expand_tangent_jet" : tactic =>
  `(tactic|
    norm_num (config := { maxSteps := 2000000 }) [chartScoreJet, sumJet, fourLabels_eq,
      Finset.sum_insert, Finset.sum_singleton, tetJet_quadratic, tetJet_linear, areaJet, faceJet,
      faceSqJet, detJet, VecJet.sub, VecJet.cross, VecJet.normSq, Jet.sqrt, Jet.inv, Jet.mul,
      Jet.add, Jet.sub, chartJet, tangentModes, tangentQuadratic, octahedron, Vec3.normSq,
      e₁, ne₁, e₂, ne₂, e₃, ne₃])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
-- The 15 terms are expanded over the 12 off-diagonal variables.
theorem chart_quadratic (m a : Fin 3 → Fin 3 → ℝ) :
    4 * (2 + Real.sqrt 3) ^ 5 * (chartScoreJet (tangentModes m a)).quadratic =
      tangentQuadratic m a := by
  expand_tangent_jet
  have g₂ : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hs_inv : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith only [g₂]
  have hn_inv : (4 + 2 * Real.sqrt 3)⁻¹ = (2 - Real.sqrt 3) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith only [g₂]
  have hc1 : 4 + Real.sqrt 3 + Real.sqrt 3 = 4 + 2 * Real.sqrt 3 := by ring
  have hc2 : 2 + Real.sqrt 3 + Real.sqrt 3 + 2 = 4 + 2 * Real.sqrt 3 := by ring
  have hc3 : Real.sqrt 3 + Real.sqrt 3 + 2 + 2 = 4 + 2 * Real.sqrt 3 := by ring
  simp only [hc1, hc2, hc3, div_eq_mul_inv, ← inv_pow, mul_inv_rev, hs_inv, hn_inv]
  ring_nf
  grind (ringSteps := 1000000) only

set_option maxHeartbeats 8000000 in
-- The kernel expands all fifteen linear terms of the Taylor coefficient.
theorem chart_linear (m a : Fin 3 → Fin 3 → ℝ) :
    (chartScoreJet (tangentModes m a)).linear = 0 := by
  expand_tangent_jet
  ring_nf

private def midpointSumSq (m : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (m 1 0 + m 2 0) ^ 2 + (m 0 1 + m 2 1) ^ 2 + (m 0 2 + m 1 2) ^ 2

private def midpointDiffSq (m : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (m 1 0 - m 2 0) ^ 2 + (m 0 1 - m 2 1) ^ 2 + (m 0 2 - m 1 2) ^ 2

private def axisSumSq (a : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (a 0 1 + a 1 0) ^ 2 + (a 0 2 + a 2 0) ^ 2 + (a 1 2 + a 2 1) ^ 2

/-- Antisymmetric axis coefficients and zero midpoints are the tangent
directions of the rotation orbit of the regular octahedron. -/
def RotationDirection (m a : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, i ≠ j → m i j = 0) ∧ (∀ i j, i ≠ j → a i j = -a j i)

private theorem three_squares_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
    by nlinarith [sq_nonneg x, sq_nonneg y]⟩

private theorem rotation_iff (m a : Fin 3 → Fin 3 → ℝ) :
    RotationDirection m a ↔
      midpointSumSq m = 0 ∧ midpointDiffSq m = 0 ∧ axisSumSq a = 0 := by
  constructor
  · rintro ⟨hm, ha⟩
    have hm₁ := hm 1 0 (by decide)
    have hm₂ := hm 2 0 (by decide)
    have hm₃ := hm 0 1 (by decide)
    have hm₄ := hm 2 1 (by decide)
    have hm₅ := hm 0 2 (by decide)
    have hm₆ := hm 1 2 (by decide)
    have ha₁ := ha 0 1 (by decide)
    have ha₂ := ha 0 2 (by decide)
    have ha₃ := ha 1 2 (by decide)
    simp [midpointSumSq, midpointDiffSq, axisSumSq, hm₁, hm₂, hm₃, hm₄, hm₅, hm₆, ha₁, ha₂, ha₃]
  · rintro ⟨hs, hd, ha⟩
    obtain ⟨hs₁, hs₂, hs₃⟩ := three_squares_zero hs
    obtain ⟨hd₁, hd₂, hd₃⟩ := three_squares_zero hd
    obtain ⟨ha₁, ha₂, ha₃⟩ := three_squares_zero ha
    have hm₁ : m 1 0 = 0 := by linarith only [hs₁, hd₁]
    have hm₂ : m 2 0 = 0 := by linarith only [hs₁, hd₁]
    have hm₃ : m 0 1 = 0 := by linarith only [hs₂, hd₂]
    have hm₄ : m 2 1 = 0 := by linarith only [hs₂, hd₂]
    have hm₅ : m 0 2 = 0 := by linarith only [hs₃, hd₃]
    have hm₆ : m 1 2 = 0 := by linarith only [hs₃, hd₃]
    have ha₁l : a 0 1 = -a 1 0 := by linarith only [ha₁]
    have ha₁r : a 1 0 = -a 0 1 := by linarith only [ha₁]
    have ha₂l : a 0 2 = -a 2 0 := by linarith only [ha₂]
    have ha₂r : a 2 0 = -a 0 2 := by linarith only [ha₂]
    have ha₃l : a 1 2 = -a 2 1 := by linarith only [ha₃]
    have ha₃r : a 2 1 = -a 1 2 := by linarith only [ha₃]
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;>
        first | exact hm₁ | exact hm₂ | exact hm₃ | exact hm₄ | exact hm₅ | exact hm₆
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;>
        first | exact ha₁l | exact ha₁r | exact ha₂l | exact ha₂r | exact ha₃l | exact ha₃r

private theorem tangentQuadratic_sign (m a : Fin 3 → Fin 3 → ℝ) :
    tangentQuadratic m a ≤ 0 ∧
      (tangentQuadratic m a = 0 ↔ RotationDirection m a) := by
  let g := Real.sqrt 3
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  let x := midpointSumSq m
  let y := midpointDiffSq m
  let z := axisSumSq a
  have hx : 0 ≤ x := by unfold x midpointSumSq; positivity
  have hy : 0 ≤ y := by unfold y midpointDiffSq; positivity
  have hz : 0 ≤ z := by unfold z axisSumSq; positivity
  let c₁ := 18 + 12 * g
  let c₂ := 67 / 4 + 143 / 8 * g
  let c₃ := 56 + 40 * g
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  have hc₂ : 0 < c₂ := by unfold c₂; positivity
  have hc₃ : 0 < c₃ := by unfold c₃; positivity
  change -c₁ * x - c₂ * y - c₃ * z ≤ 0 ∧
    (-c₁ * x - c₂ * y - c₃ * z = 0 ↔ RotationDirection m a)
  have h₁ := mul_nonneg hc₁.le hx
  have h₂ := mul_nonneg hc₂.le hy
  have h₃ := mul_nonneg hc₃.le hz
  refine ⟨by linarith only [h₁, h₂, h₃], ?_⟩
  rw [rotation_iff]
  change _ ↔ x = 0 ∧ y = 0 ∧ z = 0
  constructor
  · intro hs
    have p₁ : c₁ * x = 0 := by linarith only [hs, h₁, h₂, h₃]
    have p₂ : c₂ * y = 0 := by linarith only [hs, h₁, h₂, h₃]
    have p₃ : c₃ * z = 0 := by linarith only [hs, h₁, h₂, h₃]
    exact ⟨(mul_eq_zero.mp p₁).resolve_left hc₁.ne',
      (mul_eq_zero.mp p₂).resolve_left hc₂.ne', (mul_eq_zero.mp p₃).resolve_left hc₃.ne'⟩
  · rintro ⟨hx₀, hy₀, hz₀⟩
    simp [hx₀, hy₀, hz₀]

private theorem sign_of_scaled {c x y : ℝ} {P : Prop}
    (hc : 0 < c) (h : c * x = y) (hs : y ≤ 0 ∧ (y = 0 ↔ P)) :
    x ≤ 0 ∧ (x = 0 ↔ P) := by
  obtain ⟨hn, hz⟩ := hs
  rw [← h] at hn hz
  exact ⟨nonpos_of_mul_nonpos_right hn hc,
    (by simpa only [mul_eq_zero, or_iff_right hc.ne'] using hz)⟩

attribute [local irreducible] chartScoreJet sixScore

/-- The exact sign and kernel of the quadratic term for every tangent direction. -/
theorem chart_quadratic_sign (m a : Fin 3 → Fin 3 → ℝ) :
    (chartScoreJet (tangentModes m a)).quadratic ≤ 0 ∧
      ((chartScoreJet (tangentModes m a)).quadratic = 0 ↔ RotationDirection m a) := by
  have hp : 0 < 4 * (2 + Real.sqrt 3) ^ 5 := by positivity
  exact sign_of_scaled hp (chart_quadratic m a) (tangentQuadratic_sign m a)

/-- Each nonrotational tangent ray strictly decreases the actual six-point score. -/
theorem chart_decreases_along_nonrotation (m a : Fin 3 → Fin 3 → ℝ) (h : ¬RotationDirection m a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
      sixScore (fun i => sphereChart (octahedron i) (tangentModes m a i) t) < sixScore octahedron := by
  have hc := hasChartScoreJet (tangentModes m a)
  have hs := chart_quadratic_sign m a
  have hneg := lt_of_le_of_ne hs.1 (fun heq => h (hs.2.mp heq))
  have h0 : (fun i => sphereChart (octahedron i) (tangentModes m a i) 0) = octahedron := by
    funext i
    exact sphereChart_zero _ _
  simpa only [h0] using hc.strict_near_zero (chart_linear m a) hneg

end Local
end BaoFour
