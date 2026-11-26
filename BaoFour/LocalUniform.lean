import BaoFour.LocalJet

/-! Uniform control of the local score when the tangent direction varies. -/

namespace BaoFour.Local

open Filter Topology

private structure JetContinuous {P : Type*} [TopologicalSpace P] (j : P → Jet) (p : P) : Prop where
  c : ContinuousAt (fun x => (j x).constant) p
  l : ContinuousAt (fun x => (j x).linear) p
  q : ContinuousAt (fun x => (j x).quadratic) p

private theorem JetContinuous.eval {P : Type*} [TopologicalSpace P] {t : P → ℝ}
    {j : P → Jet} {p : P} (hj : JetContinuous j p) (ht : ContinuousAt t p) :
    ContinuousAt (fun x => (j x).eval (t x)) p :=
  (hj.c.add (hj.l.mul ht)).add (hj.q.mul (ht.pow 2))

private structure ParamJet {P : Type*} [TopologicalSpace P] (t f : P → ℝ)
    (j : P → Jet) (p : P) : Prop where
  jcont : JetContinuous j p
  remainder : ∃ r : P → ℝ, ContinuousAt r p ∧ r p = 0 ∧
    f =ᶠ[𝓝 p] fun x => (j x).eval (t x) + t x ^ 2 * r x

section ParamJet

variable {P : Type*} [TopologicalSpace P] {t f g : P → ℝ} {a b : P → Jet} {p : P}

private theorem ParamJet.of_eval (ha : JetContinuous a p) :
    ParamJet t (fun x => (a x).eval (t x)) a p :=
  ⟨ha, fun _ => 0, continuousAt_const, rfl, Eventually.of_forall (by simp)⟩

private theorem ParamJet.congr (h : ParamJet t f a p) (he : f =ᶠ[𝓝 p] g) :
    ParamJet t g a p := by
  obtain ⟨r, hr, hr₀, hrEq⟩ := h.remainder
  exact ⟨h.jcont, r, hr, hr₀, he.symm.trans hrEq⟩

private theorem ParamJet.value (h : ParamJet t f a p) (ht₀ : t p = 0) : f p = (a p).constant := by
  obtain ⟨r, _, _, he⟩ := h.remainder
  simpa [Jet.eval, ht₀] using he.self_of_nhds

private theorem ParamJet.continuous (h : ParamJet t f a p) (ht : ContinuousAt t p) :
    ContinuousAt f p := by
  obtain ⟨r, hr, _, he⟩ := h.remainder
  exact ((h.jcont.eval ht).add ((ht.pow 2).mul hr)).congr he.symm

private theorem ParamJet.add (ha : ParamJet t f a p) (hb : ParamJet t g b p) :
    ParamJet t (fun x => f x + g x) (fun x => (a x).add (b x)) p := by
  obtain ⟨r, hr, hr₀, hre⟩ := ha.remainder
  obtain ⟨s, hs, hs₀, hse⟩ := hb.remainder
  refine ⟨⟨ha.jcont.c.add hb.jcont.c, ha.jcont.l.add hb.jcont.l, ha.jcont.q.add hb.jcont.q⟩,
    fun x => r x + s x, hr.add hs, by simp [hr₀, hs₀], ?_⟩
  filter_upwards [hre, hse] with x hx hy
  rw [hx, hy]
  simp only [Jet.add, Jet.eval]
  ring

private theorem ParamJet.sub (ha : ParamJet t f a p) (hb : ParamJet t g b p) :
    ParamJet t (fun x => f x - g x) (fun x => (a x).sub (b x)) p := by
  obtain ⟨r, hr, hr₀, hre⟩ := ha.remainder
  obtain ⟨s, hs, hs₀, hse⟩ := hb.remainder
  refine ⟨⟨ha.jcont.c.sub hb.jcont.c, ha.jcont.l.sub hb.jcont.l, ha.jcont.q.sub hb.jcont.q⟩,
    fun x => r x - s x, hr.sub hs, by simp [hr₀, hs₀], ?_⟩
  filter_upwards [hre, hse] with x hx hy
  rw [hx, hy]
  simp only [Jet.sub, Jet.eval]
  ring

private theorem ParamJet.mul (ha : ParamJet t f a p) (hb : ParamJet t g b p)
    (ht : ContinuousAt t p) (ht₀ : t p = 0) :
    ParamJet t (fun x => f x * g x) (fun x => (a x).mul (b x)) p := by
  obtain ⟨r, hr, hr₀, hre⟩ := ha.remainder
  obtain ⟨s, hs, hs₀, hse⟩ := hb.remainder
  let e := fun x => (a x).eval (t x) * s x + (b x).eval (t x) * r x +
    t x ^ 2 * r x * s x + t x * ((a x).quadratic * (b x).linear + (a x).linear * (b x).quadratic) +
    t x ^ 2 * (a x).quadratic * (b x).quadratic
  have ea := ha.jcont.eval ht
  have eb := hb.jcont.eval ht
  have hJ : JetContinuous (fun x => (a x).mul (b x)) p :=
    ⟨ha.jcont.c.mul hb.jcont.c,
      (ha.jcont.l.mul hb.jcont.c).add (ha.jcont.c.mul hb.jcont.l),
      ((ha.jcont.q.mul hb.jcont.c).add (ha.jcont.l.mul hb.jcont.l)).add (ha.jcont.c.mul hb.jcont.q)⟩
  refine ⟨hJ, e, ?_, by simp [e, ht₀, hr₀, hs₀], ?_⟩
  · exact ((((ea.mul hs).add (eb.mul hr)).add (((ht.pow 2).mul hr).mul hs)).add
      (ht.mul ((ha.jcont.q.mul hb.jcont.l).add (ha.jcont.l.mul hb.jcont.q)))).add
        (((ht.pow 2).mul ha.jcont.q).mul hb.jcont.q)
  · filter_upwards [hre, hse] with x hx hy
    rw [hx, hy]
    simp only [e, Jet.eval, Jet.mul]
    ring

private lemma Jet.mul_inv (a : Jet) (h : a.constant ≠ 0) :
    a.mul a.inv = (⟨1, 0, 0⟩ : Jet) := by
  cases a
  simp only [Jet.mul, Jet.inv] at h ⊢
  congr 1 <;> field_simp <;> ring

private theorem ParamJet.inv (ha : ParamJet t f a p) (ht : ContinuousAt t p)
    (ht₀ : t p = 0) (ha₀ : (a p).constant ≠ 0) :
    ParamJet t (fun x => (f x)⁻¹) (fun x => (a x).inv) p := by
  have hJ : JetContinuous (fun x => (a x).inv) p := by
    have h2 := pow_ne_zero 2 ha₀
    have h3 := pow_ne_zero 3 ha₀
    refine ⟨ha.jcont.c.inv₀ ha₀, ?_, ?_⟩
    · exact ha.jcont.l.neg.div (ha.jcont.c.pow 2) h2
    · exact ((ha.jcont.l.pow 2).div (ha.jcont.c.pow 3) h3).sub
        (ha.jcont.q.div (ha.jcont.c.pow 2) h2)
  have hm := ha.mul (ParamJet.of_eval (t := t) hJ) ht ht₀
  obtain ⟨r, hr, hr₀, he⟩ := hm.remainder
  have hf₀ : f p ≠ 0 := by rwa [ha.value ht₀]
  refine ⟨hJ, fun x => -r x / f x, hr.neg.div (ha.continuous ht) hf₀, by simp [hr₀], ?_⟩
  filter_upwards [he, (ha.continuous ht).eventually_ne hf₀, ha.jcont.c.eventually_ne ha₀]
    with x hx hf hAx
  rw [Jet.mul_inv _ hAx] at hx
  simp only [Jet.eval, zero_mul, add_zero] at hx
  field_simp [hf]
  simp only [Jet.eval]
  nlinarith only [hx]

private lemma Jet.sqrt_sq (a : Jet) (h : 0 < a.constant) : a.sqrt.mul a.sqrt = a := by
  obtain ⟨c, l, q⟩ := a
  change 0 < c at h
  let s := Real.sqrt c
  have hs : s ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hs₂ : s ^ 2 = c := Real.sq_sqrt h.le
  change Jet.mk (s * s) (l / (2 * s) * s + s * (l / (2 * s))) _ = _
  congr 1
  · nlinarith only [hs₂]
  · field_simp; ring
  · change (q - (l / (2 * s)) ^ 2) / (2 * s) * s +
      l / (2 * s) * (l / (2 * s)) + s * ((q - (l / (2 * s)) ^ 2) / (2 * s)) = q
    field_simp
    ring

private theorem ParamJet.sqrt (ha : ParamJet t f a p) (ht : ContinuousAt t p)
    (ht₀ : t p = 0) (ha₀ : 0 < (a p).constant) :
    ParamJet t (fun x => Real.sqrt (f x)) (fun x => (a x).sqrt) p := by
  have hs := Real.sqrt_pos.2 ha₀
  have hne : 2 * Real.sqrt (a p).constant ≠ 0 := by positivity
  have hS := ha.jcont.c.sqrt
  have hD := (continuousAt_const (y := (2 : ℝ))).mul hS
  have hL := ha.jcont.l.div hD hne
  have hJ : JetContinuous (fun x => (a x).sqrt) p :=
    ⟨hS, hL, (ha.jcont.q.sub (hL.pow 2)).div hD hne⟩
  have hp := ParamJet.of_eval (t := t) hJ
  obtain ⟨r, hr, hr₀, he⟩ := (ha.sub (hp.mul hp ht ht₀)).remainder
  let den := fun x => Real.sqrt (f x) + (a x).sqrt.eval (t x)
  have hd : ContinuousAt den p := (ha.continuous ht).sqrt.add (hJ.eval ht)
  have hden : den p ≠ 0 := by
    simp only [den, Jet.eval, Jet.sqrt, ht₀, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, ha.value ht₀]
    exact (add_pos hs hs).ne'
  have hf₀ : 0 < f p := by rwa [ha.value ht₀]
  have hposF := continuousAt_const.eventually_lt (ha.continuous ht) hf₀
  have hposA := continuousAt_const.eventually_lt ha.jcont.c ha₀
  refine ⟨hJ, fun x => r x / den x, hr.div hd hden, by simp [hr₀], ?_⟩
  filter_upwards [he, hposF, hposA, hd.eventually_ne hden] with x hx hfx hax hdx
  rw [Jet.sqrt_sq _ hax] at hx
  have hzero : ((a x).sub (a x)).eval (t x) = 0 := by simp [Jet.eval, Jet.sub]
  rw [hzero, zero_add] at hx
  have hmul : (Real.sqrt (f x) - (a x).sqrt.eval (t x)) * den x = t x ^ 2 * r x := by
    dsimp [den]
    nlinarith only [Real.sq_sqrt hfx.le, hx]
  field_simp [hdx]
  nlinarith only [hmul]

end ParamJet

section VecParamJet

variable {P : Type*} [TopologicalSpace P] {t : P → ℝ} {p : P}

private def VecParamJet (t : P → ℝ) (f : P → Vec3) (j : P → VecJet) (p : P) : Prop :=
  ParamJet t (fun x => (f x).x) (fun x => (j x).x) p ∧
    ParamJet t (fun x => (f x).y) (fun x => (j x).y) p ∧
    ParamJet t (fun x => (f x).z) (fun x => (j x).z) p

private theorem VecParamJet.sub {f g : P → Vec3} {a b : P → VecJet}
    (ha : VecParamJet t f a p) (hb : VecParamJet t g b p) :
    VecParamJet t (fun x => f x - g x) (fun x => (a x).sub (b x)) p :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.sub hb.2.2⟩

private theorem VecParamJet.cross {f g : P → Vec3} {a b : P → VecJet}
    (ha : VecParamJet t f a p) (hb : VecParamJet t g b p) (ht : ContinuousAt t p) (ht₀ : t p = 0) :
    VecParamJet t (fun x => (f x).cross (g x)) (fun x => (a x).cross (b x)) p :=
  ⟨(ha.2.1.mul hb.2.2 ht ht₀).sub (ha.2.2.mul hb.2.1 ht ht₀),
    (ha.2.2.mul hb.1 ht ht₀).sub (ha.1.mul hb.2.2 ht ht₀),
    (ha.1.mul hb.2.1 ht ht₀).sub (ha.2.1.mul hb.1 ht ht₀)⟩

private theorem VecParamJet.normSq {f : P → Vec3} {a : P → VecJet}
    (ha : VecParamJet t f a p) (ht : ContinuousAt t p) (ht₀ : t p = 0) :
    ParamJet t (fun x => (f x).normSq) (fun x => (a x).normSq) p := by
  simpa only [Vec3.normSq, VecJet.normSq, pow_two] using
    ((ha.1.mul ha.1 ht ht₀).add (ha.2.1.mul ha.2.1 ht ht₀)).add (ha.2.2.mul ha.2.2 ht ht₀)

private theorem paramDet {f g h : P → Vec3} {a b c : P → VecJet}
    (ha : VecParamJet t f a p) (hb : VecParamJet t g b p) (hc : VecParamJet t h c p)
    (ht : ContinuousAt t p) (ht₀ : t p = 0) :
    ParamJet t (fun x => det3 (f x) (g x) (h x)) (fun x => detJet (a x) (b x) (c x)) p :=
  ((ha.1.mul ((hb.2.1.mul hc.2.2 ht ht₀).sub (hb.2.2.mul hc.2.1 ht ht₀)) ht ht₀).sub
    (ha.2.1.mul ((hb.1.mul hc.2.2 ht ht₀).sub (hb.2.2.mul hc.1 ht ht₀)) ht ht₀)).add
      (ha.2.2.mul ((hb.1.mul hc.2.1 ht ht₀).sub (hb.2.1.mul hc.1 ht ht₀)) ht ht₀)

private theorem paramFace {f g h : P → Vec3} {a b c : P → VecJet}
    (ha : VecParamJet t f a p) (hb : VecParamJet t g b p) (hc : VecParamJet t h c p)
    (ht : ContinuousAt t p) (ht₀ : t p = 0) (hpos : 0 < (faceSqJet (a p) (b p) (c p)).constant) :
    ParamJet t (fun x => faceDoubleArea (f x) (g x) (h x))
      (fun x => faceJet (a x) (b x) (c x)) p :=
  (((hb.sub ha).cross (hc.sub ha) ht ht₀).normSq ht ht₀).sqrt ht ht₀ hpos

private theorem paramTet {f g h i : P → Vec3} {a b c d : P → VecJet}
    (ha : VecParamJet t f a p) (hb : VecParamJet t g b p) (hc : VecParamJet t h c p)
    (hd : VecParamJet t i d p) (ht : ContinuousAt t p) (ht₀ : t p = 0)
    (h₁ : 0 < (faceSqJet (a p) (b p) (c p)).constant) (h₂ : 0 < (faceSqJet (a p) (b p) (d p)).constant)
    (h₃ : 0 < (faceSqJet (a p) (c p) (d p)).constant) (h₄ : 0 < (faceSqJet (b p) (c p) (d p)).constant) :
    ParamJet t (fun x => tetScore (f x) (g x) (h x) (i x))
      (fun x => tetJet (a x) (b x) (c x) (d x)) p := by
  have hv := paramDet (hb.sub ha) (hc.sub ha) (hd.sub ha) ht ht₀
  have hn := (((paramFace ha hb hc ht ht₀ h₁).add (paramFace ha hb hd ht ht₀ h₂)).add
    (paramFace ha hc hd ht ht₀ h₃)).add (paramFace hb hc hd ht ht₀ h₄)
  have hp : 0 < (areaJet (a p) (b p) (c p) (d p)).constant := by
    change 0 < Real.sqrt (faceSqJet (a p) (b p) (c p)).constant +
      Real.sqrt (faceSqJet (a p) (b p) (d p)).constant +
      Real.sqrt (faceSqJet (a p) (c p) (d p)).constant +
      Real.sqrt (faceSqJet (b p) (c p) (d p)).constant
    positivity
  let N := areaJet (a p) (b p) (c p) (d p)
  have hne : ((N.mul N).mul N).constant ≠ 0 := by
    change N.constant * N.constant * N.constant ≠ 0
    exact mul_ne_zero (mul_ne_zero hp.ne' hp.ne') hp.ne'
  have hproduct := (hv.mul hv ht ht₀).mul
    (((hn.mul hn ht ht₀).mul hn ht ht₀).inv ht ht₀ hne) ht ht₀
  simpa only [tetJet, areaJet, tetScore, tetDoubleArea, tetDet, pow_succ, pow_zero, one_mul,
    div_eq_mul_inv] using hproduct

private theorem paramSum {ι : Type} (s : Finset ι) {f : ι → P → ℝ} {a : ι → P → Jet}
    (ha : ∀ i ∈ s, ParamJet t (f i) (a i) p) :
    ParamJet t (fun x => ∑ i ∈ s, f i x) (fun x => sumJet s (fun i => a i x)) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sumJet, Finset.sum_empty]
    refine ⟨⟨continuousAt_const, continuousAt_const, continuousAt_const⟩,
      fun _ => 0, continuousAt_const, rfl, Eventually.of_forall ?_⟩
    simp [Jet.eval]
  | @insert i s hi ih =>
    have hhead := ha i (Finset.mem_insert_self i s)
    have htail := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, sumJet, Jet.add] using hhead.add htail

set_option maxHeartbeats 2000000 in
-- The chart expands the radial factor and each of its three Cartesian coordinates.
private theorem paramChart (e : Vec3) (h : P → Vec3) (ht : ContinuousAt t p) (ht₀ : t p = 0)
    (hx : ContinuousAt (fun x => (h x).x) p)
    (hy : ContinuousAt (fun x => (h x).y) p)
    (hz : ContinuousAt (fun x => (h x).z) p) :
    VecParamJet t (fun x => sphereChart e (h x) (t x)) (fun x => chartJet e (h x)) p := by
  have hnorm : ContinuousAt (fun x => (h x).normSq) p :=
    ((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)
  let radJet (x : P) : Jet := ⟨1, 0, -(h x).normSq⟩
  have hradJ : JetContinuous radJet p :=
    ⟨continuousAt_const, continuousAt_const, hnorm.neg⟩
  have hrad : ParamJet t (fun x => 1 - t x ^ 2 * (h x).normSq)
      radJet p :=
    (ParamJet.of_eval (t := t) hradJ).congr
      (Eventually.of_forall fun x => by simp only [radJet, Jet.eval]; ring)
  have hroot := hrad.sqrt ht ht₀ (by norm_num [radJet])
  have hcoord (a : ℝ) (b : P → ℝ) (hb : ContinuousAt b p) :
      ParamJet t (fun x => a * Real.sqrt (1 - t x ^ 2 * (h x).normSq) + t x * b x)
        (fun x => ⟨a, b x, -(h x).normSq * a / 2⟩) p := by
    have ha : ParamJet t (fun _ => a) (fun _ => ⟨a, 0, 0⟩) p :=
      (ParamJet.of_eval (a := fun _ => ⟨a, 0, 0⟩) (t := t) (p := p)
        ⟨continuousAt_const, continuousAt_const, continuousAt_const⟩).congr
        (Eventually.of_forall fun x => by simp [Jet.eval])
    have hb' : ParamJet t (fun x => t x * b x) (fun x => ⟨0, b x, 0⟩) p :=
      (ParamJet.of_eval (a := fun x => ⟨0, b x, 0⟩) (t := t) (p := p)
        ⟨continuousAt_const, hb, continuousAt_const⟩).congr
        (Eventually.of_forall fun x => by simp [Jet.eval, mul_comm])
    convert (ha.mul hroot ht ht₀).add hb' using 1
    funext x
    simp [Jet.mul, Jet.add, Jet.sqrt, radJet]
    ring
  exact ⟨hcoord e.x (fun x => (h x).x) hx,
    hcoord e.y (fun x => (h x).y) hy, hcoord e.z (fun x => (h x).z) hz⟩

end VecParamJet

/-- The midpoint and axis coordinates used by the spherical chart. -/
abbrev TangentParameters := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)

/-- A transverse slice fixing the first chord's second and third coordinates and the
second chord's third coordinate. The unused diagonal entries are set to zero. -/
def TriangularSlice (v : TangentParameters) : Prop :=
  (∀ i, v.1 i i = 0) ∧ (∀ i, v.2 i i = 0) ∧
    v.2 0 1 = 0 ∧ v.2 0 2 = 0 ∧ v.2 1 2 = 0

noncomputable def scoreAlong (t : ℝ) (v : TangentParameters) : ℝ :=
  sixScore (fun i => sphereChart (octahedron i) (tangentModes v.1 v.2 i) t)

private theorem jetFace_pos (h : Fin 6 → Vec3) {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    0 < (faceSqJet (chartJet (octahedron i) (h i)) (chartJet (octahedron j) (h j))
      (chartJet (octahedron k) (h k))).constant := by
  simp only [faceSqJet, VecJet.normSq, VecJet.cross, VecJet.sub, chartJet,
    Jet.mul, Jet.add, Jet.sub]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hjk <;>
    norm_num [octahedron, e₁, ne₁, e₂, ne₂, e₃, ne₃]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The parameters of the fifteen expansions pass through a finite sum.
private theorem paramScore (v : TangentParameters) :
    ParamJet Prod.fst (fun x : ℝ × TangentParameters => scoreAlong x.1 x.2)
      (fun x => chartScoreJet (tangentModes x.2.1 x.2.2)) (0, v) := by
  let h (x : ℝ × TangentParameters) := tangentModes x.2.1 x.2.2
  have ht : ContinuousAt (Prod.fst : ℝ × TangentParameters → ℝ) (0, v) :=
    continuous_fst.continuousAt
  have hj (i : Fin 6) : VecParamJet Prod.fst (fun x => sphereChart (octahedron i) (h x i) x.1)
      (fun x => chartJet (octahedron i) (h x i)) (0, v) := by
    apply paramChart _ _ ht rfl
    all_goals fin_cases i <;> norm_num [h, tangentModes] <;> fun_prop
  unfold scoreAlong sixScore chartScoreJet
  refine paramSum fourLabels ?_
  intro q hq
  obtain ⟨h01, h12, h23⟩ := (mem_fourLabels q).1 hq
  exact paramTet (hj _) (hj _) (hj _) (hj _) ht rfl
    (jetFace_pos (h (0, v)) h01 h12) (jetFace_pos (h (0, v)) h01 (h12.trans h23))
    (jetFace_pos (h (0, v)) (h01.trans h12) h23) (jetFace_pos (h (0, v)) h12 h23)

private theorem slice_rotation_eq_zero {v : TangentParameters} (hs : TriangularSlice v)
    (hr : RotationDirection v.1 v.2) : v = 0 := by
  obtain ⟨hm, ha, h01, h02, h12⟩ := hs
  obtain ⟨hm', ha'⟩ := hr
  apply Prod.ext
  · funext i j
    by_cases hij : i = j
    · subst j
      exact hm i
    · exact hm' i j hij
  · have h10 : v.2 1 0 = 0 := by rw [ha' 1 0 (by decide), h01, neg_zero]
    have h20 : v.2 2 0 = 0 := by rw [ha' 2 0 (by decide), h02, neg_zero]
    have h21 : v.2 2 1 = 0 := by rw [ha' 2 1 (by decide), h12, neg_zero]
    funext i j
    by_cases hij : i = j
    · subst j
      exact ha i
    · fin_cases i <;> fin_cases j <;> norm_num at hij <;>
        first | exact h01 | exact h02 | exact h12 | exact h10 | exact h20 | exact h21

private theorem isClosed_slice : IsClosed {v : TangentParameters | TriangularSlice v} := by
  simp only [TriangularSlice, Set.ofPred_and, Set.ofPred_forall]
  repeat' apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  all_goals exact isClosed_eq (by fun_prop) continuous_const

private theorem chart_constant (v : TangentParameters) :
    (chartScoreJet (tangentModes v.1 v.2)).constant = sixScore octahedron := by
  rw [← (hasChartScoreJet (tangentModes v.1 v.2)).value]
  congr 1
  funext i
  exact sphereChart_zero _ _

attribute [local irreducible] chartScoreJet sixScore

private theorem chart_joint_strict (v : TangentParameters) (hn : ¬RotationDirection v.1 v.2) :
    ∀ᶠ x : ℝ × TangentParameters in 𝓝 (0, v), x.1 ≠ 0 → scoreAlong x.1 x.2 < sixScore octahedron := by
  let J (x : ℝ × TangentParameters) := chartScoreJet (tangentModes x.2.1 x.2.2)
  have hjet := paramScore v
  obtain ⟨r, hr, hr₀, he⟩ := hjet.remainder
  have hs := chart_quadratic_sign v.1 v.2
  have hq : (J (0, v)).quadratic < 0 := lt_of_le_of_ne hs.1 (fun h => hn (hs.2.mp h))
  have hg : ContinuousAt (fun x => (J x).quadratic + r x) (0, v) := hjet.jcont.q.add hr
  have hp : ∀ᶠ x : ℝ × TangentParameters in 𝓝 (0, v), (J x).quadratic + r x < 0 :=
    hg.eventually_lt continuousAt_const (by simpa only [hr₀, add_zero] using hq)
  filter_upwards [he, hp] with x hx hx'
  intro hnonzero
  have hprod := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hnonzero) hx'
  change scoreAlong x.1 x.2 = (J x).eval x.1 + x.1 ^ 2 * r x at hx
  rw [hx]
  have hconst : (J x).constant = sixScore octahedron := chart_constant x.2
  have hlin : (J x).linear = 0 := chart_linear x.2.1 x.2.2
  simp only [Jet.eval, hconst, hlin, zero_mul, add_zero]
  nlinarith only [hprod]

/-- One neighborhood of zero works for all unit directions in the transverse slice. -/
theorem uniform_slice_decrease :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : TangentParameters, ‖v‖ = 1 →
      TriangularSlice v → t ≠ 0 → scoreAlong t v < sixScore octahedron := by
  let K : Set TangentParameters := Metric.sphere 0 1 ∩ {v | TriangularSlice v}
  have hc : IsCompact K := (isCompact_sphere 0 1).inter_right isClosed_slice
  have h := hc.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun t v => t ≠ 0 → scoreAlong t v < sixScore octahedron)
    (fun v hv => chart_joint_strict v (fun hr => by
      have heq := slice_rotation_eq_zero hv.2 hr
      have hnorm := mem_sphere_zero_iff_norm.mp hv.1
      rw [heq, norm_zero] at hnorm
      norm_num at hnorm))
  exact h.mono fun t ht v hnorm hslice => ht v ⟨mem_sphere_zero_iff_norm.mpr hnorm, hslice⟩

private def scaleVec (r : ℝ) (h : Vec3) : Vec3 := ⟨r * h.x, r * h.y, r * h.z⟩

private theorem sphereChart_scale (e h : Vec3) (r : ℝ) :
    sphereChart e h r = sphereChart e (scaleVec r h) 1 := by
  have hnorm : (scaleVec r h).normSq = r ^ 2 * h.normSq := by
    simp only [scaleVec, Vec3.normSq]
    ring
  simp only [sphereChart, hnorm, one_pow, one_mul]
  rfl

private theorem modes_scale (v : TangentParameters) (r : ℝ) (i : Fin 6) :
    tangentModes (r • v).1 (r • v).2 i = scaleVec r (tangentModes v.1 v.2 i) := by
  fin_cases i <;> simp [tangentModes, scaleVec, smul_eq_mul, mul_add, mul_sub]

private theorem score_scale (v : TangentParameters) (r : ℝ) :
    scoreAlong r v = scoreAlong 1 (r • v) := by
  unfold scoreAlong
  congr 1
  funext i
  rw [modes_scale]
  exact sphereChart_scale _ _ _

private theorem slice_scale {v : TangentParameters} (hs : TriangularSlice v) (r : ℝ) :
    TriangularSlice (r • v) := by
  obtain ⟨hm, ha, h01, h02, h12⟩ := hs
  exact ⟨fun i => by simp [hm i], fun i => by simp [ha i], by simp [h01], by simp [h02],
    by simp [h12]⟩

private theorem scoreAlong_zero : scoreAlong 1 0 = sixScore octahedron := by
  have he := score_scale (0 : TangentParameters) 0
  rw [zero_smul] at he
  rw [← he]
  unfold scoreAlong
  congr 1
  funext i
  exact sphereChart_zero _ _

/-- The score is strictly below the octahedral value at every sufficiently small
nonzero displacement in the transverse slice. -/
theorem chart_slice_local :
    ∀ᶠ v : TangentParameters in 𝓝 0, TriangularSlice v →
      scoreAlong 1 v ≤ sixScore octahedron ∧
      (scoreAlong 1 v = sixScore octahedron → v = 0) := by
  have hNorm : Tendsto (fun v : TangentParameters => ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : TangentParameters))).tendsto
  filter_upwards [hNorm.eventually uniform_slice_decrease] with v hv
  intro hs
  by_cases hv₀ : v = 0
  · subst v
    simp [scoreAlong_zero]
  · let u : TangentParameters := ‖v‖⁻¹ • v
    have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    have hunit : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hr]
    have hs' : TriangularSlice u := slice_scale hs _
    have hre : ‖v‖ • u = v := by
      simp [u, smul_smul, mul_inv_cancel₀ hr]
    have hlt := hv u hunit hs' hr
    rw [score_scale, hre] at hlt
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

end BaoFour.Local
