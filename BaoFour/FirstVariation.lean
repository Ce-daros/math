import BaoFour.LocalJet
import BaoFour.FaceSeparation

/-! The first derivative in any tangent direction vanishes at a maximizing
configuration. The derivative expression uses the actual geometric score. -/

namespace BaoFour

open Filter Topology
open Local

namespace Local

/-- The linear coefficient of a quadratic expansion is the derivative. -/
theorem HasJet.hasDerivAt {f : ℝ → ℝ} {a : Jet} (h : HasJet f a) :
    HasDerivAt f a.linear 0 := by
  have hzero := h.value
  obtain ⟨r, hr, _, hnear⟩ := h
  let g (t : ℝ) := a.linear + t * (a.quadratic + r t)
  have hg : ContinuousAt g 0 := by
    dsimp [g]
    fun_prop
  have hlim : Tendsto g (𝓝 0) (𝓝 a.linear) := by
    simpa [g] using hg.tendsto
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hnear.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)),
    self_mem_nhdsWithin] with t ht ht0
  have hne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  change g t = t⁻¹ • (f (0 + t) - f 0)
  rw [zero_add, ht, hzero, smul_eq_mul]
  simp only [g, Jet.eval]
  field_simp [hne]
  ring

/-- A local maximum has a nonpositive second-order coefficient. -/
theorem HasJet.quadratic_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : Jet}
    (h : HasJet f a) (hmax : IsLocalMax f 0) : a.quadratic ≤ 0 := by
  by_contra! hp
  have hlin := hmax.hasDerivAt_eq_zero h.hasDerivAt
  have hval := h.value
  obtain ⟨r, hr, hr0, hnear⟩ := h
  have hrem : ∀ᶠ t in 𝓝 (0 : ℝ), -a.quadratic / 2 < r t :=
    continuousAt_const.eventually_lt hr (by rw [hr0]; linarith only [hp])
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hmax
  have hFalse : ∀ᶠ _t in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hrem.filter_mono nhdsWithin_le_nhds,
      hlocal.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htrem htmax ht0
    have hne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
    have hpos := mul_pos (sq_pos_of_ne_zero hne)
      (show 0 < a.quadratic + r t by linarith only [hp, htrem])
    simp only [Jet.eval, hlin, zero_mul, add_zero] at ht
    rw [hval] at htmax
    nlinarith only [ht, htmax, hpos]
  obtain ⟨_, hFalse⟩ := hFalse.exists
  exact hFalse

end Local

/-- The jet of the score along the spherical coordinate curve at an arbitrary base. -/
noncomputable def sphereVariationJet (x h : Fin 6 → Vec3) : Local.Jet :=
  let v := fun i => Local.chartJet (x i) (h i)
  Local.sumJet fourLabels (fun t => Local.tetJet (v t.1) (v t.2.1) (v t.2.2.1) (v t.2.2.2))

private lemma faceSqJet_const_pos {u v w du dv dw : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    0 < (faceSqJet (chartJet u du) (chartJet v dv) (chartJet w dw)).constant := by
  have hdist (a b : Vec3) (hne : a ≠ b) : 0 < sqDist a b :=
    lt_of_le_of_ne (normSq_nonneg _) (Ne.symm ((sqDist_eq_zero_iff a b).not.mpr hne))
  have hid : (faceSqJet (chartJet u du) (chartJet v dv) (chartJet w dw)).constant =
      (((v - u).cross (w - u)).normSq) := by
    simp only [faceSqJet, VecJet.normSq, VecJet.cross, VecJet.sub, chartJet,
      Vec3.normSq, Vec3.cross, sub_x, sub_y, sub_z, Jet.mul, Jet.add, Jet.sub, pow_two]
  have hN : faceDoubleArea u v w ^ 2 = (((v - u).cross (w - u)).normSq) :=
    Real.sq_sqrt (normSq_nonneg _)
  rw [hid, ← hN, faceDoubleArea_sq_eq_det_add_edges hu hv hw]
  have h1 := hdist u v huv
  have h2 := hdist u w huw
  have h3 := hdist v w hvw
  positivity

/-- The jet formula applies wherever the unit sphere vertices are distinct. -/
theorem hasSphereVariationJet {x h : Fin 6 → Vec3} (hu : ∀ i, (x i).normSq = 1)
    (hinj : Function.Injective x) :
    Local.HasJet (fun t => sixScore (fun i => Local.sphereChart (x i) (h i) t))
      (sphereVariationJet x h) := by
  apply hasSumJet
  intro t ht
  obtain ⟨h01, h12, h23⟩ := (mem_fourLabels t).1 ht
  have hp (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
      0 < (faceSqJet (chartJet (x i) (h i)) (chartJet (x j) (h j))
        (chartJet (x k) (h k))).constant :=
    faceSqJet_const_pos (hu i) (hu j) (hu k) (fun h => hij.ne (hinj h))
      (fun h => (hij.trans hjk).ne (hinj h)) (fun h => hjk.ne (hinj h))
  exact hasTetJet (hasChartJet ..) (hasChartJet ..) (hasChartJet ..) (hasChartJet ..)
    (hp _ _ _ h01 h12) (hp _ _ _ h01 (h12.trans h23))
    (hp _ _ _ (h01.trans h12) h23) (hp _ _ _ h12 h23)

set_option maxRecDepth 2048 in
-- The sphericity formulas expand through a finite set of tetrahedra.
/-- A spherical tangent curve through a maximizing configuration has a local maximum at zero. -/
theorem globalMeanMax_isLocalMax_tangentCurve {x : Fin 6 → Vec3} (hu : ∀ i, (x i).normSq = 1)
    (hx : ∀ y : Fin 6 → Vec3, (∀ i, (y i).normSq = 1) →
      meanSphericity y ≤ meanSphericity x)
    (h : Fin 6 → Vec3) (ht : ∀ i, (x i).dot (h i) = 0) :
    IsLocalMax (fun t => sixScore (fun i => sphereChart (x i) (h i) t)) 0 := by
  let f (t : ℝ) := sixScore (fun i => sphereChart (x i) (h i) t)
  have hf0 : f 0 = sixScore x := by
    have hzero : (fun i => sphereChart (x i) (h i) 0) = x := funext fun i => sphereChart_zero _ _
    exact congrArg sixScore hzero
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin 6, 0 ≤ 1 - t ^ 2 * (h i).normSq := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun t : ℝ => 1 - t ^ 2 * (h i).normSq) 0 := by fun_prop
    exact (continuousAt_const.eventually_lt hc (by simp)).mono fun _ hh => hh.le
  change ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0
  rw [hf0]
  filter_upwards [hnear] with t ht'
  have hb := hx (fun i => sphereChart (x i) (h i) t)
    (fun i => sphereChart_unit (hu i) (ht i) (ht' i))
  rw [meanSphericity, meanSphericity] at hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 8 * Real.pi / 15)).mp hb

set_option maxRecDepth 2048 in
-- The derivative elaborates through the score on the finite collection of tetrahedra.
/-- A maximizing unit configuration is stationary in every spherical tangent direction. -/
theorem globalMeanMax_tangentVariation_zero {x : Fin 6 → Vec3} (hu : ∀ i, (x i).normSq = 1)
    (hx : ∀ y : Fin 6 → Vec3, (∀ i, (y i).normSq = 1) →
      meanSphericity y ≤ meanSphericity x)
    (h : Fin 6 → Vec3) (ht : ∀ i, (x i).dot (h i) = 0) :
    (sphereVariationJet x h).linear = 0 := by
  have hd := (hasSphereVariationJet (h := h) hu (injective_of_global_meanMax hx)).hasDerivAt
  exact (globalMeanMax_isLocalMax_tangentCurve hu hx h ht).hasDerivAt_eq_zero hd

end BaoFour
