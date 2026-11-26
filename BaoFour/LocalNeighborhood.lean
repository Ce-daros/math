import BaoFour.LocalFrame
import BaoFour.LocalUniform
import BaoFour.NearVolume

/-! The transverse chart yields a neighborhood of the entire octahedral locus. -/

namespace BaoFour.Local

open Filter Topology

private def pairData (x : Fin 6 → Vec3) (f : ℝ → ℝ → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, f (x 0).y (x 1).y, f (x 0).z (x 1).z],
    ![f (x 2).x (x 3).x, 0, f (x 2).z (x 3).z],
    ![f (x 4).x (x 5).x, f (x 4).y (x 5).y, 0]]

private noncomputable def parameters (x : Fin 6 → Vec3) : TangentParameters :=
  ⟨pairData x (fun a b => (a + b) / 2), pairData x (fun a b => (a - b) / 2)⟩

private theorem parameters_base : parameters octahedron = 0 := by
  apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [parameters, pairData, octahedron, e₁, ne₁, e₂, ne₂, e₃, ne₃]

private theorem parameters_continuousAt {P : Type*} [TopologicalSpace P]
    {x : P → Fin 6 → Vec3} {p : P}
    (hc : ∀ i, CoordinatesContinuousAt (fun q => x q i) p) :
    ContinuousAt (fun q => parameters (x q)) p := by
  have hdata (f : ℝ → ℝ → ℝ)
      (hf : ∀ (u v : P → ℝ), ContinuousAt u p → ContinuousAt v p →
        ContinuousAt (fun q => f (u q) (v q)) p) :
      ContinuousAt (fun q => pairData (x q) f) p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hx (i : Fin 6) := (hc i).x
    have hy (i : Fin 6) := (hc i).y
    have hz (i : Fin 6) := (hc i).z
    fin_cases i <;> fin_cases j <;> norm_num [pairData] <;>
      first
      | exact continuousAt_const
      | apply hf
        all_goals first | exact hx _ | exact hy _ | exact hz _
  exact ContinuousAt.prodMk (hdata _ (fun _ _ hu hv => (hu.add hv).div_const 2))
    (hdata _ (fun _ _ hu hv => (hu.sub hv).div_const 2))

private theorem parameters_in_slice (x : Fin 6 → Vec3)
    (hg : (x 0).y = (x 1).y ∧ (x 0).z = (x 1).z ∧ (x 2).z = (x 3).z) :
    TriangularSlice (parameters x) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [parameters, pairData]
  · fin_cases i <;> norm_num [parameters, pairData]
  all_goals norm_num [parameters, pairData, hg.1, hg.2.1, hg.2.2]

private def signedRadialPositive (x : Fin 6 → Vec3) : Prop :=
  0 < (x 0).x ∧ (x 1).x < 0 ∧ 0 < (x 2).y ∧ (x 3).y < 0 ∧ 0 < (x 4).z ∧ (x 5).z < 0

private theorem signedRadial_near {P : Type*} [TopologicalSpace P]
    {x : P → Fin 6 → Vec3} {p : P}
    (hc : ∀ i, CoordinatesContinuousAt (fun q => x q i) p) (h₀ : x p = octahedron) :
    ∀ᶠ q in 𝓝 p, signedRadialPositive (x q) := by
  have h0 : 0 < (x p 0).x := by rw [h₀]; norm_num [octahedron, e₁]
  have h1 : (x p 1).x < 0 := by rw [h₀]; norm_num [octahedron, ne₁]
  have h2 : 0 < (x p 2).y := by rw [h₀]; norm_num [octahedron, e₂]
  have h3 : (x p 3).y < 0 := by rw [h₀]; norm_num [octahedron, ne₂]
  have h4 : 0 < (x p 4).z := by rw [h₀]; norm_num [octahedron, e₃]
  have h5 : (x p 5).z < 0 := by rw [h₀]; norm_num [octahedron, ne₃]
  exact (continuousAt_const.eventually_lt (hc 0).x h0).and
    (((hc 1).x.eventually_lt continuousAt_const h1).and
      ((continuousAt_const.eventually_lt (hc 2).y h2).and
        (((hc 3).y.eventually_lt continuousAt_const h3).and
          ((continuousAt_const.eventually_lt (hc 4).z h4).and
            ((hc 5).z.eventually_lt continuousAt_const h5)))))

private def tangentProjection (x : Fin 6 → Vec3) : Fin 6 → Vec3 :=
  ![⟨0, (x 0).y, (x 0).z⟩, ⟨0, (x 1).y, (x 1).z⟩,
    ⟨(x 2).x, 0, (x 2).z⟩, ⟨(x 3).x, 0, (x 3).z⟩,
    ⟨(x 4).x, (x 4).y, 0⟩, ⟨(x 5).x, (x 5).y, 0⟩]

private theorem tangentModes_parameters (x : Fin 6 → Vec3) :
    tangentModes (parameters x).1 (parameters x).2 = tangentProjection x := by
  funext i
  fin_cases i <;> norm_num [parameters, pairData, tangentProjection, tangentModes] <;>
    constructor <;> ring

private theorem sphere_recover {r u v : ℝ} (h : 0 ≤ r) (hu : r ^ 2 + u ^ 2 + v ^ 2 = 1) :
    Real.sqrt (1 - (u ^ 2 + v ^ 2)) = r := by
  rw [show 1 - (u ^ 2 + v ^ 2) = r ^ 2 by linarith only [hu], Real.sqrt_sq h]

private theorem vec_eta (x : Vec3) : (⟨x.x, x.y, x.z⟩ : Vec3) = x := by
  cases x
  rfl

private theorem chart_recovers (x : Fin 6 → Vec3) (hunit : ∀ i, (x i).normSq = 1)
    (hr : signedRadialPositive x) :
    (fun i => sphereChart (octahedron i)
      (tangentModes (parameters x).1 (parameters x).2 i) 1) = x := by
  rw [tangentModes_parameters]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
  have h0' : Real.sqrt (1 - ((x 0).y ^ 2 + (x 0).z ^ 2)) = (x 0).x :=
    sphere_recover h0.le (hunit 0)
  have h1' : Real.sqrt (1 - ((x 1).y ^ 2 + (x 1).z ^ 2)) = -(x 1).x := by
    apply sphere_recover (by linarith only [h1])
    simpa [Vec3.normSq] using hunit 1
  have h2' : Real.sqrt (1 - ((x 2).x ^ 2 + (x 2).z ^ 2)) = (x 2).y := by
    apply sphere_recover h2.le
    simpa [Vec3.normSq, add_comm, add_left_comm, add_assoc] using hunit 2
  have h3' : Real.sqrt (1 - ((x 3).x ^ 2 + (x 3).z ^ 2)) = -(x 3).y := by
    apply sphere_recover (by linarith only [h3])
    simpa [Vec3.normSq, add_comm, add_left_comm, add_assoc] using hunit 3
  have h4' : Real.sqrt (1 - ((x 4).x ^ 2 + (x 4).y ^ 2)) = (x 4).z := by
    apply sphere_recover h4.le
    simpa [Vec3.normSq, add_comm, add_left_comm, add_assoc] using hunit 4
  have h5' : Real.sqrt (1 - ((x 5).x ^ 2 + (x 5).y ^ 2)) = -(x 5).z := by
    apply sphere_recover (by linarith only [h5])
    simpa [Vec3.normSq, add_comm, add_left_comm, add_assoc] using hunit 5
  funext i
  fin_cases i <;> norm_num [sphereChart, tangentProjection, octahedron, Vec3.normSq,
    e₁, ne₁, e₂, ne₂, e₃, ne₃, h0', h1', h2', h3', h4', h5', vec_eta]

private theorem zero_parameters_recover :
    (fun i => sphereChart (octahedron i) (tangentModes (0 : TangentParameters).1
      (0 : TangentParameters).2 i) 1) = octahedron := by
  funext i
  fin_cases i <;> norm_num [sphereChart, tangentModes, octahedron, Vec3.normSq,
    e₁, ne₁, e₂, ne₂, e₃, ne₃]

private theorem near_standard_octahedron {P : Type*} [TopologicalSpace P]
    {x : P → Fin 6 → Vec3} {p : P}
    (hc : ∀ i, CoordinatesContinuousAt (fun q => x q i) p) (h₀ : x p = octahedron)
    (hu : ∀ q i, (x q i).normSq = 1) :
    ∀ᶠ q in 𝓝 p, sixScore (x q) ≤ sixScore octahedron ∧
      (sixScore (x q) = sixScore octahedron →
        configurationGram (x q) = configurationGram octahedron) := by
  let y (q : P) := inFrame (chordFrame (x q)) ∘ x q
  obtain ⟨hframe, hnear⟩ := chordFrame_continuity hc h₀
  have hy (i : Fin 6) : CoordinatesContinuousAt (fun q => y q i) p :=
    CoordinatesContinuousAt.inFrame hframe (hc i)
  have hy₀ : y p = octahedron := by
    unfold y
    rw [h₀, chordFrame_atOctahedron]
    funext i
    exact standardFrame_identity _
  have hparams : Tendsto (fun q => parameters (y q)) (𝓝 p) (𝓝 0) := by
    have ht := (parameters_continuousAt hy).tendsto
    rw [show parameters (y p) = 0 by rw [hy₀, parameters_base]] at ht
    exact ht
  filter_upwards [hnear, signedRadial_near hy hy₀, hparams.eventually chart_slice_local]
    with q hf hsign hl
  have hb := chordFrame_orthonormal hf.1 hf.2
  have hny (i : Fin 6) : (y q i).normSq = 1 := (inFrame_normSq hb _).trans (hu q i)
  have hchart := chart_recovers (y q) hny hsign
  have heq : scoreAlong 1 (parameters (y q)) = sixScore (x q) :=
    (congrArg sixScore hchart).trans (inFrame_sixScore hb _ (hu q))
  obtain ⟨hle, ht⟩ := hl (parameters_in_slice _ (chordFrame_gauge hf.1 hf.2))
  rw [heq] at hle ht
  refine ⟨hle, fun hs => ?_⟩
  have hz := ht hs
  have hyOct : y q = octahedron := by
    rw [hz, zero_parameters_recover] at hchart
    exact hchart.symm
  exact (inFrame_gram hb _).symm.trans (congrArg configurationGram hyOct)

private theorem sphereCoordinates_continuousAt (x : Fin 6 → UnitSpherePoint) (i : Fin 6) :
    CoordinatesContinuousAt (fun q : Fin 6 → UnitSpherePoint => sphereVec (q i)) x :=
  ⟨((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
      (continuous_subtype_val.comp (continuous_apply i))).continuousAt,
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp
      (continuous_subtype_val.comp (continuous_apply i))).continuousAt,
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (continuous_subtype_val.comp (continuous_apply i))).continuousAt⟩

attribute [local irreducible] sixScore

private theorem near_any_octahedron (p : Fin 6 → UnitSpherePoint)
    (hp : IsOctahedron (sphereVec ∘ p)) :
    ∀ᶠ q in 𝓝 p, meanSphericity (sphereVec ∘ q) ≤ meanSphericity octahedron ∧
      (meanSphericity (sphereVec ∘ q) = meanSphericity octahedron →
        IsOctahedron (sphereVec ∘ q)) := by
  obtain ⟨u, v, w, σ, hu, hv, hw, huv, huw, hvw, hσ⟩ := hp
  let b : Fin 3 → Vec3 := ![u, v, w]
  have hb : orthonormalRows b := orthonormalRows_of_three hu hv hw huv huw hvw
  let x (q : Fin 6 → UnitSpherePoint) := inFrame b ∘ (sphereVec ∘ q ∘ σ)
  have hx₀ : x p = octahedron := by
    calc
      x p = fun i => inFrame b ((![u,-u,v,-v,w,-w] : Fin 6 → Vec3) i) := by
        funext i
        exact congrArg (inFrame b) (hσ i)
      _ = octahedron := orthonormalRows_coordinates hb
  have hx (i : Fin 6) : CoordinatesContinuousAt (fun q => x q i) p :=
    CoordinatesContinuousAt.inFrame (fun j => CoordinatesContinuousAt.const (b j))
      (sphereCoordinates_continuousAt p (σ i))
  have hunit (q : Fin 6 → UnitSpherePoint) (i : Fin 6) : (x q i).normSq = 1 :=
    (inFrame_normSq hb _).trans (sphereVec_normSq (q (σ i)))
  filter_upwards [near_standard_octahedron hx hx₀ hunit] with q hq
  have hsc : sixScore (x q) = sixScore (sphereVec ∘ q) :=
    (inFrame_sixScore hb _ (fun i => sphereVec_normSq (q (σ i)))).trans
      (sixScore_perm (sphereVec ∘ q) σ)
  have hk : 0 < 8 * Real.pi / 15 := by positivity
  change (8 * Real.pi / 15) * sixScore (sphereVec ∘ q) ≤ (8 * Real.pi / 15) * sixScore octahedron ∧ _
  refine ⟨mul_le_mul_of_nonneg_left (hsc.ge.trans hq.1) hk.le, ?_⟩
  intro hEq
  have he : sixScore (sphereVec ∘ q) = sixScore octahedron := mul_left_cancel₀ hk.ne' hEq
  apply (isOctahedron_iff_octahedralGram _ (fun i => sphereVec_normSq (q i))).2
  refine ⟨σ, ?_⟩
  exact (inFrame_gram hb _).symm.trans (hq.2 (hsc.trans he))

private def sharpConfigurations : Set (Fin 6 → UnitSpherePoint) :=
  {q | meanSphericity (sphereVec ∘ q) ≤ meanSphericity octahedron ∧
    (meanSphericity (sphereVec ∘ q) = meanSphericity octahedron → IsOctahedron (sphereVec ∘ q))}

/-- An open neighborhood of the octahedral locus where the conjectured
upper bound and the implication from equality hold. -/
theorem octahedral_neighborhood :
    ∃ U : Set (Fin 6 → UnitSpherePoint), IsOpen U ∧
      (∀ x : Fin 6 → UnitSpherePoint, IsOctahedron (sphereVec ∘ x) → x ∈ U) ∧
      ∀ x ∈ U, meanSphericity (sphereVec ∘ x) ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity (sphereVec ∘ x) = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) →
          IsOctahedron (sphereVec ∘ x)) := by
  refine ⟨interior sharpConfigurations, isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (near_any_octahedron x hx), ?_⟩
  intro x hx
  have hs : x ∈ sharpConfigurations := interior_subset hx
  simpa only [sharpConfigurations, Set.mem_ofPred_eq, octahedron_meanSphericity] using hs

/-- The sharp comparison and equality classification hold in a neighborhood
of the maximal squared-volume stratum. -/
theorem nearMaxVolume_le :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → UnitSpherePoint, 48 - δ < sphereVolumeSqSum x →
      meanSphericity (sphereVec ∘ x) ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity (sphereVec ∘ x) = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔
          IsOctahedron (sphereVec ∘ x)) := by
  obtain ⟨U, hU, hOct, hlocal⟩ := octahedral_neighborhood
  exact nearMaxVolume_le_of_local U hU hOct hlocal

/-- The near-maximal-volume result in the Cartesian formulation of the conjecture. -/
theorem nearMaxVolume_vec3 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 6 → Vec3, (∀ i, (x i).normSq = 1) →
      48 - δ < tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
        (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) := by
  obtain ⟨δ, hδ, h⟩ := nearMaxVolume_le
  refine ⟨δ, hδ, fun x hu hv => ?_⟩
  let p (i : Fin 6) := unitSpherePointOfVec (x i) (hu i)
  have hpoint : sphereVec ∘ p = x := funext fun i => sphereVec_unitSpherePointOfVec (x i) (hu i)
  have hvol : 48 - δ < sphereVolumeSqSum p := by
    change 48 - δ < tetraSqSum ((sphereVec ∘ p) 0) ((sphereVec ∘ p) 1) ((sphereVec ∘ p) 2)
      ((sphereVec ∘ p) 3) ((sphereVec ∘ p) 4) ((sphereVec ∘ p) 5)
    rwa [hpoint]
  simpa only [hpoint] using h p hvol

end BaoFour.Local
