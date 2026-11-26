import BaoFour.Covariance
import BaoFour.GlobalIdentity
import BaoFour.Sphericity

/-! The sharp bound on the sum of squared tetrahedral determinants. -/

namespace BaoFour

open scoped BigOperators

def firstMoment (x0 x1 x2 x3 x4 x5 : Vec3) : Fin 3 → ℝ :=
  ![sumX x0 x1 x2 x3 x4 x5, sumY x0 x1 x2 x3 x4 x5, sumZ x0 x1 x2 x3 x4 x5]

def secondMoment (x0 x1 x2 x3 x4 x5 : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := momentXX x0 x1 x2 x3 x4 x5
  let b := momentYY x0 x1 x2 x3 x4 x5
  let c := momentZZ x0 x1 x2 x3 x4 x5
  let x := momentXY x0 x1 x2 x3 x4 x5
  let y := momentXZ x0 x1 x2 x3 x4 x5
  let z := momentYZ x0 x1 x2 x3 x4 x5
  !![a, x, y; x, b, z; y, z, c]

theorem moment_trace_eq_six (x0 x1 x2 x3 x4 x5 : Vec3)
    (h0 : x0.normSq = 1) (h1 : x1.normSq = 1) (h2 : x2.normSq = 1)
    (h3 : x3.normSq = 1) (h4 : x4.normSq = 1) (h5 : x5.normSq = 1) :
    momentXX x0 x1 x2 x3 x4 x5 + momentYY x0 x1 x2 x3 x4 x5 +
      momentZZ x0 x1 x2 x3 x4 x5 = 6 := by
  dsimp [Vec3.normSq] at h0 h1 h2 h3 h4 h5
  dsimp [momentXX, momentYY, momentZZ]
  linarith

private theorem centered_matrix_data (x0 x1 x2 x3 x4 x5 : Vec3)
    (h0 : x0.normSq = 1) (h1 : x1.normSq = 1) (h2 : x2.normSq = 1)
    (h3 : x3.normSq = 1) (h4 : x4.normSq = 1) (h5 : x5.normSq = 1) :
    let sx := sumX x0 x1 x2 x3 x4 x5
    let sy := sumY x0 x1 x2 x3 x4 x5
    let sz := sumZ x0 x1 x2 x3 x4 x5
    let a := momentXX x0 x1 x2 x3 x4 x5 - sx ^ 2 / 6
    let b := momentYY x0 x1 x2 x3 x4 x5 - sy ^ 2 / 6
    let c := momentZZ x0 x1 x2 x3 x4 x5 - sz ^ 2 / 6
    let y := momentXZ x0 x1 x2 x3 x4 x5 - sx * sz / 6
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ y ^ 2 ≤ a * c ∧ a + b + c ≤ 6 := by
  let fx : Fin 6 → ℝ := ![x0.x, x1.x, x2.x, x3.x, x4.x, x5.x]
  let fy : Fin 6 → ℝ := ![x0.y, x1.y, x2.y, x3.y, x4.y, x5.y]
  let fz : Fin 6 → ℝ := ![x0.z, x1.z, x2.z, x3.z, x4.z, x5.z]
  have nonneg (f : Fin 6 → ℝ) : 0 ≤ ∑ i, centered6 f i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have ha := nonneg fx
  have hb := nonneg fy
  have hc := nonneg fz
  have hy := centered6_cauchy fx fz
  simp only [centered6_sum_mul, centered6_sum_sq] at ha hb hc hy
  have htrace := moment_trace_eq_six x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  have hsum :
      momentXX x0 x1 x2 x3 x4 x5 - (sumX x0 x1 x2 x3 x4 x5) ^ 2 / 6 +
      (momentYY x0 x1 x2 x3 x4 x5 - (sumY x0 x1 x2 x3 x4 x5) ^ 2 / 6) +
      (momentZZ x0 x1 x2 x3 x4 x5 - (sumZ x0 x1 x2 x3 x4 x5) ^ 2 / 6) ≤ 6 := by
    nlinarith only [htrace, sq_nonneg (sumX x0 x1 x2 x3 x4 x5),
      sq_nonneg (sumY x0 x1 x2 x3 x4 x5), sq_nonneg (sumZ x0 x1 x2 x3 x4 x5)]
  norm_num [fx, fy, fz, Fin.sum_univ_succ] at ha hb hc hy
  simpa [sumX, sumY, sumZ, momentXX, momentYY, momentZZ, momentXZ, add_assoc] using
    And.intro ha (And.intro hb (And.intro hc (And.intro hy hsum)))

/-- For six unit vertices the sum of the fifteen squared determinants is at most (48). -/
theorem tetraSqSum_le_48 (x0 x1 x2 x3 x4 x5 : Vec3)
    (h0 : x0.normSq = 1) (h1 : x1.normSq = 1) (h2 : x2.normSq = 1)
    (h3 : x3.normSq = 1) (h4 : x4.normSq = 1) (h5 : x5.normSq = 1) :
    tetraSqSum x0 x1 x2 x3 x4 x5 ≤ 48 := by
  obtain ⟨ha, hb, hc, hy, hsum⟩ := centered_matrix_data x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  rw [tetraSqSum_eq_centeredDet, centeredDet_eq_six_det]
  exact six_mul_det_symm_three_le_48 ha hb hc hy hsum

/-- Equality in the determinant bound characterizes the centered tight frames. -/
theorem tetraSqSum_eq_48_iff (x0 x1 x2 x3 x4 x5 : Vec3)
    (h0 : x0.normSq = 1) (h1 : x1.normSq = 1) (h2 : x2.normSq = 1)
    (h3 : x3.normSq = 1) (h4 : x4.normSq = 1) (h5 : x5.normSq = 1) :
    tetraSqSum x0 x1 x2 x3 x4 x5 = 48 ↔
      firstMoment x0 x1 x2 x3 x4 x5 = 0 ∧
      secondMoment x0 x1 x2 x3 x4 x5 = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let sx := sumX x0 x1 x2 x3 x4 x5
  let sy := sumY x0 x1 x2 x3 x4 x5
  let sz := sumZ x0 x1 x2 x3 x4 x5
  let mxx := momentXX x0 x1 x2 x3 x4 x5
  let myy := momentYY x0 x1 x2 x3 x4 x5
  let mzz := momentZZ x0 x1 x2 x3 x4 x5
  let mxy := momentXY x0 x1 x2 x3 x4 x5
  let mxz := momentXZ x0 x1 x2 x3 x4 x5
  let myz := momentYZ x0 x1 x2 x3 x4 x5
  let a := mxx - sx ^ 2 / 6
  let b := myy - sy ^ 2 / 6
  let c := mzz - sz ^ 2 / 6
  let x := mxy - sx * sy / 6
  let y := mxz - sx * sz / 6
  let z := myz - sy * sz / 6
  have htrace : mxx + myy + mzz = 6 :=
    moment_trace_eq_six x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  obtain ⟨ha, hb, hc, hy, hsum⟩ := centered_matrix_data x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  rw [tetraSqSum_eq_centeredDet, centeredDet_eq_six_det]
  change 6 * (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det = 48 ↔
    ![sx, sy, sz] = 0 ∧ (!![mxx, mxy, mxz; mxy, myy, myz; mxz, myz, mzz] :
      Matrix (Fin 3) (Fin 3) ℝ) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hscaled (d : ℝ) : 6 * d = 48 ↔ d = 8 := by constructor <;> intro h <;> linarith
  rw [hscaled, det_symm_three_eq_eight_iff (a := a) (b := b) (c := c)
    (x := x) (y := y) (z := z) ha hb hc hy hsum]
  have hzero : ![sx, sy, sz] = 0 ↔ sx = 0 ∧ sy = 0 ∧ sz = 0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨hx, hy, hz⟩
      funext i
      fin_cases i <;> assumption
  have hmatrix :
      (!![mxx, mxy, mxz; mxy, myy, myz; mxz, myz, mzz] :
        Matrix (Fin 3) (Fin 3) ℝ) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      mxx = 2 ∧ myy = 2 ∧ mzz = 2 ∧ mxy = 0 ∧ mxz = 0 ∧ myz = 0 := by
    constructor
    · intro h
      have entry (i j : Fin 3) := congrArg (fun (M : Matrix (Fin 3) (Fin 3) ℝ) ↦ M i j) h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using entry 0 0
      · simpa using entry 1 1
      · simpa using entry 2 2
      · simpa using entry 0 1
      · simpa using entry 0 2
      · simpa using entry 1 2
    · rintro ⟨hxx, hyy, hzz, hxy, hxz, hyz⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hxx, hyy, hzz, hxy, hxz, hyz]
  rw [hzero, hmatrix]
  constructor
  · rintro ⟨ha, hb, hc, hx, hy, hz⟩
    have hsquares : sx ^ 2 + sy ^ 2 + sz ^ 2 = 0 := by
      change mxx - sx ^ 2 / 6 = 2 at ha
      change myy - sy ^ 2 / 6 = 2 at hb
      change mzz - sz ^ 2 / 6 = 2 at hc
      linarith only [ha, hb, hc, htrace]
    have hsx : sx = 0 := by nlinarith only [hsquares, sq_nonneg sy, sq_nonneg sz]
    have hsy : sy = 0 := by nlinarith only [hsquares, sq_nonneg sx, sq_nonneg sz]
    have hsz : sz = 0 := by nlinarith only [hsquares, sq_nonneg sx, sq_nonneg sy]
    refine ⟨⟨hsx, hsy, hsz⟩, ?_⟩
    simpa [a, b, c, x, y, z, hsx, hsy, hsz] using
      And.intro ha (And.intro hb (And.intro hc (And.intro hx (And.intro hy hz))))
  · rintro ⟨⟨hsx, hsy, hsz⟩, hxx, hyy, hzz, hxy, hxz, hyz⟩
    simp [a, b, c, x, y, z, hsx, hsy, hsz, hxx, hyy, hzz, hxy, hxz, hyz]

end BaoFour
