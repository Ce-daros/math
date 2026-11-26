import BaoFour.Matching
import BaoFour.MatrixCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace BaoFour

/-! Polynomial form of the six-point Cauchy--Binet identity.

The definitions below use the three coordinates of `Vec3`.  The resulting
identity is entirely polynomial, so its proof can be checked by `ring`.
-/

def sumX (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.x + x1.x + x2.x + x3.x + x4.x + x5.x

def sumY (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.y + x1.y + x2.y + x3.y + x4.y + x5.y

def sumZ (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.z + x1.z + x2.z + x3.z + x4.z + x5.z

def momentXX (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.x ^ 2 + x1.x ^ 2 + x2.x ^ 2 + x3.x ^ 2 + x4.x ^ 2 + x5.x ^ 2

def momentYY (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.y ^ 2 + x1.y ^ 2 + x2.y ^ 2 + x3.y ^ 2 + x4.y ^ 2 + x5.y ^ 2

def momentZZ (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.z ^ 2 + x1.z ^ 2 + x2.z ^ 2 + x3.z ^ 2 + x4.z ^ 2 + x5.z ^ 2

def momentXY (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.x * x0.y + x1.x * x1.y + x2.x * x2.y +
    x3.x * x3.y + x4.x * x4.y + x5.x * x5.y

def momentXZ (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.x * x0.z + x1.x * x1.z + x2.x * x2.z +
    x3.x * x3.z + x4.x * x4.z + x5.x * x5.z

def momentYZ (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  x0.y * x0.z + x1.y * x1.z + x2.y * x2.z +
    x3.y * x3.z + x4.y * x4.z + x5.y * x5.z

noncomputable def centeredMatrix (x0 x1 x2 x3 x4 x5 : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let sx := sumX x0 x1 x2 x3 x4 x5
  let sy := sumY x0 x1 x2 x3 x4 x5
  let sz := sumZ x0 x1 x2 x3 x4 x5
  let xx := momentXX x0 x1 x2 x3 x4 x5 - sx ^ 2 / 6
  let yy := momentYY x0 x1 x2 x3 x4 x5 - sy ^ 2 / 6
  let zz := momentZZ x0 x1 x2 x3 x4 x5 - sz ^ 2 / 6
  let xy := momentXY x0 x1 x2 x3 x4 x5 - sx * sy / 6
  let xz := momentXZ x0 x1 x2 x3 x4 x5 - sx * sz / 6
  let yz := momentYZ x0 x1 x2 x3 x4 x5 - sy * sz / 6
  !![xx, xy, xz; xy, yy, yz; xz, yz, zz]

noncomputable def centeredDet (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  let sx := sumX x0 x1 x2 x3 x4 x5
  let sy := sumY x0 x1 x2 x3 x4 x5
  let sz := sumZ x0 x1 x2 x3 x4 x5
  let xx := momentXX x0 x1 x2 x3 x4 x5 - sx ^ 2 / 6
  let yy := momentYY x0 x1 x2 x3 x4 x5 - sy ^ 2 / 6
  let zz := momentZZ x0 x1 x2 x3 x4 x5 - sz ^ 2 / 6
  let xy := momentXY x0 x1 x2 x3 x4 x5 - sx * sy / 6
  let xz := momentXZ x0 x1 x2 x3 x4 x5 - sx * sz / 6
  let yz := momentYZ x0 x1 x2 x3 x4 x5 - sy * sz / 6
  6 * (xx * (yy * zz - yz ^ 2) - xy * (xy * zz - yz * xz) +
    xz * (xy * yz - yy * xz))

theorem tetraSqSum_eq_centeredDet (x0 x1 x2 x3 x4 x5 : Vec3) :
    tetraSqSum x0 x1 x2 x3 x4 x5 = centeredDet x0 x1 x2 x3 x4 x5 := by
  simp [tetraSqSum, tetDet, det3, centeredDet, sumX, sumY, sumZ,
    momentXX, momentYY, momentZZ, momentXY, momentXZ, momentYZ]
  ring

theorem centeredDet_eq_six_det (x0 x1 x2 x3 x4 x5 : Vec3) :
    centeredDet x0 x1 x2 x3 x4 x5 =
      6 * (centeredMatrix x0 x1 x2 x3 x4 x5).det := by
  have h (a b c x y z : ℝ) :
      a * (b * c - z ^ 2) - x * (x * c - z * y) + y * (x * z - b * y) =
        (!![a, x, y; x, b, z; y, z, c] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    rw [det_symm_three_formula]
    ring
  simp only [centeredDet, centeredMatrix, h]

end BaoFour
