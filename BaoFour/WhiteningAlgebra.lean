import Mathlib

/-! Algebra in the derivative of the triangular antiprism score under
variation of its common latitude. The parameter is the square of the
height. All the derivative quantities are evaluated at height squared
`1 / 3` and at zero angular displacement from the octahedron.

Place one equilateral triangle at height `√u` and a second at height
`-√u`, with the same radius `√(1-u)`. Write `s = 1-u`. The difference in
phase between their vertices is `π+t`, modulo `2π/3`. If `C_i` are the
three cosines of the relative phases, then the six points have covariance
`diag(3s, 3s, 6u)` and mean zero. Applying the inverse positive square
root of that covariance and normalizing the vertices leaves the phases
fixed and changes `u` to `1/3`.

The within-triangle squared edge length is `W = 3s`. The three squared
cross lengths are `L_i = 2+2u-2s C_i`. Heron's identity gives the squared
double area of a face with lengths squared `W, L_j, L_k` as
`(3/4)s(1+15u+4s(C_i+C_i²))`, with `i,j,k` distinct. Denote the double
area by `A_i`. The unmixed face has double area `B = 3√3 s/2`.
For the six tetrahedra with a whole triangle the squared determinant is
`27u s²` and the total double area is `B + A_0 + A_1 + A_2`.
For the nine remaining tetrahedra the complementary vertices have
relative phase with cosine `C_i`, occurring with multiplicity three.
The two opposite planar edges are perpendicular to the respective
radial directions of those complementary vertices. The squared
determinant is `36u s²(1-C_i²)` and the double area is `2(A_j + A_k)`.

Put `r = √3`, `K = 2+r`, and
`C_0 = -cos t`, `C_± = (cos t ± r sin t)/2`. Write
`A = √((3/4)s(1+15u))`, `L = √(3s(1+3u))`.
Through degree two in `t`, the areas are

* `A_0 = A + J t²`, where `J = -3s²/(4A)).
* `A_± = L ± U t + V t²`, where `U = 3r s²/(2L)` and
  `V = 3s²/(8L) - 27s⁴/(8L³)`.

The coefficient of `t²` from the six tetrahedra of type 3+1 is
`-486u s²(J+2V)/(B+A+2L)^4`.
For the nine tetrahedra of type 2+2 it is
`(108/8)u s²((2L)^(-3)+2T/(A+L)^3)`, where, with `Q=A+L`,
`T = -1/2 - 3rU/(2Q) - 9(J+V)/(4Q) + 9U²/(2Q²)`.
Indeed `1-C_0²=t²+O(t⁴)` and
`1-C_±²=3/4 ∓ r t/2 - t²/2+O(t³)`.

At `u = 1/3`, the values of `A,L,B,J,U,V` are
`r,2,r,-r/9,r/3,0`, and their derivatives in `u) are
`r/2,0,-3r/2,7r/18,-r,1/4`. Also `u s²` has derivative zero
there. Substitution gives the terms on the left of
`whitening_latitude_coefficient`. The derivative of the score at
`t = 0` with respect to `u) vanishes because the two contributions
are `9r/(2K^4)` and its negative. As the normalized score is real
analytic and even in `t` near the octahedron, its derivative in `u` at
`u = 1/3` is the coefficient below times `t²`, with error `O(t⁴)`.
This derivative is strictly positive for all sufficiently small nonzero
`t`. Increasing `u` a little at such an angle therefore creates
configurations on which the centered whitening operation decreases the
score, with the original configurations arbitrarily close to the
octahedron.
-/

namespace BaoFour

/-- The coefficient of the squared angular displacement in the derivative
of the normalized score with respect to height squared. The first term is
the contribution from the six tetrahedra of type 3+1. The second term is
the contribution from the nine tetrahedra of type 2+2. -/
theorem whitening_latitude_coefficient :
    let r := Real.sqrt 3
    let k := 2 + r
    let t := -1 / 2 - 3 / (2 * k) + r / (4 * k) + 3 / (2 * k ^ 2)
    let t' := (63 / 16 - 7 * r / 8) / k + (3 * r / 4 - 75 / 8) / k ^ 2 -
      3 * r / (2 * k ^ 3)
    (-(7 * r + 9) / (4 * k ^ 4) + 3 / k ^ 5) +
      (4 * t' / k ^ 3 - 6 * r * t / k ^ 4) = (102 + 33 * r) / (4 * k ^ 6) := by
  dsimp
  have hr : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hk : (2 + Real.sqrt 3) ≠ 0 := by positivity
  calc
    _ = ((54 - 9 * Real.sqrt 3) * (2 + Real.sqrt 3) ^ 2 +
        4 * (12 * Real.sqrt 3 - 69 / 2 - 3 / 2 * Real.sqrt 3 ^ 2) *
          (2 + Real.sqrt 3) - 60 * Real.sqrt 3) /
        (4 * (2 + Real.sqrt 3) ^ 6) := by
      field_simp
      ring
    _ = _ := by
      congr 1
      rw [hr]
      linear_combination (66 - 9 * Real.sqrt 3) * hr

theorem whitening_latitude_coefficient_pos :
    0 < (102 + 33 * Real.sqrt 3) / (4 * (2 + Real.sqrt 3) ^ 6) := by
  positivity

end BaoFour
