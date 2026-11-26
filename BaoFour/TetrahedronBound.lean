import BaoFour.ScoreBounds
import BaoFour.MatrixCore

/-! The tetrahedral isoperimetric inequality from the Gram matrix of the
four face normals. -/

namespace BaoFour

private def faceGramEntry (p q r s : Vec3) (u v w t : ℝ) (f g : Vec3 → ℝ) : ℝ :=
  u * f p * g p + v * f q * g q + w * f r * g r + t * f s * g s

private def faceGram (p q r s : Vec3) (u v w t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let G := faceGramEntry p q r s u v w t
  !![G Vec3.x Vec3.x, G Vec3.x Vec3.y, G Vec3.x Vec3.z;
     G Vec3.x Vec3.y, G Vec3.y Vec3.y, G Vec3.y Vec3.z;
     G Vec3.x Vec3.z, G Vec3.y Vec3.z, G Vec3.z Vec3.z]

private lemma faceGram_cauchy (p q r s : Vec3) {u v w t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (f g : Vec3 → ℝ) :
    let G := faceGramEntry p q r s u v w t
    G f g ^ 2 ≤ G f f * G g g := by
  dsimp only
  apply sub_nonneg.mp
  have hid :
      faceGramEntry p q r s u v w t f f * faceGramEntry p q r s u v w t g g -
        faceGramEntry p q r s u v w t f g ^ 2 =
          u * v * (f p * g q - f q * g p) ^ 2 + u * w * (f p * g r - f r * g p) ^ 2 +
          u * t * (f p * g s - f s * g p) ^ 2 + v * w * (f q * g r - f r * g q) ^ 2 +
          v * t * (f q * g s - f s * g q) ^ 2 + w * t * (f r * g s - f s * g r) ^ 2 := by
    unfold faceGramEntry
    ring
  rw [hid]
  positivity

private lemma faceGram_det_le_trace_cube (p q r s : Vec3) {u v w t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    27 * (faceGram p q r s u v w t).det ≤
      (u * p.normSq + v * q.normSq + w * r.normSq + t * s.normSq) ^ 3 := by
  let G := faceGramEntry p q r s u v w t
  have hpos (f : Vec3 → ℝ) : 0 ≤ G f f := by
    simp only [G, faceGramEntry, mul_assoc, ← pow_two]
    positivity
  have hC := faceGram_cauchy p q r s hu hv hw ht Vec3.x Vec3.z
  have hdet := det_symm_three_le_diag_prod (x := G Vec3.x Vec3.y) (z := G Vec3.y Vec3.z)
    (hpos Vec3.x) (hpos Vec3.y) (hpos Vec3.z) hC
  change (faceGram p q r s u v w t).det ≤
    G Vec3.x Vec3.x * G Vec3.y Vec3.y * G Vec3.z Vec3.z at hdet
  have ham := mul_le_cube_mean (hpos Vec3.x) (hpos Vec3.y) (hpos Vec3.z)
  have htrace : G Vec3.x Vec3.x + G Vec3.y Vec3.y + G Vec3.z Vec3.z =
      u * p.normSq + v * q.normSq + w * r.normSq + t * s.normSq := by
    simp only [G, faceGramEntry, Vec3.normSq]
    ring
  rw [← htrace]
  exact (mul_le_mul_of_nonneg_left hdet (by norm_num)).trans ham

set_option maxHeartbeats 2000000 in
-- Expanding this three-by-four Cauchy–Binet identity produces several hundred monomials.
private lemma faceGram_det (p q r s : Vec3) (u v w t : ℝ) :
    (faceGram p q r s u v w t).det =
      u * v * w * det3 p q r ^ 2 + u * v * t * det3 p q s ^ 2 +
        u * w * t * det3 p r s ^ 2 + v * w * t * det3 q r s ^ 2 := by
  let G := faceGramEntry p q r s u v w t
  change (!![G Vec3.x Vec3.x, G Vec3.x Vec3.y, G Vec3.x Vec3.z;
    G Vec3.x Vec3.y, G Vec3.y Vec3.y, G Vec3.y Vec3.z;
    G Vec3.x Vec3.z, G Vec3.y Vec3.z, G Vec3.z Vec3.z] : Matrix (Fin 3) (Fin 3) ℝ).det = _
  rw [det_symm_three_formula]
  simp only [G, faceGramEntry, det3]
  ring

private lemma det3_cycle (u v w : Vec3) : det3 u v w = det3 v w u := by
  unfold det3
  ring

private lemma normSq_pos_of_det3_ne_zero {a b c : Vec3} (h : det3 a b c ≠ 0) :
    0 < a.normSq := by
  by_contra! hn
  unfold Vec3.normSq at hn
  have hx : a.x = 0 := by nlinarith only [hn, sq_nonneg a.y, sq_nonneg a.z]
  have hy : a.y = 0 := by nlinarith only [hn, sq_nonneg a.x, sq_nonneg a.z]
  have hz : a.z = 0 := by nlinarith only [hn, sq_nonneg a.x, sq_nonneg a.y]
  apply h
  simp only [det3, hx, hy, hz, zero_mul, sub_self, zero_add]

private lemma prod_four_le_mean_pow {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have hab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith only [sq_nonneg (a - b)]
  have hcd : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith only [sq_nonneg (c - d)]
  have hmul := mul_le_mul hab hcd (by positivity : 0 ≤ 4 * c * d) (by positivity)
  have hsum : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith only [sq_nonneg ((a + b) - (c + d))]
  have hpow := pow_le_pow_left₀
    (by positivity : 0 ≤ 4 * ((a + b) * (c + d))) hsum 2
  nlinarith only [hmul, hpow]

private lemma sqrt_inv_mul_normSq (u : Vec3) (h : 0 < Real.sqrt u.normSq) :
    (Real.sqrt u.normSq)⁻¹ * u.normSq = Real.sqrt u.normSq := by
  calc
    _ = (Real.sqrt u.normSq)⁻¹ * (Real.sqrt u.normSq) ^ 2 := by rw [Real.sq_sqrt (normSq_nonneg _)]
    _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

set_option maxHeartbeats 2000000 in
-- The four signed minors are simplified by expanding their cross products.
/-- The normalized score of an arbitrary tetrahedron is bounded by the
score of a regular tetrahedron. -/
theorem tetScore_le_regular (a b c d : Vec3) : tetScore a b c d ≤ 1 / (48 * Real.sqrt 3) := by
  let D := tetDet a b c d
  by_cases hD : D = 0
  · rw [tetScore_eq_zero_of_tetDet_eq_zero hD]
    positivity
  let p := (b - a).cross (c - a)
  let q := (c - a).cross (d - a)
  let r := (d - a).cross (b - a)
  let s := (c - b).cross (d - b)
  have hpqr : det3 p q r = D ^ 2 := by
    simp only [p, q, r, D, tetDet, det3, Vec3.cross, sub_x, sub_y, sub_z]
    ring
  have hpqs : det3 p q s = D ^ 2 := by
    simp only [p, q, s, D, tetDet, det3, Vec3.cross, sub_x, sub_y, sub_z]
    ring
  have hprs : det3 p r s = -D ^ 2 := by
    simp only [p, r, s, D, tetDet, det3, Vec3.cross, sub_x, sub_y, sub_z]
    ring
  have hqrs : det3 q r s = D ^ 2 := by
    simp only [q, r, s, D, tetDet, det3, Vec3.cross, sub_x, sub_y, sub_z]
    ring
  have hn (x y z : Vec3) (h : det3 x y z = D ^ 2) : 0 < Real.sqrt x.normSq :=
    Real.sqrt_pos.2 (normSq_pos_of_det3_ne_zero (by rw [h]; exact pow_ne_zero _ hD))
  let P := Real.sqrt p.normSq
  let Q := Real.sqrt q.normSq
  let R := Real.sqrt r.normSq
  let S := Real.sqrt s.normSq
  have hP : 0 < P := hn p q r hpqr
  have hQ : 0 < Q := hn q r p ((det3_cycle p q r).symm.trans hpqr)
  have hR : 0 < R := hn r p q ((det3_cycle r p q).trans hpqr)
  have hS : 0 < S := hn s p q ((det3_cycle s p q).trans hpqs)
  let N := P + Q + R + S
  have hN : 0 < N := by dsimp [N]; positivity
  let W := P * Q * R * S
  have hW : 0 < W := by dsimp [W]; positivity
  have hN_eq : tetDoubleArea a b c d = N := by
    have hArea : faceDoubleArea a b d = R := by
      change Real.sqrt (((b - a).cross (d - a)).normSq) = Real.sqrt r.normSq
      congr 1
      simp only [r, Vec3.normSq, Vec3.cross]
      ring
    unfold tetDoubleArea
    rw [hArea]
    change P + R + Q + S = N
    dsimp only [N]
    ring
  let M := faceGram p q r s P⁻¹ Q⁻¹ R⁻¹ S⁻¹
  have hTrace := faceGram_det_le_trace_cube p q r s
    (by positivity : 0 ≤ P⁻¹) (by positivity : 0 ≤ Q⁻¹)
    (by positivity : 0 ≤ R⁻¹) (by positivity : 0 ≤ S⁻¹)
  change 27 * M.det ≤ (P⁻¹ * p.normSq + Q⁻¹ * q.normSq + R⁻¹ * r.normSq + S⁻¹ * s.normSq) ^ 3
    at hTrace
  have hNormP : P⁻¹ * p.normSq = P := sqrt_inv_mul_normSq p hP
  have hNormQ : Q⁻¹ * q.normSq = Q := sqrt_inv_mul_normSq q hQ
  have hNormR : R⁻¹ * r.normSq = R := sqrt_inv_mul_normSq r hR
  have hNormS : S⁻¹ * s.normSq = S := sqrt_inv_mul_normSq s hS
  rw [hNormP, hNormQ, hNormR, hNormS] at hTrace
  have hInv :
      P⁻¹ * Q⁻¹ * R⁻¹ + P⁻¹ * Q⁻¹ * S⁻¹ + P⁻¹ * R⁻¹ * S⁻¹ + Q⁻¹ * R⁻¹ * S⁻¹ = N / W := by
    dsimp only [N, W]
    field_simp [hP.ne', hQ.ne', hR.ne', hS.ne']
    ring
  have hDetM : M.det = D ^ 4 * (N / W) := by
    unfold M
    rw [faceGram_det, hpqr, hpqs, hprs, hqrs, ← hInv]
    ring
  have htrace' : (27 * D ^ 4 * N) / W ≤ N ^ 3 := by
    change 27 * M.det ≤ N ^ 3 at hTrace
    rw [hDetM] at hTrace
    convert hTrace using 1
    ring
  have hprod : 27 * D ^ 4 ≤ N ^ 2 * W := by
    apply (mul_le_mul_iff_right₀ hN).1
    have h := (div_le_iff₀ hW).1 htrace'
    nlinarith only [h]
  have hw := prod_four_le_mean_pow hP.le hQ.le hR.le hS.le
  change 256 * W ≤ N ^ 4 at hw
  have hfinal : 6912 * D ^ 4 ≤ N ^ 6 := by
    have h := mul_le_mul_of_nonneg_left hw (sq_nonneg N)
    nlinarith only [hprod, h]
  have hg : 0 < Real.sqrt 3 := by positivity
  have hg2 : Real.sqrt 3 ^ 2 = 3 := by norm_num
  change D ^ 2 / tetDoubleArea a b c d ^ 3 ≤ _
  rw [hN_eq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).1
  calc
    (D ^ 2 * (48 * Real.sqrt 3)) ^ 2 = 6912 * D ^ 4 := by
      rw [mul_pow (D ^ 2), mul_pow (48 : ℝ), hg2]
      ring
    _ ≤ N ^ 6 := hfinal
    _ = (1 * N ^ 3) ^ 2 := by ring

end BaoFour
