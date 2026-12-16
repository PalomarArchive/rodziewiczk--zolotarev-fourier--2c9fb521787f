module
public import Zolotarev.Book.SkewClip
@[expose] public section

/-! Geometry at the clipped endpoint |k|=1/√2. The quantity h is the
relative decrease in the shorter atom's magnitude. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

variable {k : ℝ}

lemma tip_width (he : |clipSkew k| = skewLimit) : clipWidth k = 3*skewLimit := by
  apply (sq_eq_sq₀ (span_pos _).le (mul_pos (by norm_num) limit_pos).le).mp
  rw [span_square,← sq_abs (clipSkew k),he,mul_pow,limit_sq]
  norm_num

lemma tip_bias (he : |clipSkew k| = skewLimit) : |clipBias k| = 1/3 := by
  have hp := span_pos (clipSkew k)
  rw [clipBias,biasOf,abs_div,abs_of_pos hp,he,← clipWidth,tip_width he]
  have := limit_pos
  field_simp

lemma shorter_id (k : ℝ) :
    (spanOf k- |k|)*(spanOf k+|k|) = 4 := by
  rw [mul_comm,← sq_sub_sq,span_square,sq_abs]
  ring

lemma shorter_pos (k : ℝ) : 0 < spanOf k- |k| := by
  apply sub_pos.mpr
  apply lt_of_pow_lt_pow_left₀ 2 (span_pos k).le
  rw [sq_abs,span_square]
  linarith

lemma clipped_coordinates (he : |clipSkew k| = skewLimit)
    (hd : |k-clipSkew k| = |k|-skewLimit) :
    ∃ h ∈ Icc (0:ℝ) 1, clipExtra k = 2*skewLimit*h ∧
      2/spanOf k = skewLimit*(4*(1-h)/(2+(1-h)^2)) := by
  have hp := limit_pos
  have hw := span_pos k
  let h := clipExtra k/(2*skewLimit)
  have hc : clipExtra k = 2*skewLimit*h := by
    unfold h;field_simp
  have hh : spanOf k- |k| = 2*skewLimit*(1-h) := by
    have hu := hc
    rw [clipExtra,hd,tip_width he] at hu
    linarith only [hu]
  have hu : h ≤ 1 := by
    have hl := shorter_pos k
    rw [hh] at hl
    exact (sub_pos.mp (pos_of_mul_pos_right hl (by positivity))).le
  refine ⟨h,⟨div_nonneg (extra_nonneg k) (by positivity),hu⟩,hc,?_⟩
  have hi : spanOf k*(2*skewLimit)*(1-h) = 2+(1-h)^2 := by
    have hz := shorter_id k
    rw [show spanOf k+|k| = 2*spanOf k-(spanOf k- |k|) by ring,hh] at hz
    linarith only [hz,congrArg (fun x => x*(1-h)^2) limit_sq]
  rw [div_eq_iff hw.ne',← mul_div_assoc,div_mul_eq_mul_div,
    eq_div_iff (by positivity : 2+(1-h)^2 ≠ 0)]
  linarith only [hi]

end Zolotarev.Book
