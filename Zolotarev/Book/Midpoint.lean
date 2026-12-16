module
public import Zolotarev.Book.Relative
@[expose] public section

/-! The tangent at d=π/2 is exact at d/2 too. On the interval to the
left of d/2 we compare the derivative with a line through zero. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

lemma quarter_mem : π/4 ∈ Ioo (0:ℝ) π := by constructor <;> linarith [pi_pos]

lemma quarter_shape : shape (π/4) = 2*shape (π/2) := by
  have hp := Real.pi_pos
  rw [shape,shape,sinc_of_ne_zero quarter_mem.1.ne',sinc_of_ne_zero middle_mem.1.ne',
    sin_pi_div_two,sin_pi_div_four]
  field_simp
  norm_num

lemma quarter_freq : freq (π/4) = 1-π/4 := by
  rw [freq,sinc_of_ne_zero quarter_mem.1.ne',sin_pi_div_four,cos_pi_div_four]
  have hp := Real.pi_pos
  field_simp

lemma quarter_lift : lifted (π/2) (π/2) = lifted (π/2) (π/4) := by
  unfold lifted
  rw [quarter_shape,fall_formula middle_mem,freq_end]
  have hp := Real.pi_pos
  field_simp
  ring

lemma quarter_fall : fall (π/4) = (4-π)*fall (π/2) := by
  rw [fall_formula quarter_mem,fall_formula middle_mem,quarter_shape,quarter_freq,freq_end]
  have hp := Real.pi_pos
  field_simp

lemma quarter_ratio : liftRatio (π/2) (1/2) = 1/2 := by
  have hp := fall_pos middle_mem
  have hh := middle_mem.1
  rw [liftRatio,div_eq_iff (mul_pos hh hp).ne',show π/2*(1/2) = π/4 by ring]
  have he := quarter_lift
  unfold lifted at he
  linarith only [he]

lemma midpoint_right {z : ℝ} (hz : z ∈ Icc (1/2:ℝ) 1) :
    1-z ≤ liftRatio (π/2) z := by
  have hw : π/2*z ∈ Icc (π/4) (π/2) := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hz.1 middle_mem.1.le]
    · exact mul_le_of_le_one_right middle_mem.1.le hz.2
  have hl := support_left quarter_mem.1.le hw middle_mem.2 quarter_lift.le
  unfold lifted at hl
  rw [liftRatio,le_div_iff₀ (mul_pos middle_mem.1 (fall_pos middle_mem))]
  linarith only [hl]

lemma midpoint_fall {z : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) :
    12*z/7 ≤ fall (π/2*z)/fall (π/2) := by
  have h := mul_pos middle_mem.1 hz.1
  have ht : π/2*z ≤ π/4 := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 middle_mem.1.le]
  have hs := fall_div h ht quarter_mem.2
  rw [div_le_div_iff₀ quarter_mem.1 h,quarter_fall] at hs
  rw [le_div_iff₀ (fall_pos middle_mem)]
  apply le_of_mul_le_mul_left _ quarter_mem.1
  have he := mul_le_mul_of_nonneg_right pi_lt_d4.le
    (mul_nonneg (fall_pos middle_mem).le h.le)
  linarith only [hs,he,mul_nonneg (fall_pos middle_mem).le h.le]

end Zolotarev.Book
