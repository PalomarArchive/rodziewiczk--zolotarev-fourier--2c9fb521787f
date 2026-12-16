module
public import Zolotarev.Book.Sinc
@[expose] public section

/-! The two monotonicities controlling all dilations of the negative
derivative of sinc² follow from one inequality r+t ≥ 3. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

variable {u v w : ℝ}

lemma ratio_sum (hw : w ∈ Ioo 0 π) : 3 ≤ frequencyRatio w + freq w := by
  rw [frequencyRatio,← sub_le_iff_le_add,le_div_iff₀ (positive_freq hw)]
  rcases le_total w (π/2) with h|h
  · have hh := freq_lower (w:=w) ⟨hw.1.le,h⟩
    norm_num [lowerRate,ratio] at hh
    linarith only [hh,sq_nonneg (freq w),pow_nonneg (positive_freq hw).le 3]
  have hp : 3/2 ≤ w := by linarith only [h,pi_gt_three]
  linarith only [pow_le_pow_left₀ (by norm_num) hp 2,sq_nonneg (freq w-3/2)]

lemma speed_pos (hw : w ∈ Ioo 0 π) : 0 < speed w := by
  have hh := ratio_sum hw
  rw [frequencyRatio,← sub_le_iff_le_add,le_div_iff₀ (positive_freq hw)] at hh
  unfold speed
  linarith only [hh,positive_freq hw]

lemma full_freq_mono : MonotoneOn freq (Ioo 0 π) := by
  intro u hu v hv huv
  apply onSegment huv
  intro w hw
  have h : w ∈ Ioo 0 π := ⟨hu.1.trans_le hw.1,hw.2.trans_lt hv.2⟩
  exact ⟨_,dfreq_open h,(div_pos (speed_pos h) h.1).le⟩

lemma ratio_deriv (hw : w ∈ Ioo 0 π) :
    HasDerivAt frequencyRatio
      (frequencyRatio w*(3-(frequencyRatio w+freq w))/w) w := by
  have hp := positive_freq hw
  have h := hw.1
  convert (hasDerivAt_pow 2 w).fun_div (dfreq_open hw) hp.ne' using 1
  · rfl
  norm_num [frequencyRatio,speed]
  field_simp
  ring

lemma ratio_anti : AntitoneOn frequencyRatio (Ioo 0 π) := by
  intro u hu v hv huv
  apply neg_le_neg_iff.mp
  apply onSegment (f:=fun x => -frequencyRatio x) huv
  intro w hw
  have h : w ∈ Ioo 0 π := ⟨hu.1.trans_le hw.1,hw.2.trans_lt hv.2⟩
  have hp : 0 ≤ frequencyRatio w := div_nonneg (sq_nonneg _) (positive_freq h).le
  exact ⟨_,(ratio_deriv h).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (ratio_sum h))) h.1.le)⟩

lemma elasticity_anti : AntitoneOn elasticity (Ioo 0 π) := by
  intro u hu v hv huv
  unfold elasticity
  linarith only [ratio_anti hu hv huv,full_freq_mono hu hv huv]

lemma elasticity_le (hw : w ∈ Ioo 0 π) : elasticity w ≤ 1 := by
  rcases le_total w (π/2) with h|h
  · have hr : frequencyRatio w ≤ 3 := by
      rw [frequencyRatio,div_le_iff₀ (positive_freq hw)]
      linarith only [upper_x (w:=w) ⟨hw.1,h⟩,sq_nonneg (freq w)]
    unfold elasticity
    linarith only [hr,positive_freq hw]
  refine (elasticity_anti (show π/2 ∈ Ioo 0 π by constructor <;> linarith [pi_pos]) hw h).trans ?_
  rw [elasticity,frequencyRatio,freq_end,div_one]
  nlinarith only [pi_pos,pi_lt_d2]

lemma fall_deriv (hw : w ∈ Ioo 0 π) :
    HasDerivAt fall (fall w * elasticity w / w) w := by
  have ht := positive_freq hw
  have hp := hw.1
  have h := (((dfreq_open hw).const_mul 2).mul (shape_deriv hw)).fun_div (hasDerivAt_id' w) hp.ne'
  have he : HasDerivAt fall _ w := h.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hw).mono fun _ hx => fall_formula hx)
  convert he using 1
  simp only [Pi.mul_apply]
  rw [fall_formula hw,elasticity,frequencyRatio,speed]
  field_simp
  ring

end Zolotarev.Book
