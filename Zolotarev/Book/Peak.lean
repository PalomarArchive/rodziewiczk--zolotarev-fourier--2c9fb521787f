module
public import Zolotarev.Book.Lobe
@[expose] public section

/-! Uniform slope bound from the lower cubic on the half band. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

lemma peak_exists : ∃ v ∈ Ioo (0:ℝ) π, 16/25 ≤ freq v ∧ elasticity v = 0 := by
  have hc : ContinuousOn freq (Icc (0:ℝ) (π/2)) :=
    fun _ hw => (freq_cont hw).continuousWithinAt
  have he : (16/25:ℝ) ∈ Icc (freq 0) (freq (π/2)) := by norm_num
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc middle_mem.1.le hc he
  have hp : a ∈ Ioo (0:ℝ) π := by
    refine ⟨ha.1.lt_of_ne ?_,ha.2.trans_lt middle_mem.2⟩
    intro h
    rw [← h,freq_zero] at ha'
    norm_num at ha'
  have hl : 0 ≤ elasticity a := by
    have hh := freq_lower ha
    rw [ha'] at hh
    norm_num [lowerRate,ratio] at hh
    rw [elasticity,frequencyRatio,ha']
    linarith only [hh]
  have hr : ContinuousOn elasticity (Icc a (π/2)) := by
    intro w hw
    have h : w ∈ Ioo 0 π := ⟨hp.1.trans_le hw.1,hw.2.trans_lt middle_mem.2⟩
    exact (((ratio_deriv h).continuousAt.sub (dfreq_open h).continuousAt).sub
      continuousAt_const).continuousWithinAt
  obtain ⟨v,hv,hh⟩ := intermediate_value_Icc' ha.2 hr
    (show (0:ℝ) ∈ Icc (elasticity (π/2)) (elasticity a) from ⟨middle_elasticity.le,hl⟩)
  have h : v ∈ Ioo 0 π := ⟨hp.1.trans_le hv.1,hv.2.trans_lt middle_mem.2⟩
  exact ⟨v,h,ha'.ge.trans (full_freq_mono hp h hv.1),hh⟩

lemma peak_test {t : ℝ} (ht : 16/25 ≤ t) :
    4*t ≤ (13/24)^2*(t+2)*(1+2*t^2)^2 := by
  have ha : 0 ≤ t-16/25 := sub_nonneg.mpr ht
  have hp : (0:ℝ) ≤ t := by linarith
  have hh := mul_nonneg (sq_nonneg ((1+2*t^2)-(1+2*(16/25)^2))) (by positivity : 0 ≤ t+2)
  linarith only [hh,ha,mul_nonneg (sq_nonneg (t-16/25)) (by positivity : 0 ≤ t+2),
    sq_nonneg (t-16/25)]

lemma peak_value {v : ℝ} (hv : v ∈ Ioo 0 π) (ht : 16/25 ≤ freq v) (he : elasticity v = 0) :
    fall v ≤ 13/24 := by
  have hf := positive_freq hv
  have hp := hv.1
  have hx : v^2 = (freq v+2)*freq v := by
    apply (div_eq_iff hf.ne').mp
    unfold elasticity frequencyRatio at he
    linarith only [he]
  have hs : shape v*(1+2*freq v^2) = 1 := by
    have hh := shape_formula hv
    rw [hx] at hh
    linarith only [hh]
  have hi : fall v*(v*(1+2*freq v^2)) = 2*freq v := by
    rw [fall_formula hv,← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_assoc,hs,mul_one]
  apply le_of_mul_le_mul_right _ (show 0 < v*(1+2*freq v^2) by positivity)
  rw [hi]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (13/24:ℝ),mul_pow v,hx]
  linarith only [mul_le_mul_of_nonneg_right (peak_test ht) hf.le]

theorem fall_bound {w : ℝ} (hw : w ∈ Ioo 0 π) : fall w ≤ 13/24 := by
  obtain ⟨v,hv,ht,he⟩ := peak_exists
  apply le_trans _ (peak_value hv ht he)
  rcases le_total w v with h|h
  · exact fall_increase hw.1 h hv.2 he.ge
  exact fall_decrease hv h hw.2.le he.le

end Zolotarev.Book
