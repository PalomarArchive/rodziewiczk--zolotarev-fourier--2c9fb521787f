module
public import Zolotarev.Book.Arm
public import Zolotarev.Direct.BasicWave
@[expose] public section

/-! Scale the longer vector down to the length of the shorter one.
Its vertical displacement is bounded by the initial length times the
increment in length. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

variable {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ π/2)
include hu huw hw

lemma freq_step : freq w-freq u ≤ (w^2-u^2)/2 := by
  have hh := onSegment (f := fun x => x^2/2-freq x) huw (by
    intro x hx
    have hc : x ∈ Ioc 0 (π/2) := ⟨hu.trans_le hx.1,hx.2.trans hw⟩
    refine ⟨_,((hasDerivAt_pow 2 x).div_const 2).sub (dfreq hc),?_⟩
    have h := hc.1
    have h' := freq_range (Ioc_subset_Icc_self hc)
    norm_num
    field_simp
    unfold speed
    linarith only [mul_nonneg h'.1 (sub_nonneg.mpr h'.2)])
  linarith only [hh]

lemma freq_cross : w*freq u ≤ u*freq w := by
  have hh := onSegment (f := fun x => freq x/x) huw (by
    intro x hx
    have hc : x ∈ Ioc 0 (π/2) := ⟨hu.trans_le hx.1,hx.2.trans hw⟩
    have h := hc.1
    refine ⟨_,(dfreq hc).fun_div (hasDerivAt_id' x) h.ne',?_⟩
    rw [div_mul_cancel₀ _ h.ne',mul_one]
    have he : 2*freq x+2*freq x^2/5 ≤ speed x :=
      (Band.mk 0 x ⟨by norm_num,by norm_num⟩ hc).speed_lo
    apply div_nonneg _ (sq_nonneg _)
    linarith only [he,sq_nonneg (freq x),freq_pos hc])
  rw [div_le_div_iff₀ hu (hu.trans_le huw)] at hh
  linarith only [hh]

lemma freq_mono : freq u ≤ freq w := by
  apply le_of_mul_le_mul_left _ hu
  exact (mul_le_mul_of_nonneg_right huw (freq_pos ⟨hu,huw.trans hw⟩).le).trans
    (freq_cross hu huw hw)

omit hu huw hw in
lemma arm_ge (v : ℝ) : v ≤ arm v := by
  apply le_of_sq_le_sq _ (arm_nonneg _)
  rw [arm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma arm_mono : arm u ≤ arm w := by
  apply le_of_sq_le_sq _ (arm_nonneg _)
  rw [arm_sq,arm_sq]
  exact add_le_add (pow_le_pow_left₀ hu.le huw _)
    (pow_le_pow_left₀ (freq_pos ⟨hu,huw.trans hw⟩).le (freq_mono hu huw hw) _)

lemma shrink_horizontal : (arm u/arm w)*w ≤ u := by
  have h := (hu.trans_le huw).trans_le (arm_ge w)
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  apply le_of_sq_le_sq _ (mul_nonneg hu.le h.le)
  rw [mul_pow,mul_pow,arm_sq,arm_sq]
  have hi := pow_le_pow_left₀
    (mul_nonneg (hu.trans_le huw).le (freq_pos ⟨hu,huw.trans hw⟩).le)
    (freq_cross hu huw hw) 2
  linarith only [hi]

lemma shrink_vertical : freq u ≤ (arm u/arm w)*freq w := by
  have h := (hu.trans_le huw).trans_le (arm_ge w)
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply le_of_sq_le_sq _ (mul_nonneg (arm_nonneg _) (freq_pos ⟨hu.trans_le huw,hw⟩).le)
  rw [mul_pow,mul_pow,arm_sq,arm_sq]
  have hi := pow_le_pow_left₀
    (mul_nonneg (hu.trans_le huw).le (freq_pos ⟨hu,huw.trans hw⟩).le)
    (freq_cross hu huw hw) 2
  linarith only [hi]

lemma shrink_gap : (arm u/arm w)*freq w-freq u ≤ arm u*(arm w-arm u) := by
  have hf := freq_pos ⟨hu,huw.trans hw⟩
  have hs := pow_le_pow_left₀ hf.le (freq_mono hu huw hw) 2
  have h := (hu.trans_le huw).trans_le (arm_ge w)
  have he : freq w-freq u ≤ arm w*(arm w-arm u) := by
    linarith only [hs,freq_step hu huw hw,arm_sq u,arm_sq w,sq_nonneg (arm w-arm u)]
  rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left he (arm_nonneg u),
    mul_le_mul_of_nonneg_right (arm_mono hu huw hw) hf.le]

end Zolotarev.Book
