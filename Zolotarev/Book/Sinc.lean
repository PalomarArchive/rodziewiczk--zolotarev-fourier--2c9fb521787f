module
public import Zolotarev.Book.KernelLeft
@[expose] public section

/-! The squared sinc on the full first lobe. Keep formulas regular at π
by writing its negative derivative with no divisions by sinc. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set Filter Topology

def shape (w : ℝ) := sinc w^2
def fall (w : ℝ) := 2*sinc w*(sinc w-cos w)/w
def frequencyRatio (w : ℝ) := w^2 / freq w
def elasticity (w : ℝ) := frequencyRatio w - freq w - 2

lemma shape_cont : Continuous shape := continuous_sinc.pow 2
lemma shape_nonneg (w : ℝ) : 0 ≤ shape w := sq_nonneg _
@[simp] lemma shape_zero : shape 0 = 1 := by simp [shape]
@[simp] lemma shape_pi : shape π = 0 := by simp [shape,sinc_of_ne_zero pi_pos.ne']
@[simp] lemma fall_pi : fall π = 0 := by simp [fall,sinc_of_ne_zero pi_pos.ne']

lemma sinc_on {w : ℝ} (hw : w ∈ Ioo 0 π) : 0 < sinc w :=
  Real.sinc_pos (by rw [abs_of_pos hw.1];exact hw.2)

lemma dsinc_open {w : ℝ} (hw : w ∈ Ioo 0 π) :
    HasDerivAt sinc (-freq w*sinc w/w) w := by
  have hp := sinc_on hw
  have he := hw.1.ne'
  have hc : HasDerivAt (fun x => sin x / x) ((cos w*w-sin w*1)/w^2) w :=
    (hasDerivAt_sin w).fun_div (hasDerivAt_id' w) he
  have hu : -freq w*sinc w/w = (cos w*w-sin w*1)/w^2 := by
    unfold freq
    rw [neg_mul, sub_mul,div_mul_cancel₀ _ hp.ne',sinc_of_ne_zero he]
    field_simp
    ring
  rw [hu]
  exact hc.congr_of_eventuallyEq ((eventually_ne_nhds he).mono fun _ h => sinc_of_ne_zero h)

lemma dfreq_open {w : ℝ} (hw : w ∈ Ioo 0 π) :
    HasDerivAt freq (speed w/w) w := by
  have hp := sinc_on hw
  have he := hw.1.ne'
  unfold freq
  convert (((hasDerivAt_cos w).fun_div (dsinc_open hw) hp.ne').const_sub 1) using 1
  have hi : sin w = w*sinc w := by rw [sinc_of_ne_zero he,mul_div_cancel₀ _ he]
  simp only [speed,freq]
  rw [hi]
  field_simp
  ring

variable {w : ℝ}

lemma freq_one_le (hw : w ∈ Ico (π/2) π) : 1 ≤ freq w := by
  have hp := sinc_on (w:=w) ⟨by linarith [hw.1,pi_pos],hw.2⟩
  have hc : cos w ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
    hw.1 (by linarith [hw.2,pi_pos])
  unfold freq
  linarith only [div_nonpos_of_nonpos_of_nonneg hc hp.le]

lemma positive_freq (hw : w ∈ Ioo 0 π) : 0 < freq w := by
  rcases le_total w (π/2) with h|h
  · exact freq_pos ⟨hw.1,h⟩
  exact zero_lt_one.trans_le (freq_one_le ⟨h,hw.2⟩)

lemma fall_formula (hw : w ∈ Ioo 0 π) : fall w = 2*freq w*shape w/w := by
  have hp := sinc_on hw
  rw [fall,freq,shape]
  field_simp

lemma fall_pos (hw : w ∈ Ioo 0 π) : 0 < fall w := by
  rw [fall_formula hw]
  exact div_pos (mul_pos (mul_pos (by norm_num) (positive_freq hw))
    (pow_pos (sinc_on hw) 2)) hw.1

lemma shape_deriv (hw : w ∈ Ioo 0 π) : HasDerivAt shape (-fall w) w := by
  convert (dsinc_open hw).pow 2 using 1
  · rfl
  rw [fall_formula hw,shape]
  norm_num
  ring

lemma shape_formula (hw : w ∈ Ioo 0 π) :
    shape w*(w^2+(1-freq w)^2) = 1 := by
  have hp := sinc_on hw
  have hi := sin_sq_add_cos_sq w
  rw [sin_eq hw.1] at hi
  rw [shape,freq,sub_sub_cancel,mul_add,div_pow,mul_div_cancel₀ _ (pow_pos hp 2).ne']
  linarith only [hi]

lemma fall_cont (hw : 0 < w) : ContinuousAt fall w := by
  unfold fall
  fun_prop (disch := exact hw.ne')

end Zolotarev.Book
