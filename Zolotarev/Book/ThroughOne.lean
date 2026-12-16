module
public import Zolotarev.Book.TangentSupport
@[expose] public section

/-! The line through (0,1) tangent to sinc² meets the graph again
between π/2 and 2. There is no need to maximize the slope of a secant. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

lemma two_open : (2:ℝ) ∈ Ioo 0 π := ⟨by norm_num,by linarith [pi_gt_three]⟩

lemma freq_two : freq 2 ≤ 2 := by
  let y := 2-π/2
  have hy : 0 ≤ y := by unfold y;linarith [pi_lt_d2]
  have hu : y ≤ 4/9 := by unfold y;linarith [pi_gt_d2]
  have hs : sin y ≤ cos y/2 := by
    linarith only [sin_le hy,one_sub_sq_div_two_le_cos (x:=y),
      pow_le_pow_left₀ hy hu 2,hu]
  have he : sin y = -cos 2 := by
    unfold y;rw [sin_sub,sin_pi_div_two,cos_pi_div_two];ring
  have hf : cos y = sin 2 := by
    unfold y;rw [cos_sub,sin_pi_div_two,cos_pi_div_two];ring
  rw [he,hf, sin_eq two_open.1] at hs
  have hu' : -1 ≤ cos 2 / sinc 2 := (le_div_iff₀ (sinc_on two_open)).mpr (by linarith only [hs])
  unfold freq
  linarith only [hu']

lemma contact_exists : ∃ v ∈ Icc (π/2) 2, v^2 = freq v*(4-freq v) := by
  let f (v : ℝ) := v^2-freq v*(4-freq v)
  have hc : ContinuousOn f (Icc (π/2) 2) := by
    intro w hw
    have hm : w ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hw.1,hw.2.trans_lt two_open.2⟩
    have he := (dfreq_open hm).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop
  have ha : f (π/2) ≤ 0 := by
    unfold f;rw [freq_end]; nlinarith only [pi_pos,pi_lt_d2]
  have hb : 0 ≤ f 2 := by
    unfold f;linarith only [sq_nonneg (freq 2-2)]
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (by linarith [pi_lt_d2] : π/2 ≤ 2)
    hc (show (0:ℝ) ∈ Icc (f (π/2)) (f 2) from ⟨ha,hb⟩)
  exact ⟨v,hv,sub_eq_zero.mp he⟩

lemma contact_bound {v : ℝ} (hv : v ∈ Icc (π/2) 2) (he : v^2 = freq v*(4-freq v)) :
    lifted v v = 1 ∧ fall v ≤ 2/5 := by
  have hh : v ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hv.1,hv.2.trans_lt two_open.2⟩
  have h := positive_freq hh
  have hu := (full_freq_mono hh two_open hv.2).trans freq_two
  have hs := shape_formula hh
  rw [he] at hs
  have hs' : shape v*(1+2*freq v) = 1 := by linarith only [hs]
  constructor
  · rw [lifted,fall_formula hh,div_mul_cancel₀ _ hh.1.ne']
    linarith only [hs']
  have hc : 5*freq v ≤ v*(1+2*freq v) := by
    apply le_of_sq_le_sq _ (mul_nonneg hh.1.le (by positivity))
    rw [mul_pow v,he]
    have hq : 0 ≤ 2*freq v^2-2*freq v+1 := by linarith only [sq_nonneg (2*freq v-1)]
    linarith only [mul_nonneg (mul_nonneg h.le (sub_nonneg.mpr hu)) hq]
  rw [fall_formula hh,div_le_iff₀ hh.1]
  linarith only [mul_le_mul_of_nonneg_right hc (shape_nonneg v),
    congrArg (fun x => v*x) hs']

theorem shape_line {w : ℝ} (hw : 0 ≤ w) : 1-2*w/5 ≤ shape w := by
  obtain ⟨v,hv,he⟩ := contact_exists
  obtain ⟨h₁,h₂⟩ := contact_bound hv he
  have hu := hv.2.trans_lt two_open.2
  have hh : lifted v v ≤ lifted v w := by
    rcases le_total w v with h|h
    · exact support_left le_rfl ⟨hw,h⟩ hu (by rw [h₁];simp [lifted])
    exact support_right ⟨hv.1,hu⟩ h
  rw [h₁,lifted] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ hw]

end Zolotarev.Book
