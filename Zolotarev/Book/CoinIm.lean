module
public import Zolotarev.Book.CoinRe
@[expose] public section

/-! The imaginary part from sin(bw) ≤ bw and a single primitive. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

def imGap (b w : ℝ) :=
  (1-b^2)*b*(sin w-w*cos w)+(coin b w).im

lemma imGap_deriv (b w : ℝ) :
    HasDerivAt (imGap b)
      ((1-b^2)*(sin w*(b*w-sin (b*w)))) w := by
  have h := (hasDerivAt_sin w).sub ((hasDerivAt_id' w).mul (hasDerivAt_cos w))
  convert (h.const_mul ((1-b^2)*b)).add (dcoin_im b w) using 1
  · rfl
  norm_num
  ring

namespace Band
variable (a : Band)

lemma im_nonpos : (coin a.b a.w).im ≤ 0 := by
  have h := onSegment (f := fun x => -(coin a.b x).im) a.w0.le (by
    intro w hw
    have hc : w ∈ Icc 0 (π/2) := ⟨hw.1,hw.2.trans a.wc.2⟩
    refine ⟨_,(dcoin_im a.b w).neg,?_⟩
    have := sin_nat hc
    have := sin_nat (arg_mem a.b01 hc)
    have : 0 < 1-a.b^2 := a.p.α0
    simp only [neg_mul,neg_neg]
    positivity)
  simpa [coin] using h

lemma im_raw : |(coin a.b a.w).im| ≤
    a.p.α*a.b*(sin a.w-a.w*cos a.w) := by
  have h := onSegment (f := imGap a.b) a.w0.le (by
    intro w hw
    refine ⟨_,imGap_deriv a.b w,?_⟩
    apply mul_nonneg (show 0 ≤ 1-a.b^2 from a.p.α0.le)
    exact mul_nonneg (sin_nat ⟨hw.1,hw.2.trans a.wc.2⟩)
      (sub_nonneg.mpr (Real.sin_le (mul_nonneg a.hb.1 hw.1))))
  rw [show imGap a.b 0 = 0 by simp [imGap,coin],imGap] at h
  rw [abs_of_nonpos a.im_nonpos]
  exact neg_le_iff_add_nonneg.mpr h

lemma im_aux : a.b*a.p.t ≤ a.x*a.p.J := by
  change _ ≤ a.x*(a.b/a.p.r)
  rw [← mul_div_assoc,le_div_iff₀ a.p.r0]
  have h := mul_le_mul_of_nonneg_left a.xm a.hb.1
  unfold Point.xm at h
  linarith only [h]

theorem im_le : |(coin a.b a.w).im| ≤ a.u*a.w*(a.S*a.p.J) := by
  apply a.im_raw.trans
  rw [sin_eq a.w0,cos_eq a.wc]
  change a.p.α*a.b*(a.w*a.S-a.w*((1-a.p.t)*a.S)) ≤
    a.p.α*a.w^2*a.w*(a.S*a.p.J)
  have he := mul_le_mul_of_nonneg_left a.im_aux
    (mul_nonneg (mul_nonneg a.p.α0.le a.w0.le) a.S0.le)
  unfold x at he
  linarith only [he]

end Band
end Zolotarev.Book
