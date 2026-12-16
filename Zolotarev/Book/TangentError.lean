module
public import Zolotarev.Book.Midpoint
@[expose] public section

/-! On [0,1/2] the corrected argument z+J(z) reduces to (2+6z²)/7.
It is increasing, so the pair distance can be replaced by the sum of magnitudes. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

def correction (z : ℝ) := if z ≤ 1/2 then (1-2*z)*(2-3*z)/7 else 0

lemma corrected_left {z : ℝ} (hz : z ≤ 1/2) :
    z + correction z = (2+6*z^2)/7 := by
  rw [correction,ite_eq_left hz]
  ring

lemma corrected_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x + correction x ≤ y + correction y := by
  by_cases hy : y ≤ 1/2
  · rw [corrected_left hy,corrected_left (hxy.trans hy)]
    linarith only [pow_le_pow_left₀ hx hxy 2]
  rw [show correction y = 0 by rw [correction,ite_eq_right hy],add_zero]
  by_cases ht : x ≤ 1/2
  · rw [corrected_left ht]
    linarith only [pow_le_pow_left₀ hx ht 2,hy]
  rw [correction,ite_eq_right ht,add_zero]
  exact hxy

lemma midpoint_left {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/2)) :
    1-(2+6*z^2)/7 ≤ liftRatio (π/2) z := by
  let f (x : ℝ) := liftRatio (π/2) x + (2+6*x^2)/7
  have hc : Continuous f := by
    have := lift_cont (π/2)
    unfold f
    fun_prop
  have he : f (1/2) = 1 := by unfold f;rw [quarter_ratio];norm_num
  suffices hh : f (1/2) ≤ f z by rw [he] at hh;unfold f at hh;linarith
  apply interior_ge hz.2 hc.continuousOn
  intro x hx
  have hh : x ∈ Ioc (0:ℝ) (1/2) := ⟨hz.1.trans_lt hx.1,hx.2.le⟩
  have h : x ∈ Ioc (0:ℝ) 1 := ⟨hh.1,by linarith [hh.2]⟩
  refine ⟨_,(lift_deriv middle_mem h).add
    ((((hasDerivAt_pow 2 x).const_mul 6).const_add 2).div_const 7),?_⟩
  norm_num
  linarith only [midpoint_fall hh]

lemma midpoint_bound {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    1-(z+correction z) ≤ liftRatio (π/2) z := by
  by_cases hu : z ≤ 1/2
  · rw [corrected_left hu]
    exact midpoint_left ⟨hz.1,hu⟩
  rw [correction,ite_eq_right hu,add_zero]
  exact midpoint_right ⟨(lt_of_not_ge hu).le,hz.2⟩

theorem corrected_tangent {v z y : ℝ} (hv : v ∈ Icc (π/2) π)
    (hz : 0 ≤ z) (hy : z ≤ y) :
    shape v + v*fall v*(1-(y+correction y)) ≤ shape (v*z) := by
  rcases hv.2.eq_or_lt with he|hu
  · rw [he,fall_pi,shape_pi,mul_zero,zero_mul,add_zero]
    exact shape_nonneg _
  have h : v ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hv.1,hu⟩
  have hp := mul_pos h.1 (fall_pos h)
  have hc := mul_le_mul_of_nonneg_left (corrected_mono hz hy) hp.le
  rcases le_total z 1 with hl|hl
  · have hh := (midpoint_bound ⟨hz,hl⟩).trans (lift_minimum ⟨hv.1,hu⟩ ⟨hz,hl⟩)
    rw [liftRatio,le_div_iff₀ hp] at hh
    linarith only [hh,hc]
  have hw : v ≤ v*z := le_mul_of_one_le_right h.1.le hl
  have he := support_right ⟨hv.1,hu⟩ hw
  unfold lifted at he
  rw [correction,ite_eq_right (by linarith : ¬ y ≤ 1/2)]
  linarith only [he,mul_le_mul_of_nonneg_left hy hp.le]

end Zolotarev.Book
