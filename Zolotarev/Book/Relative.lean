module
public import Zolotarev.Book.TangentSupport
@[expose] public section

/-! Compare all relative tangent errors with the one at π/2. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

def liftRatio (v z : ℝ) := (shape (v*z)-shape v)/(v*fall v)

variable {u v w z : ℝ}

lemma product_lobe (hv : v ∈ Ioo 0 π) (hz : z ∈ Ioc (0:ℝ) 1) : v*z ∈ Ioo 0 π :=
  ⟨mul_pos hv.1 hz.1,(mul_le_of_le_one_right hv.1.le hz.2).trans_lt hv.2⟩

lemma relative_fall (hu : 0 < u) (huv : u ≤ v) (hv : v < π) (hz : z ∈ Ioc (0:ℝ) 1) :
    fall (u*z)/fall u ≤ fall (v*z)/fall v := by
  apply onSegment (f:=fun x => fall (x*z)/fall x) huv
  intro w hw
  have hh : w ∈ Ioo 0 π := ⟨hu.trans_le hw.1,hw.2.trans_lt hv⟩
  have hm := product_lobe hh hz
  have hl := elasticity_anti hm hh (mul_le_of_le_one_right hh.1.le hz.2)
  have he := (fall_deriv hm).comp w ((hasDerivAt_id' w).mul_const z)
  refine ⟨_,he.fun_div (fall_deriv hh) (fall_pos hh).ne',?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have hp := hh.1
  have hq := hz.1
  simp only [Function.comp_apply,one_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl
    (mul_nonneg (fall_pos hm).le (fall_pos hh).le)]

lemma lift_cont (v : ℝ) : Continuous (liftRatio v) :=
  ((shape_cont.comp (continuous_const.mul continuous_id')).sub continuous_const).div_const _

lemma lift_deriv (hv : v ∈ Ioo 0 π) (hz : z ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (liftRatio v) (-(fall (v*z)/fall v)) z := by
  have hd := (shape_deriv (product_lobe hv hz)).comp z ((hasDerivAt_id' z).const_mul v)
  convert (hd.sub_const (shape v)).div_const (v*fall v) using 1
  · rfl
  have hp := hv.1
  field_simp

lemma lift_minimum (hv : v ∈ Ico (π/2) π) (hz : z ∈ Icc (0:ℝ) 1) :
    liftRatio (π/2) z ≤ liftRatio v z := by
  let f (x : ℝ) := liftRatio v x - liftRatio (π/2) x
  have he : f 1 = 0 := by simp [f,liftRatio]
  have h : v ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hv.1,hv.2⟩
  apply sub_nonneg.mp
  rw [← he]
  apply interior_ge (f:=f) hz.2 ((lift_cont v).sub (lift_cont (π/2))).continuousOn
  intro w hw
  have hh : w ∈ Ioc (0:ℝ) 1 := ⟨hz.1.trans_lt hw.1,hw.2.le⟩
  exact ⟨_,(lift_deriv h hh).sub (lift_deriv middle_mem hh),
    sub_nonpos.mpr (neg_le_neg (relative_fall middle_mem.1 hv.1 hv.2 hh))⟩

end Zolotarev.Book
