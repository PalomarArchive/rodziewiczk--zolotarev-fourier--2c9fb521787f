module
public import Zolotarev.Book.Turn
@[expose] public section

/-! The loss is decreasing in the weight. Lower it until both vectors
have the same length. The change in the second modulus absorbs the
whole radial cost, so only one rotation is needed. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

lemma shrink_eq {z : ℂ} {y : ℝ} (hz : ‖z‖ = 1) (hy : 0 ≤ y) (c w : ℝ) :
    loss w (freq w) (c/2) (↑y*z) =
      distAt y z (c*w) (c*freq w)+(1-c/2)*arm w*y := by
  rw [loss_at _ _ _ hy hz,distAt,wave,wave,side,arm,
    show w*(c/2) = c*w*(1/2) by ring,show c/2*freq w = 1/2*(c*freq w) by ring]

lemma half_eq {z : ℂ} {y : ℝ} (hz : ‖z‖ = 1) (hy : 0 ≤ y) (w : ℝ) :
    loss w (freq w) (1/2) (↑y*z) = distAt y z w (freq w) + arm w*y/2 := by
  rw [loss_at _ _ _ hy hz,distAt,side,arm]
  ring

theorem rotation {z : ℂ} {y u w : ℝ} (hz : ‖z‖ = 1) (hi : z.im ≤ 0)
    (hy : y ∈ Icc (0:ℝ) 1) (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ π/2) :
    loss w (freq w) (1/2) (↑y*z) ≤
      loss u (freq u) (1/2) (↑y*z) + (arm w-arm u) := by
  let c := arm u/arm w
  have hp := (hu.trans_le huw).trans_le (arm_ge w)
  have he : c*arm w = arm u := div_mul_cancel₀ _ hp.ne'
  have hc : c ≤ 1 := (div_le_one hp).mpr (arm_mono hu huw hw)
  have hf : (c*w)^2+(c*freq w)^2 = arm u^2 := by
    rw [mul_pow,mul_pow,← mul_add,← arm_sq,← mul_pow,he]
  have ht := turn hz hi hy hu.le (freq_pos ⟨hu,huw.trans hw⟩).le
    (shrink_horizontal hu huw hw) (shrink_vertical hu huw hw) hf
    (arm_sq u).symm (sub_nonneg.mpr (arm_mono hu huw hw)) (shrink_gap hu huw hw)
  refine (loss_anti _ _ (by linarith only [hc] : c/2 ≤ 1/2) _).trans ?_
  rw [shrink_eq hz hy.1,half_eq hz hy.1]
  linarith only [ht,congrArg (fun x : ℝ => x*y) he]

end Zolotarev.Book
