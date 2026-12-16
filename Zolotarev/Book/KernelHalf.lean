module
public import Zolotarev.Book.Replacement
public import Zolotarev.Direct.BasicKernel
@[expose] public section

/-! The estimates of w|K| and |K(π-w)| in the same frequency variable. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct BerryEsseen

variable {w : ℝ}

lemma left_kernel (hw : w ∈ Ioo 0 (π/2)) :
    w*‖prawitzKernelK2 (w/π)‖ ≤ 33/32 := by
  have he := kernel_left (div_pos hw.1 pi_pos)
  rw [mul_div_cancel₀ _ pi_pos.ne'] at he
  have hh := congrArg (fun z : ℂ => ‖z‖^2) he
  simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw.1] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hh,Complex.sq_norm,Complex.normSq_apply]
  simpa only [sq] using left_weight ⟨hw.1,hw.2.le⟩

lemma high_kernel (hw : w ∈ Ioo 0 (π/2)) :
    ‖prawitzKernelK2 (1-w/π)‖ ≤ reflectWeight (w/p₀) := by
  have he := kernel_right (div_pos hw.1 pi_pos)
  rw [mul_div_cancel₀ _ pi_pos.ne',side,sub_sub_cancel] at he
  have hh : ‖prawitzKernelK2 (1-w/π)‖ = w/π*R w := by
    apply mul_left_cancel₀ hw.1.ne'
    rw [he,R,← mul_div_assoc,mul_div_cancel₀ _ hw.1.ne',arm]
  rw [hh]
  exact (reflected ⟨hw.1,hw.2.le⟩).trans
    (mirror_mono (div_nonneg hw.1.le pi_pos.le) (div_nonneg hw.1.le p₀_pos.le)
      (div_le_div_of_nonneg_left hw.1.le p₀_pos p₀_le))

def jointFold (w g : ℝ) (x y : ℂ) :=
  ‖prawitzKernelK2 (w/π)*x-Complex.I*↑(g/w)‖+‖prawitzKernelK2 (1-w/π)‖*‖y‖

lemma jointFold_le (w g : ℝ) (x y z : ℂ) :
    jointFold w g x y ≤ folded (w/π) g z +
      ‖prawitzKernelK2 (w/π)‖*‖x-z‖+‖prawitzKernelK2 (1-w/π)‖*(‖y‖-‖z‖) := by
  let k := prawitzKernelK2 (w/π)
  let a := Complex.I*↑(g/w)
  have he := norm_add_le (k*z-a) (k*(x-z))
  rw [show k*z-a+k*(x-z) = k*x-a by ring,Complex.norm_mul] at he
  rw [jointFold,folded,mul_div_cancel₀ _ pi_pos.ne']
  unfold k a at he
  linarith only [he]

namespace Law
variable (s : Law) {n : ℕ}

lemma folded_model (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    folded (w/π) (heat (s.T n) w) (s.model w^n) ≤
      (s.τ*charge |s.bias| n (s.τ*w) + (R w - s.τ*R (s.τ*w)))*heat (s.T n) w := by
  have hu := mul_pos s.tau_range.1 hw.1
  have hl : 1/2 ≤ 1-w/π := by
    have hh : w/π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith only [hw.2])
    linarith
  have hm := move_coin s.bias_le hn hu (mul_le_of_le_one_left hw.1.le s.tau_range.2)
    hw.2.le hl
  have hh := heat_pos (s.T n) w
  have he : (↑(heat (s.T n) w):ℂ)*scaled s.bias (s.τ*w) n = s.model w^n := by
    rw [heat_eq (s.heat_scale n),scaled_eq,model]
  have hx := folded_eq (div_pos hw.1 pi_pos) hh he
  rw [mul_div_cancel₀ _ pi_pos.ne'] at hx
  apply le_of_mul_le_mul_left _ hw.1
  rw [hx]
  refine (mul_le_mul_of_nonneg_left hm hh.le).trans (le_of_eq ?_)
  rw [show arm w = w*R w by rw [R,mul_div_cancel₀ _ hw.1.ne'],
    show arm (s.τ*w) = s.τ*w*R (s.τ*w) by rw [R,mul_div_cancel₀ _ hu.ne']]
  ring

end Law
end Zolotarev.Book
