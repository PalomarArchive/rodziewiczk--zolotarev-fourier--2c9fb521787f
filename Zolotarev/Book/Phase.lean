module
public import Zolotarev.Book.CoinIm
public import Zolotarev.Book.Arm
@[expose] public section

/-! A choice of phase is harmless even when the characteristic function
vanishes. Every phase term comes with at least two factors of its modulus. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

def normal (b w : ℝ) := exp (-((1-b^2)*w^2)/2)
lemma normal_pos (b w : ℝ) : 0 < normal b w := exp_pos _

namespace Band
variable (a : Band)
def d := ‖coin a.b a.w‖
def q := a.d / normal a.b a.w

lemma d0 : 0 ≤ a.d := norm_nonneg _
lemma q_sq : a.q^2 = a.Y := by
  rw [q,normal,div_pow,← Real.exp_nat_mul,a.Y_eq]
  have he : (↑(2:ℕ):ℝ)*(-((1-a.b^2)*a.w^2)/2) = -a.u := by
    change _ = -((1-a.b^2)*a.w^2)
    norm_num
    ring
  rw [he,exp_neg,div_inv_eq_mul,mul_comm]
  rfl

lemma q_mem : a.q ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg a.d0 (normal_pos _ _).le,?_⟩
  nlinarith only [a.q_sq,a.Y_le.trans a.p.Y_le]

lemma d_le : a.d ≤ normal a.b a.w := by
  have he := (div_le_iff₀ (normal_pos a.b a.w)).mp a.q_mem.2
  simpa only [one_mul] using he

structure Angle (z : ℂ) : Prop where
  unit : ‖z‖ = 1
  right : 0 ≤ z.re
  hA : a.d*z.re ≤ a.S*a.p.A
  hJ : a.d*|z.im| ≤ a.u*a.w*(a.S*a.p.J)

lemma angle_exists : ∃ z : ℂ, a.Angle z ∧ (a.d:ℂ)*z = coin a.b a.w := by
  by_cases he : a.d = 0
  · have hc : coin a.b a.w = 0 := norm_eq_zero.mp he
    have hr := a.re_le
    have hi := a.im_le
    rw [hc,Complex.zero_re] at hr
    rw [hc,Complex.zero_im,abs_zero] at hi
    exact ⟨1,⟨norm_one,by simp,by simpa [he] using hr,by simpa [he] using hi⟩,by simp [hc,he]⟩
  have hp := a.d0.lt_of_ne (Ne.symm he)
  let z := coin a.b a.w/(a.d:ℂ)
  have heq : (a.d:ℂ)*z = coin a.b a.w :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [Complex.norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact div_self he
  have hr : a.d*z.re = (coin a.b a.w).re := by
    rw [← heq,Complex.re_ofReal_mul]
  have hi : a.d*|z.im| = |(coin a.b a.w).im| := by
    rw [← heq,Complex.im_ofReal_mul,abs_mul,abs_of_pos hp]
  exact ⟨z,⟨hz,nonneg_of_mul_nonneg_right (a.re0.trans_eq hr.symm) hp,
    hr.le.trans a.re_le,hi.le.trans a.im_le⟩,heq⟩

end Band

lemma wave_cap {z : ℂ} (hz : ‖z‖ = 1) (w k : ℝ) :
    2*waveError w (1/2) k z ≤ (1+k)^2+w^2/4 := by
  unfold waveError
  linarith only [Power.circle hz,sq_nonneg (z.re+k),sq_nonneg (z.im+w/2)]

end Zolotarev.Book
