module
public import Zolotarev.Book.PhasePower
public import Zolotarev.Book.AllPowers
@[expose] public section

/-! Recover the complex inequality. The difference of the two squared
radii is exactly 1−t. The proof never divides by the normalized modulus. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

lemma wave_identity {w t T r y : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (he : r^2*w^2 = w^2+t^2) :
    (w*T-w*r*y/2)^2-‖wave w t (1/2) (↑y*z)‖^2 =
      w^2*T^2-(w^2*(r*y*T)+(1-y)*(1-(1-t)*y)+y*(2*waveError w (1/2) (1-t/2) z)) := by
  rw [wave_sq _ _ _ _ hz,show (1:ℝ)-1/2*t = 1-t/2 by ring]
  linear_combination y^2/4*he

namespace Band
variable (a : Band)

lemma recover {z : ℂ} {y P : ℝ} (hz : ‖z‖ = 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : a.p.T ≤ P)
    (h : a.x*(a.p.R*y*P)+(1-y)*(1-a.p.L*y)+y*(2*waveError a.w (1/2) a.p.k z) ≤
      a.x*P^2) : loss a.w a.p.t (1/2) (↑y*z) ≤ a.w*P := by
  have ht0 : 0 ≤ P := (div_nonneg a.R0 (by norm_num : (0:ℝ) ≤ 2)).trans (a.R_T.trans ht)
  have he : side a.w a.p.t (1/2)*y = a.w*R a.w*y/2 := by
    change (1-1/2)*arm a.w*y = _
    rw [a.arm_eq]
    ring
  rw [loss_at _ _ _ hy.1 hz,he,← le_sub_iff_add_le]
  have hl : 0 ≤ a.w*P-a.w*R a.w*y/2 := by
    have hu := mul_le_of_le_one_right a.R0 hy.2
    have hh : R a.w*y/2 ≤ P := by linarith only [hu,a.R_T,ht]
    linarith only [mul_le_mul_of_nonneg_left hh a.w0.le]
  apply le_of_sq_le_sq _ hl
  have hd := wave_identity (T := P) (y := y) hz a.R_sq
  rw [← a.p.k_eq] at hd
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.R_le hy.1) ht0) a.x0.le
  unfold x Point.L at h
  unfold x at hr
  linarith only [hr,hd,h]

end Band
namespace Band.Angle
variable {a : Band} {z : ℂ} (h : a.Angle z)
include h

theorem frozen {m : ℕ} {s : ℝ} (hs : s = m*a.u) :
    loss a.w a.p.t (1/2) (↑(a.q^(2+m))*z^(2+m)) ≤ a.w*(a.p.T+s*a.p.f) := by
  have hn : 2 ≤ 2+m := by omega
  have hp := a.step.powers_expanded a.q_mem a.q_sq hs
  change a.q^m*(a.p.R*a.Y*(a.p.T+s*a.p.f)+(2*a.p.u+s)*(a.p.U+(2*a.p.u+s)*a.p.V)+a.p.tail)
    +(1-a.Y*a.q^m)*(1-a.p.L*(a.Y*a.q^m))/a.x ≤ (a.p.T+s*a.p.f)^2 at hp
  have hs0 : 0 ≤ s := by rw [hs];exact mul_nonneg (Nat.cast_nonneg _) a.u0.le
  have hv : ((2+m:ℕ):ℝ)*a.u ≤ 2*a.p.u+s := by
    rw [hs]
    push_cast
    linarith only [a.up]
  have hq := pow_nonneg a.q_mem.1 m
  have hc := mul_le_mul_of_nonneg_left (h.phase hn hv) hq
  apply a.recover (Power.pow_unit h.unit _)
    ⟨pow_nonneg a.q_mem.1 _,pow_le_one₀ a.q_mem.1 a.q_mem.2⟩
    (le_add_of_nonneg_right (mul_nonneg hs0 a.p.f0))
  rw [pow_add a.q,a.q_sq]
  have he := mul_le_mul_of_nonneg_left hp a.x0.le
  rw [mul_add,mul_div_cancel₀ _ a.x0.ne'] at he
  linarith only [he,hc]

theorem bound {n : ℕ} (hn : 2 ≤ n) {l : ℝ} (hl : 1/2 ≤ l) :
    loss a.w a.p.t l (↑(a.q^n)*z^n) ≤ a.w*(a.T+((n:ℝ)-2)*a.u*a.p.f) := by
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hn
  rw [he]
  refine (loss_anti _ _ hl _).trans ((h.frozen (m:=m) (s:=((↑(2+m:ℕ):ℝ)-2)*a.u) ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left a.T_le _) a.w0.le))
  push_cast
  ring

end Band.Angle

end Zolotarev.Book
