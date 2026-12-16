module
public import Zolotarev.Book.Phase
@[expose] public section

/-! Bound the phase by a quadratic in n and by the maximum over the
unit circle. The same convex combination works for all powers. -/
noncomputable section
namespace Zolotarev.Book.Band
open Real Direct
variable {a : Band} {z : ℂ} (h : a.Angle z) {n : ℕ}

namespace Angle
include h

lemma phase_raw (hn : 2 ≤ n) :
    2*waveError a.w (1/2) a.p.k (z^n) ≤
      a.w*n*|z.im| *z.re+a.p.k*n^2*z.im^2 := by
  have ha : 0 ≤ a.w/2 := by linarith [a.w0]
  have hw : a.w/2 ≤ 2*a.p.k := by linarith [a.hw.2,a.p.k0,pi_lt_four]
  have he := Power.pair h.unit h.right ha a.p.k_pos.le hw n hn
  have hi := mul_le_mul_of_nonneg_left (neg_le_abs (z^n).im) a.w0.le
  unfold waveError
  linarith only [he,hi]

lemma phase_base (hn : 2 ≤ n) :
    a.d^2*(2*waveError a.w (1/2) a.p.k (z^n)) ≤
      a.w^2*a.S^2*((n*a.u)*a.p.A*a.p.J+a.p.k*(n*a.u)^2*a.p.J^2) := by
  have hr := mul_le_mul h.hA h.hJ (mul_nonneg a.d0 (abs_nonneg _))
    (mul_nonneg a.S0.le a.p.A_nonneg)
  have hi := pow_le_pow_left₀ (mul_nonneg a.d0 (abs_nonneg _)) h.hJ 2
  rw [mul_pow a.d,sq_abs] at hi
  have h₁ := mul_le_mul_of_nonneg_left hr (mul_nonneg a.w0.le (Nat.cast_nonneg n))
  have h₂ := mul_le_mul_of_nonneg_left hi (mul_nonneg a.p.k_pos.le (sq_nonneg (n:ℝ)))
  have he := mul_le_mul_of_nonneg_left (h.phase_raw hn) (sq_nonneg a.d)
  linarith only [he,h₁,h₂]

lemma phase_main (hn : 2 ≤ n) {v : ℝ} (hv : n*a.u ≤ v) :
    (1-a.p.t^5)*a.Y*(2*waveError a.w (1/2) a.p.k (z^n)) ≤
      a.x*v*(a.p.U+v*a.p.V) := by
  have hnu := mul_nonneg (Nat.cast_nonneg n) a.u0.le
  have h₀ : a.Y = exp a.u*a.d^2 := a.Y_eq
  have hs : a.Y*(2*waveError a.w (1/2) a.p.k (z^n)) ≤
      a.x*a.V*((n*a.u)*a.p.A*a.p.J+a.p.k*(n*a.u)^2*a.p.J^2) := by
    rw [h₀,x,V]
    linarith only [mul_le_mul_of_nonneg_left (h.phase_base hn) (exp_pos a.u).le]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv a.p.A_nonneg) a.p.J0
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnu hv 2) a.p.k_pos.le) (sq_nonneg a.p.J)
  have h₃ := mul_le_mul a.V_le (add_le_add h₁ h₂)
    (add_nonneg (mul_nonneg (mul_nonneg hnu a.p.A_nonneg) a.p.J0)
      (mul_nonneg (mul_nonneg a.p.k_pos.le (sq_nonneg _)) (sq_nonneg _))) a.W0
  rw [mul_assoc a.x a.V] at hs
  have h₄ := mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left h₃ a.x0.le)) a.p.transition
  unfold Point.U Point.V
  linarith only [h₄]


lemma phase_high (n : ℕ) :
    a.p.t^5*a.Y*(2*waveError a.w (1/2) a.p.k (z^n)) ≤ a.x*a.p.tail := by
  have ht := pow_nonneg a.p.t0.le 5
  have he := wave_cap (Power.pow_unit h.unit n) a.w a.p.k
  have hc : 2*waveError a.w (1/2) a.p.k (z^n) ≤ (1+a.p.k)^2+a.p.xp/4 := by
    have hu : a.w^2 ≤ a.p.xp := a.xp
    linarith only [hu,he]
  have hs := mul_le_mul_of_nonneg_left hc (mul_nonneg ht a.Y0)
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a.Y_le ht) (show 0 ≤ (1+a.p.k)^2+a.p.xp/4 by
      have := a.p.xp0
      positivity)
  have hj : a.p.xm*a.p.tail = a.p.t^5*a.p.Y*((1+a.p.k)^2+a.p.xp/4) := by
    have := a.p.xm0
    rw [Point.tail,← mul_assoc,mul_div_cancel₀ _ this.ne']
    rw [show ratio 1 4 = 1/4 by norm_num [ratio]]
    ring
  exact ((hs.trans hv).trans_eq hj.symm).trans
    (mul_le_mul_of_nonneg_right a.xm (a.p.tail_nonneg a.W0))

theorem phase (hn : 2 ≤ n) {v : ℝ} (hv : n*a.u ≤ v) :
    a.Y*(2*waveError a.w (1/2) a.p.k (z^n)) ≤
      a.x*(v*(a.p.U+v*a.p.V)+a.p.tail) := by
  linarith only [h.phase_high n,h.phase_main hn hv]

end Angle

end Zolotarev.Book.Band
