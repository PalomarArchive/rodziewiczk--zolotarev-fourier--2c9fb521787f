module
public import Zolotarev.Book.Step
@[expose] public section

/-! The constant term pays for the loss at m = 0. For the other powers
we use a single quadratic evaluated at the real increment v. -/
noncomputable section
namespace Zolotarev.Book.Step
variable {p : Point} (s : Step p)

theorem cubic {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ (1+s.a*v)*((p.T+v*p.f)^2-p.I)-p.Z v+p.H
      -(p.L*p.Ym/p.xm)*(s.a*v)^2 := by
  have ht := le_add_of_nonneg_right (a:=p.T) (mul_nonneg hv p.f0)
  have he : 0 ≤ (p.T+v*p.f)^2-p.I :=
    sub_nonneg.mpr ((p.T_sq s.hw (s.hy.trans s.hy')).trans (by nlinarith only [p.T_pos,ht]))
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.a_ge hv) he
  have ha : (s.a*v)^2 ≤ (p.ap*v)^2 := by
    have := mul_le_mul_of_nonneg_right s.a_le hv
    nlinarith only [this,mul_nonneg s.a0 hv]
  have hc := mul_le_mul_of_nonneg_left ha
    (div_nonneg (mul_nonneg p.L0 p.Ym0) p.xm0.le)
  have hd := add_nonneg p.F0_nonneg (mul_nonneg hv (p.quadratic v hv))
  unfold Point.F0 Point.A0 Point.B0 at hd
  unfold Point.Z
  simp only [div_eq_mul_inv] at hc hd ⊢
  linarith only [hf,hc,hd,p.add_cost]

end Zolotarev.Book.Step
