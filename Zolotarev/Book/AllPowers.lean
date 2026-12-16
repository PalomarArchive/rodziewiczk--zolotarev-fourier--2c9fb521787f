module
public import Zolotarev.Book.Shift
public import Zolotarev.Book.Damping
@[expose] public section

/-! Recover the power on the full half-band. All formulas are regular when
the modulus vanishes, since we keep the power q^m instead of dividing by q². -/
noncomputable section
namespace Zolotarev.Book.Step
open Set
variable {p : Point} (s : Step p)

lemma residual_id {q : ℝ} (he : q^2 = s.Y) (z : ℝ) :
    (1-p.Ym*z)*(1-p.L*(p.Ym*z))/p.xm ≤
      p.I-z*p.H+(p.L*p.Ym/p.xm)*(q*(1-z))^2 := by
  rw [mul_pow q,he]
  have h := mul_le_mul_of_nonneg_right s.hy (sq_nonneg (1-z))
  have hh := mul_le_mul_of_nonneg_left h (div_nonneg (mul_nonneg p.L0 p.Ym0) p.xm0.le)
  unfold Point.I Point.H
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem powers {m : ℕ} {q v : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (he : q^2 = s.Y)
    (hv : v = m*(p.α*s.x)) :
    q^m*p.Z v + (1-s.Y*q^m)*(1-p.L*(s.Y*q^m))/s.x ≤ (p.T+v*p.f)^2 := by
  have hx := s.x0
  have ha := p.α0
  have h0 : 0 ≤ v := by rw [hv];positivity
  have h1 : 0 < 1+s.a*v := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg s.a0 h0)
  have hc : s.a*v = m*(1-q^2)/2 := by
    rw [hv,he,a]
    field_simp
  obtain ⟨hl,hu⟩ := power_cost hq m hc
  have hr := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (p.H_le_Z s.hw (s.hy.trans s.hy') h0))
  have hk := mul_le_mul_of_nonneg_left hu
    (div_nonneg (mul_nonneg p.L0 p.Ym0) p.xm0.le)
  have hd : q^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hq.1 _,pow_le_one₀ hq.1 hq.2⟩
  have hh := (s.residual_le hd).trans (s.residual_id he _)
  apply le_of_mul_le_mul_left _ h1
  linarith only [s.cubic h0,hr,hk,mul_le_mul_of_nonneg_left hh h1.le]

theorem powers_expanded {m : ℕ} {q v : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (he : q^2 = s.Y) (hv : v = m*(p.α*s.x)) :
    q^m*(p.R*s.Y*(p.T+v*p.f)+(2*p.u+v)*(p.U+(2*p.u+v)*p.V)+p.tail)
      +(1-s.Y*q^m)*(1-p.L*(s.Y*q^m))/s.x ≤ (p.T+v*p.f)^2 := by
  have hv0 : 0 ≤ v := by rw [hv];have := p.α0;have := s.x0;positivity
  refine le_trans (add_le_add_left ?_ _) (s.powers hq he hv)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.1 _)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.hy' p.R_pos.le)
    (add_nonneg p.T_pos.le (mul_nonneg hv0 p.f0))
  unfold Point.Z Point.Z0 Point.Z1
  linarith only [h]

end Zolotarev.Book.Step
