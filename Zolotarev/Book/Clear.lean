module
public import Zolotarev.Book.Point
public import Zolotarev.Book.Signs
@[expose] public section

/-! Restore the positive denominators and the factored row at t = 0. -/
noncomputable section
namespace Zolotarev.Book.Point
variable (p : Point)

private def cU := (1-p.t^5)*p.W*p.A*p.b
private def cV := (1-p.t^5)*p.W*p.k*p.b^2
private def cX := p.r^2*p.R*p.Y
private def row := 4*p.t^3*81*p.α^2*slack ratio p.b*p.L^26
private def factor := 4*p.t^3*p.r^3*p.α*p.D

private lemma cU_eq : p.cU = p.r*p.U := by
  have := p.r0
  unfold cU U J
  field_simp

private lemma cV_eq : p.cV = p.r^2*p.V := by
  have := p.r0
  unfold cV V J
  field_simp

lemma F0_nonneg : 0 ≤ p.F0 := by
  have h := (signs p.hb p.tc).1
  change 0 ≤ p.t*(p.r^2*p.T^2-p.cX*p.T-2*p.u*(p.r*p.cU+2*p.u*p.cV)
    -p.r*p.t^4*p.Y*((1+p.k)^2+ratio 1 4*p.xp))-p.r*(1-p.Ym)*(1-p.L*p.Ym) at h
  have := p.r0
  have := p.t0
  apply nonneg_of_mul_nonneg_right _ (show 0 < p.t*p.r^2 by positivity)
  rw [cU_eq,cV_eq] at h
  convert h using 1
  unfold F0 Z0 C tail xm cX
  field_simp
  ring

private lemma coeff1 :
    (expressions p.b p.t).2.1 = p.factor*p.A0-p.row := by
  change (4*p.t^3*p.D*(2*p.r^2*p.T*p.f-p.cX*p.f-p.r*p.cU-4*p.u*p.cV)
    +2*p.t*p.r*(1-p.Y)*(p.t*(p.r*p.T^2-1)-(1-p.Ym^2)*p.L))*p.r*p.α-p.row = _
  rw [cU_eq,cV_eq]
  have := p.t0
  have := p.r0
  have := p.D0
  unfold A0 factor Z1 a I cX xm L
  field_simp
  ring

private lemma coeff2 :
    (expressions p.b p.t).2.2.1 = p.factor*p.B0-p.row*(2*p.b*ratio 1 3+slack ratio p.b) := by
  change (4*p.t^3*p.D*(p.r^2*p.f^2-p.cV)+4*p.t^2*p.r^2*(1-p.Y)*p.f*p.T)*p.r*p.α-
    p.rp*p.Ym*p.L*(1-p.Ym)^2-p.row*(2*p.b*ratio 1 3+slack ratio p.b) = _
  rw [cV_eq]
  have := p.t0
  have := p.r0
  have := p.rp0
  have := p.α0
  unfold B0 factor a ap xm D
  field_simp
  ring

private lemma coeff3 :
    (expressions p.b p.t).2.2.2 = p.factor*(p.a*p.f^2) := by
  change 2*p.t^2*p.r^3*p.α*(1-p.Y)*p.f^2 = _
  have := p.t0
  have := p.D0
  unfold factor a
  field_simp
  ring

lemma quadratic (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ p.A0+s*p.B0+s^2*(p.a*p.f^2) := by
  have h := (signs p.hb p.tc).2 s hs
  rw [coeff1,coeff2,coeff3] at h
  have := p.t0
  have := p.α0
  have := p.r0
  have := p.D0
  have hp : 0 < p.factor := by unfold factor; positivity
  have hr : 0 ≤ p.row := by norm_num [row,slack,ratio]; positivity
  have ht : 0 ≤ 2*p.b*ratio 1 3+slack ratio p.b := by
    have := p.b0
    norm_num [slack,ratio]
    positivity
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [h,hr,mul_nonneg hs (mul_nonneg hr ht)]

end Zolotarev.Book.Point
