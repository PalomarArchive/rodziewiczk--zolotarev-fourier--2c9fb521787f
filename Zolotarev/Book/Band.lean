module
public import Zolotarev.Book.Cubics
public import Zolotarev.Book.Primitive
public import Zolotarev.Book.Costs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

/-! A point of the half-band determines the two real variables of the
polynomial tests. We also evaluate the primitive at the actual frequency. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

structure Band where
  b : ℝ
  w : ℝ
  hb : b ∈ Icc (0:ℝ) (1/3)
  hw : w ∈ Ioc 0 (π/2)

namespace Band
variable (a : Band)
def p : Point := ⟨a.b,freq a.w,a.hb,freq_pos a.hw,(freq_range (Ioc_subset_Icc_self a.hw)).2⟩
def x := a.w^2
def u := a.p.α*a.x
def S := sinc a.w
def V := exp a.u*a.S^2
def Y := a.V*(a.p.L^2+a.b^2*a.x)
def T := a.p.c+(2*a.u-1)*a.p.f-speed a.w*a.p.df

lemma w0 : 0 < a.w := a.hw.1
lemma wc : a.w ∈ Icc 0 (π/2) := Ioc_subset_Icc_self a.hw
lemma S0 : 0 < a.S := sinc_positive a.wc
lemma V0 : 0 < a.V := mul_pos (exp_pos _) (pow_pos a.S0 _)
lemma Y0 : 0 ≤ a.Y := mul_nonneg a.V0.le
  (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
lemma xm : a.p.xm ≤ a.x := freq_lower a.wc
lemma xp : a.x ≤ a.p.xp := freq_upper a.wc
lemma x0 : 0 < a.x := pow_pos a.w0 _
lemma x3 : a.x ≤ 3*a.p.t := by
  refine a.xp.trans ?_
  have h : a.p.rp ≤ 3 := by
    norm_num [Point.rp,upperRate,ratio]
    nlinarith [a.p.t0,a.p.t1]
  unfold Point.xp
  linarith only [mul_le_mul_of_nonneg_left h a.p.t0.le]
lemma u0 : 0 < a.u := mul_pos a.p.α0 a.x0
lemma u1 : a.u ≤ a.x := mul_le_of_le_one_left a.x0.le a.p.α1
lemma up : a.u ≤ a.p.u := mul_le_mul_of_nonneg_left a.xp a.p.α0.le
lemma speed_eq : speed a.w = a.x-a.p.t*a.p.L := by
  change a.x-a.p.t+a.p.t^2 = a.x-a.p.t*(1-a.p.t)
  ring
lemma speed_lo : 2*a.p.t+2*a.p.t^2/5 ≤ speed a.w := by
  rw [a.speed_eq]
  have h := a.xm
  norm_num [Point.xm,Point.r,lowerRate,ratio] at h
  unfold Point.L
  linarith only [h,pow_pos a.p.t0 3]
lemma speed0 : 0 < speed a.w := by
  linarith only [a.speed_lo,a.p.t0,sq_nonneg a.p.t]
lemma speed_hi : speed a.w ≤ a.x := by
  rw [a.speed_eq]
  exact sub_le_self _ (mul_nonneg a.p.t0.le a.p.L0)
lemma xL : 3*a.p.t*a.p.L ≤ a.x := by
  have h := a.speed_lo
  rw [a.speed_eq] at h
  unfold Point.L at *
  linarith only [h,sq_nonneg a.p.t]

lemma T_le : a.p.T ≤ a.T := by
  rw [T,a.p.profile_eq,a.speed_eq]
  have h := sub_nonneg.mpr a.xm
  have hf := mul_nonneg (mul_nonneg a.p.α0.le h) a.p.f0
  have hd := mul_le_mul_of_nonneg_left a.p.df_upper h
  unfold u
  linarith only [a.p.width,a.xp,hd,hf]

end Band
end Zolotarev.Book
