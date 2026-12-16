module
public import Zolotarev.Book.Polynomials
@[expose] public section

/-! Quantities in the real inequality after the polynomial substitutions.
All estimates here are on a closed bias interval and a half-open frequency
interval. The frequency zero is reached later by continuity. -/
noncomputable section
namespace Zolotarev.Book
open Set

structure Point where
  b : ℝ
  t : ℝ
  hb : b ∈ Icc (0:ℝ) (1/3)
  ht : t ∈ Ioc (0:ℝ) 1

namespace Point
variable (p : Point)
def α := 1-p.b^2
def L := 1-p.t
def k := 1-ratio 1 2*p.t
def r := lowerRate ratio p.t
def rp := upperRate ratio p.t
def xm := p.t*p.r
def xp := p.t*p.rp
def D := p.α*p.rp
def u := p.α*p.xp
def f := primitive ratio p.b p.t
def df := primitiveD ratio p.b p.t
def c := 1+value ratio p.b
def T := profile ratio p.b p.t
def R := radius ratio p.t
def Y := modelY ratio (p.b^2) p.t
def W := quartic ratio (p.b^2) p.t
def Ym := lowerY ratio (p.b^2) p.t
def Wm := lowerW ratio (p.b^2) p.t
def J := p.b/p.r
def a := (1-p.Y)/(2*p.t*p.D)
def A := p.L + (1+p.t)*ratio 1 2*p.b^2*p.xp
def ap := (1-p.Ym)/(2*(p.α*p.xm))
def C := (1-p.Ym)*(1-p.L*p.Ym)/p.xm
def H := p.Ym*(1+p.L-2*p.L*p.Ym)/p.xm
def I := (1-p.L*p.Ym^2)/p.xm
def U := (1-p.t^5)*p.W*p.A*p.J
def V := (1-p.t^5)*p.W*p.k*p.J^2
def tail := p.t^5*p.Y/p.xm*((1+p.k)^2+ratio 1 4*p.xp)
def Z0 := p.R*p.Y*p.T+2*p.u*(p.U+2*p.u*p.V)+p.tail
def Z1 := p.R*p.Y*p.f+p.U+4*p.u*p.V
def F0 := p.T^2-p.Z0-p.C
def A0 := 2*p.T*p.f-p.Z1+p.a*(p.T^2-p.I)
def B0 := p.f^2+2*p.a*p.f*p.T-p.V-p.Ym*p.L*p.ap^2/p.xm

lemma b0 : 0 ≤ p.b := p.hb.1
lemma b1 : p.b ≤ 1/3 := p.hb.2
lemma t0 : 0 < p.t := p.ht.1
lemma t1 : p.t ≤ 1 := p.ht.2
lemma tc : p.t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self p.ht
lemma α8 : 8/9 ≤ p.α := by
  unfold α
  nlinarith [p.b0,p.b1]
lemma α0 : 0 < p.α := by linarith [p.α8]
lemma α1 : p.α ≤ 1 := sub_le_self _ (sq_nonneg _)
lemma L0 : 0 ≤ p.L := sub_nonneg.mpr p.t1
lemma k_eq : p.k = 1-p.t/2 := by norm_num [k,ratio]; ring
lemma k0 : 1/2 ≤ p.k := by rw [k_eq];linarith [p.t1]
lemma k1 : p.k ≤ 1 := by rw [k_eq];linarith [p.t0]
lemma rlo : 12/5 ≤ p.r := by
  norm_num [r,lowerRate,ratio]
  nlinarith [p.t1,sq_nonneg p.t]
lemma r0 : 0 < p.r := by linarith [p.rlo]
lemma rhi : p.r ≤ 3 := by
  norm_num [r,lowerRate,ratio]
  nlinarith [p.t0,p.t1]
lemma rp_eq : p.rp = p.r + p.t^2/525 := by
  norm_num [r,rp,lowerRate,upperRate,ratio]
  ring
lemma rle : p.r ≤ p.rp := by rw [rp_eq]; exact le_add_of_nonneg_right (by positivity)
lemma rp0 : 0 < p.rp := p.r0.trans_le p.rle
lemma D0 : 0 < p.D := mul_pos p.α0 p.rp0
lemma ueq : p.u = p.t*p.D := by unfold u xp D; ring
lemma xm0 : 0 < p.xm := mul_pos p.t0 p.r0
lemma width : p.xp = p.xm+p.t^3/525 := by unfold xp xm;rw [rp_eq];ring
lemma xp0 : 0 < p.xp := mul_pos p.t0 p.rp0
lemma u0 : 0 < p.u := mul_pos p.α0 p.xp0

end Point
end Zolotarev.Book
