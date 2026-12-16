module
public import Zolotarev.Book.Point
public import Zolotarev.Book.Signs
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section

noncomputable section
namespace Zolotarev.Book

lemma deriv_primitive (b t : ℝ) :
    HasDerivAt (primitive ratio b) (primitiveD ratio b t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (slope ratio b)).const_sub (value ratio b)).add
    ((hasDerivAt_pow 2 t).const_mul (curvature ratio b))).sub
    ((hasDerivAt_pow 3 t).const_mul (ratio 2 3*b^2))
  convert h using 1
  · rfl
  norm_num [primitiveD,ratio]
  ring

namespace Point
variable (p : Point)

lemma f0 : 0 ≤ p.f := (elementary_signs p.hb p.tc).1

lemma df_upper : p.df ≤ 1/3 := by
  have hh : p.df ≤ ratio 1 3 := sub_nonneg.mp (elementary_signs p.hb p.tc).2.1
  norm_num [ratio] at hh
  exact hh

lemma half_R : p.R/2 ≤ p.T := by
  have hh : ratio 1 2*p.R ≤ p.T := sub_nonneg.mp (elementary_signs p.hb p.tc).2.2.1
  norm_num [ratio] at hh
  linarith only [hh]

lemma threshold : 1+p.L-2*p.L*p.Ym ≤ p.xm*p.T := by
  have hh : 0 ≤ p.t*(p.r*p.T-1)-2*p.L*(1-p.Ym) := (elementary_signs p.hb p.tc).2.2.2
  unfold xm L at *
  linarith only [hh]

lemma profile_eq : p.T = p.c + (2*p.α*p.xm-1)*p.f -
    (p.xm-p.t*p.L)*p.df - p.t^3/1575 := by
  change _ - ratio 1 1575 * p.t^3 = _
  have h : ratio 1 1575 * p.t^3 = p.t^3/1575 := by norm_num [ratio];ring
  rw [h]
  rfl

end Point
end Zolotarev.Book
