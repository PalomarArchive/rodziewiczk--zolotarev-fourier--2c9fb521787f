module
public import Zolotarev.Book.Band
public import Zolotarev.Direct.BasicWave
public import Zolotarev.PolarBasic
@[expose] public section

/-! The real part of the coin, by taking a scalar product with a unit vector. -/
noncomputable section
namespace Zolotarev.Book.Band
open Real Set Direct
variable (a : Band)

lemma b01 : a.b ∈ Icc (0:ℝ) 1 := ⟨a.hb.1,by linarith [a.hb.2]⟩

lemma arg : a.b*a.w ∈ Icc 0 (π/2) := arg_mem a.b01 a.wc

lemma re0 : 0 ≤ (coin a.b a.w).re :=
  add_nonneg (mul_nonneg (cos_nat a.wc) (cos_nat a.arg))
    (mul_nonneg (mul_nonneg a.hb.1 (sin_nat a.wc)) (sin_nat a.arg))

lemma tangent (y : ℝ) : cos y+y*sin y ≤ 1+y^2/2 := by
  linarith only [sq_nonneg (1-cos y),sq_nonneg (y-sin y),sin_sq_add_cos_sq y]

lemma re_aux : a.p.L*cos (a.b*a.w)+a.b*a.w*sin (a.b*a.w) ≤ a.p.A := by
  have hh := mul_le_mul_of_nonneg_left (Frequency.cos_lower (a.b*a.w)) a.p.t0.le
  have hu := mul_le_mul_of_nonneg_left a.xp
    (mul_nonneg (by linarith [a.p.t0] : 0 ≤ (1+a.p.t)/2) (sq_nonneg a.b))
  change (1+a.p.t)/2*a.b^2*a.w^2 ≤ _ at hu
  change _ ≤ a.p.L + (1+a.p.t)*ratio 1 2*a.b^2*a.p.xp
  norm_num [ratio]
  unfold Point.L
  linarith only [hh,hu,tangent (a.b*a.w)]

lemma re_le : (coin a.b a.w).re ≤ a.S*a.p.A := by
  have he : (coin a.b a.w).re =
      a.S*(a.p.L*cos (a.b*a.w)+a.b*a.w*sin (a.b*a.w)) := by
    simp only [coin]
    rw [sin_eq a.w0,cos_eq a.wc]
    change a.p.L*a.S*cos (a.b*a.w)+a.b*(a.w*a.S)*sin (a.b*a.w) = _
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left a.re_aux a.S0.le

lemma Y_eq : a.Y = exp a.u*‖coin a.b a.w‖^2 := by
  rw [coin_norm_sq,sin_eq a.w0,cos_eq a.wc]
  change exp a.u*a.S^2*(a.p.L^2+a.b^2*a.w^2) =
    exp a.u*((a.p.L*a.S)^2+a.b^2*(a.w*a.S)^2)
  ring

end Zolotarev.Book.Band
