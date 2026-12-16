module
public import Zolotarev.Book.Point
@[expose] public section

noncomputable section
namespace Zolotarev.Book.Point
variable (p : Point)

lemma z_mem : p.b^2 ∈ Set.Icc (0:ℝ) (1/9) := by
  refine ⟨sq_nonneg _,?_⟩
  nlinarith [p.b0,p.b1]

lemma Y_le : p.Y ≤ 1 := (quartic_bounds p.z_mem p.tc).2
lemma a0 : 0 ≤ p.a := div_nonneg (sub_nonneg.mpr p.Y_le)
  (mul_nonneg (mul_nonneg (by norm_num) p.t0.le) p.D0.le)

lemma Y_eq : p.Y = p.W*(p.L^2+p.b^2*p.xp) := by
  change p.W*(p.L^2+p.b^2*p.t*p.rp) = _
  rw [mul_assoc (p.b^2)]
  rfl

lemma Ym_eq : p.Ym = p.Wm*(p.L^2+p.b^2*p.xm) := by
  change p.Wm*(p.L^2+p.b^2*p.t*p.r) = _
  rw [mul_assoc (p.b^2)]
  rfl

lemma Wm0 : 0 ≤ p.Wm := (lower_bounds p.z_mem p.tc).2
lemma Ym0 : 0 ≤ p.Ym := by
  rw [Ym_eq]
  have := p.Wm0
  have := p.xm0
  positivity

lemma add_cost : p.C + p.H = p.I := by unfold C H I;ring

lemma R1 : 1 ≤ p.R := by
  norm_num [R,radius,ratio]
  nlinarith [p.t0,sq_nonneg p.t]

lemma J0 : 0 ≤ p.J := div_nonneg p.b0 p.r0.le

end Zolotarev.Book.Point
