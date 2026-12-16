module
public import Zolotarev.Book.Contact
@[expose] public section

/-! The only use of the true frequency and modulus in the damping
estimate is to put the loss coefficient between its two endpoints. -/
noncomputable section
namespace Zolotarev.Book

structure Step (p : Point) where
  x : ℝ
  Y : ℝ
  hw : 0 ≤ p.W
  hx : p.xm ≤ x
  hx' : x ≤ p.xp
  hy : p.Ym ≤ Y
  hy' : Y ≤ p.Y

namespace Step
variable {p : Point} (s : Step p)
def a := (1-s.Y)/(2*(p.α*s.x))
lemma x0 : 0 < s.x := p.xm0.trans_le s.hx
lemma Y0 : 0 ≤ s.Y := p.Ym0.trans s.hy
lemma Y1 : s.Y ≤ 1 := s.hy'.trans p.Y_le
lemma cost0 : 0 ≤ 1-s.Y := sub_nonneg.mpr s.Y1
lemma a0 : 0 ≤ s.a := div_nonneg s.cost0 (by have := p.α0;have := s.x0;positivity)
lemma a_le : s.a ≤ p.ap := by
  exact div_le_div₀ (sub_nonneg.mpr (s.hy.trans s.Y1)) (sub_le_sub_left s.hy _)
    (by have := p.α0;have := p.xm0;positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.hx p.α0.le) (by norm_num))

lemma a_ge : p.a ≤ s.a := by
  have he : 2*p.t*p.D = 2*(p.α*p.xp) := by
    change 2*p.t*p.D = 2*p.u
    rw [p.ueq]; ring
  unfold a Point.a
  rw [he]
  exact div_le_div₀ s.cost0 (by linarith only [s.hy'])
    (by have := p.α0;have := s.x0;positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.hx' p.α0.le) (by norm_num))

lemma residual_le {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) :
    (1-s.Y*d)*(1-p.L*(s.Y*d))/s.x ≤ (1-p.Ym*d)*(1-p.L*(p.Ym*d))/p.xm := by
  have he := mul_le_mul_of_nonneg_right s.hy hd.1
  have hh : s.Y*d ≤ 1 := (mul_le_of_le_one_left hd.1 s.Y1).trans hd.2
  have hl : p.L*(s.Y*d) ≤ 1 :=
    (mul_le_of_le_one_left (mul_nonneg s.Y0 hd.1) (show p.L ≤ 1 by
      unfold Point.L;linarith [p.t0])).trans hh
  have hu := mul_le_mul_of_nonneg_left he p.L0
  exact div_le_div₀ (mul_nonneg (sub_nonneg.mpr (he.trans hh)) (sub_nonneg.mpr (hu.trans hl)))
    (mul_le_mul (sub_le_sub_left he _) (sub_le_sub_left hu _) (sub_nonneg.mpr hl)
      (sub_nonneg.mpr (he.trans hh))) p.xm0 s.hx

end Step
end Zolotarev.Book
