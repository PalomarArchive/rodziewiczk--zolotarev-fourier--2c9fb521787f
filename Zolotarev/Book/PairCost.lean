module
public import Zolotarev.Book.PairSlack
@[expose] public section

/-! Two estimates of the same quadratic correction. Work with Z² so
that a pair of identical observations needs no separate treatment. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

variable {a D z Z S E : ℝ}

lemma correction_nonneg (z : ℝ) : 0 ≤ correction z := by
  unfold correction
  split
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  exact le_rfl

lemma correction_left (hz : z ∈ Icc (0:ℝ) (1/2)) :
    z^2 * correction z ≤ z*(1-2*z)/21 := by
  have hh : z*(2-3*z) ≤ 1/3 := by linarith only [sq_nonneg (3*z-1)]
  have he := mul_le_mul_of_nonneg_left hh
    (mul_nonneg hz.1 (by linarith [hz.2] : 0 ≤ 1-2*z))
  rw [correction,ite_eq_left hz.2]
  linarith only [he]

lemma correction_uniform (hz : 0 ≤ z) : z^2 * correction z ≤ 1/168 := by
  by_cases hh : z ≤ 1/2
  · linarith only [correction_left ⟨hz,hh⟩,sq_nonneg (4*z-1)]
  rw [correction,ite_eq_right hh]
  norm_num

namespace PairSlack
variable (p : PairSlack a D)
include p

lemma a_pos : 0 < a := by linarith only [p.base]
lemma D_pos : 0 < D := p.a_pos.trans_le p.span

lemma correction_opposite (hz : 0 ≤ z) :
    84*a*(2*a-D)*z^2*correction z ≤ (a-D*z)^2 := by
  by_cases hh : z ≤ 1/2
  · have he := mul_le_mul_of_nonneg_left (correction_left ⟨hz,hh⟩)
      (mul_nonneg p.a_pos.le p.close.le)
    linarith only [he,sq_nonneg ((4*a-D)*z-a)]
  rw [correction,ite_eq_right hh,mul_zero]
  exact sq_nonneg _

lemma like_cost (hs : 0 ≤ S) (he : 0 ≤ E) (hh : Z^2 ≤ S^2*E) :
    D*a*Z^2*correction (S/D) ≤ p.C/84*E := by
  have hd := p.D_pos
  have ha := p.a_pos
  have hl := mul_le_mul_of_nonneg_right hh (correction_nonneg (S/D))
  have hi := correction_uniform (div_nonneg hs hd.le)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hd 2)] at hi
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hd.le ha.le),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ D*a*E by positivity),
    mul_le_mul_of_nonneg_right p.like he]

lemma opposite_cost (hs : 0 ≤ S) (he : 0 ≤ E) (hh : (a-S)^2 ≤ (a^2-2)*E) :
    D*a*S^2*correction (S/D) ≤ p.C/84*E := by
  have hd := p.D_pos
  have hc := p.close
  have hi := p.correction_opposite (div_nonneg hs hd.le)
  rw [mul_div_cancel₀ _ hd.ne',div_pow,mul_div_assoc',div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hd 2)] at hi
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left hi hd.le,
    mul_le_mul_of_nonneg_left hh (pow_nonneg hd.le 3),mul_le_mul_of_nonneg_right p.opposite he]

end PairSlack
end Zolotarev.Book
