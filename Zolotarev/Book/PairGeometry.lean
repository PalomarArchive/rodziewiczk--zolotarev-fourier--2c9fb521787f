module
public import Zolotarev.Book.PairCost
public import Zolotarev.Rays
@[expose] public section

/-! R = B X₊ + A X₋ for a coin supported on A and −B with AB=1.
Both pair estimates are two-dimensional scalar product inequalities. -/
noncomputable section
namespace Zolotarev.Book
open Match Real

def relativeSize (A B x : ℝ) := B*up x+A*down x
def atomError (A B x : ℝ) := (relativeSize A B x-1)^2

variable {A B D x y : ℝ}

lemma like_square (b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ (x+y)^2*((b*x-1)^2+(b*y-1)^2) := by
  linarith only [sq_nonneg (x*(b*x-1)+y*(b*y-1)),
    mul_nonneg (mul_nonneg hx hy) (add_nonneg (sq_nonneg (b*x-1)) (sq_nonneg (b*y-1)))]

lemma opposite_square (hab : A*B = 1) (x y : ℝ) :
    (A+B-(x+y))^2 ≤ ((A+B)^2-2)*((B*x-1)^2+(A*y-1)^2) := by
  have he : A+B-(x+y) = A*(1-B*x)+B*(1-A*y) := by
    linear_combination (x+y)*hab
  have hh : (A+B)^2-2 = A^2+B^2 := by linear_combination 2*hab
  rw [he,hh]
  linarith only [sq_nonneg (A*(1-A*y)-B*(1-B*x))]

lemma rel_pos_half (A B : ℝ) (hx : 0 ≤ x) : relativeSize A B x = B*x := by
  simp [relativeSize,up,down,hx]

lemma rel_neg_half (A B : ℝ) (hx : x ≤ 0) : relativeSize A B x = A*(-x) := by
  simp [relativeSize,up,down,hx]

theorem pair_cost (p : PairSlack (A+B) D) (hab : A*B = 1) (x y : ℝ) :
    D*(A+B)*(x-y)^2*correction ((|x|+|y|)/D) ≤ p.C/84*(atomError A B x+atomError A B y) := by
  have he : 0 ≤ atomError A B x+atomError A B y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : 0 ≤ |x|+|y| := by positivity
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · apply p.like_cost hs he
    rw [abs_of_nonneg hx,abs_of_nonneg hy,atomError,atomError,rel_pos_half _ _ hx,
      rel_pos_half _ _ hy]
    exact like_square B hx hy
  · rw [show (x-y)^2 = (|x|+|y|)^2 by rw [abs_of_nonneg hx,abs_of_nonpos hy,sub_eq_add_neg]]
    apply p.opposite_cost hs he
    rw [abs_of_nonneg hx,abs_of_nonpos hy,atomError,atomError,rel_pos_half _ _ hx,
      rel_neg_half _ _ hy]
    exact opposite_square hab x (-y)
  · rw [show (x-y)^2 = (|x|+|y|)^2 by rw [abs_of_nonpos hx,abs_of_nonneg hy];ring]
    apply p.opposite_cost hs he
    rw [abs_of_nonpos hx,abs_of_nonneg hy,atomError,atomError,rel_neg_half _ _ hx,
      rel_pos_half _ _ hy]
    linarith only [opposite_square hab y (-x)]
  · apply p.like_cost hs he
    rw [abs_of_nonpos hx,abs_of_nonpos hy,atomError,atomError,rel_neg_half _ _ hx,
      rel_neg_half _ _ hy]
    linarith only [like_square A (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]

end Zolotarev.Book
