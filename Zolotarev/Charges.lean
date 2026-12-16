module
public import Zolotarev.Rays
@[expose] public section

/-!
Pointwise comparison for a pair. The two ordered charges compensate
the loss from like signs by gains on opposite signs.
-/

noncomputable section
namespace Zolotarev.Truncation

open MeasureTheory Match

def tailPay (R a : ℝ) := max (a-R) 0 * a^2
def flag (a : ℝ) := if 0 < a then (1:ℝ) else 0
def rate (R a b : ℝ) := R * flag b - 2*a

def charge (R x y : ℝ) :=
  tailPay R (up x) * rate R (up y) (down y) +
  tailPay R (down x) * rate R (down y) (up y)

def clip (R x y : ℝ) := min |x-y| R * (x-y)^2

lemma tailPay_nonneg (R a : ℝ) : 0 ≤ tailPay R a :=
  mul_nonneg (le_max_right _ _) (sq_nonneg _)

lemma flag_le (a : ℝ) : flag a ≤ 1 := by unfold flag; split <;> norm_num

lemma like_ordered {R a b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hba : b ≤ a) :
    2*a*b*(a-b)^2 - 2*b*tailPay R a - 2*a*tailPay R b ≤
      R*(a+b-min |a-b| R)*(a-b)^2 := by
  have ha := hb.trans hba
  have heu : min |a-b| R ≤ a-b := by
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact min_le_left _ _
  have hev : (a-R)*(a-b)^2 ≤ tailPay R a := by
    apply mul_le_mul (le_max_left _ _) _ (sq_nonneg _) (le_max_right _ _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hba) (sub_le_self _ hb) _
  have hp := tailPay_nonneg R b
  linear_combination R*(a-b)^2 * heu + 2*b * hev + 2*a * hp

lemma like {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*a*b*(a-b)^2 - 2*b*tailPay R a - 2*a*tailPay R b ≤
      R*(a+b-min |a-b| R)*(a-b)^2 := by
  rcases le_total b a with h|h
  · exact like_ordered hR hb h
  · have hh := like_ordered hR ha h
    rw [abs_sub_comm b,← neg_sq (b-a),neg_sub] at hh
    linarith

lemma opposite {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tailPay R a * (R * flag b) + tailPay R b * (R * flag a) ≤
      R*(a+b-min (a+b) R)*(a+b)^2 := by
  let c := a+b-min (a+b) R
  have hc : 0 ≤ c := sub_nonneg.mpr (min_le_left _ _)
  have he : a+b-R ≤ c := sub_le_sub_left (min_le_right _ _) _
  have h₁ : tailPay R a ≤ c*a^2 :=
    mul_le_mul_of_nonneg_right (max_le (by linarith) hc) (sq_nonneg _)
  have h₂ : tailPay R b ≤ c*b^2 :=
    mul_le_mul_of_nonneg_right (max_le (by linarith) hc) (sq_nonneg _)
  have ht : tailPay R a + tailPay R b ≤ c*(a+b)^2 := by
    linear_combination h₁ + h₂ + 2*c*a*hb
  change _ ≤ R*c*(a+b)^2
  have hua := tailPay_nonneg R a
  have hub := tailPay_nonneg R b
  linear_combination R * ht + R*tailPay R a * flag_le b + R*tailPay R b * flag_le a

theorem pointwise {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    2*(up x*up y + down x*down y)*(x-y)^2 + charge R x y + charge R y x ≤
      R*((|x|+|y|)*(x-y)^2 - clip R x y) := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · have hm := like hR hx hy
    simp [up,down,charge,rate,hx,hy,abs_of_nonneg hx,abs_of_nonneg hy,clip,flag,tailPay] at *
    linarith
  · have hm := opposite hR hx (neg_nonneg.mpr hy)
    have hz : |x-y| = x + -y := (abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))).trans
      (sub_eq_add_neg _ _)
    simp [up,down,charge,rate,hx,hy,abs_of_nonneg hx,abs_of_nonpos hy,clip,hz,tailPay] at *
    linarith
  · have hm := opposite hR (neg_nonneg.mpr hx) hy
    have hz : |x-y| = -x + y := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
      ring
    simp [up,down,charge,rate,hx,hy,abs_of_nonpos hx,abs_of_nonneg hy,clip,hz,tailPay] at *
    linarith
  · have hm := like hR (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
    have hz : |-x - -y| = |x-y| := by rw [neg_sub_neg,abs_sub_comm]
    simp [up,down,charge,rate,hx,hy,abs_of_nonpos hx,abs_of_nonpos hy,clip,flag,tailPay] at *
    rw [hz] at hm
    linarith

end Zolotarev.Truncation
