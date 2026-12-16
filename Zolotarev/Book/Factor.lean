module
public import Zolotarev.Book.ClipPoint
public import Zolotarev.Book.Move
@[expose] public section

/-! The two scalar comparisons left by the clipping operation. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

def optimalBias : ℝ := √10-3
def targetFactor : ℝ := (3+√10)/6
def bulkFactor : ℝ := 38/37

lemma target_gt : bulkFactor < targetFactor := by
  unfold bulkFactor targetFactor
  nlinarith only [sqrt_nonneg 10,sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

lemma target_ge : 1 ≤ targetFactor := by
  exact le_trans (by norm_num [bulkFactor]) target_gt.le

lemma target_pos : 0 < targetFactor := zero_lt_one.trans_le target_ge

lemma opt_eq : optimalBias*(6+optimalBias) = 1 := by
  unfold optimalBias
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

lemma opt_range : optimalBias ∈ Ioo (0:ℝ) (1/6) := by
  unfold optimalBias
  constructor <;> nlinarith only [sqrt_nonneg 10,sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

lemma target_square (b : ℝ) :
    targetFactor*(1+b^2) = 1+b/3+targetFactor*(b-optimalBias)^2 := by
  have ht : targetFactor*optimalBias = 1/6 := by
    unfold targetFactor optimalBias
    linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have he : targetFactor = 1+optimalBias/6 := by unfold targetFactor optimalBias;ring
  linarith only [he,congrArg (fun x => x*optimalBias) ht,congrArg (fun x => x*b) ht]

lemma constant_ge {b : ℝ} (hb : 0 ≤ b) : 1 ≤ constantAt b := by
  norm_num [constantAt,value,slack,ratio]
  linarith only [hb,sq_nonneg (1-6*b-b*b)]

lemma constant_le {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/3)) :
    constantAt b ≤ targetFactor*(1+b^2) := by
  have hs : (6+optimalBias+b)^2 ≤ 50 := by
    have hu := pow_le_pow_left₀ (by linarith [hb.1,opt_range.1] : 0 ≤ 6+optimalBias+b)
      (by linarith [hb.2,opt_range.2] : 6+optimalBias+b ≤ 13/2) 2
    linarith only [hu]
  have he : 1-6*b-b*b = -(b-optimalBias)*(6+optimalBias+b) := by linarith only [opt_eq]
  rw [target_square,constantAt,value,slack,he,mul_pow,neg_sq]
  norm_num [ratio]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (b-optimalBias)),
    mul_le_mul_of_nonneg_right target_ge (sq_nonneg (b-optimalBias))]

lemma shorter_lower {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    5/3+4*h/9+20*h^2/27 ≤ 3-4*(1-h)/(2+(1-h)^2) := by
  have hp := hh.1
  field_simp
  linarith only [mul_nonneg (pow_nonneg hp 3) (by linarith [hh.2] : 0 ≤ 7-5*h)]

lemma quadratic_global {A B D : ℝ} (ha : 0 < A) (hs : 0 ≤ 4*A*D-B^2) (h : ℝ) :
    0 ≤ A+B*h+D*h^2 := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*A)
  linarith only [sq_nonneg (2*A+B*h),mul_nonneg hs (sq_nonneg h)]

lemma endpoint_budget {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    3*constantAt (1/3)/2 + 11/36*(2*h) ≤ targetFactor*(3-4*(1-h)/(2+(1-h)^2)) := by
  have hc : constantAt (1/3) = 92/81 := by norm_num [constantAt,value,slack,ratio]
  have hp := hh.1
  refine le_trans ?_ (mul_le_mul target_gt.le (shorter_lower hh) (by positivity) target_pos.le)
  rw [hc,bulkFactor]
  have ht := quadratic_global (A:=38/37*(5/3)-3*(92/81)/2)
    (B:=38/37*(4/9)-11/18) (D:=38/37*(20/27)) (by norm_num) (by norm_num) h
  linarith only [ht]

end Zolotarev.Book
