module
public import Zolotarev.Book.SmallPolys
public import Zolotarev.Book.Allowance
@[expose] public section

/-! The two Taylor bounds for the finite set of remaining exponents. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

lemma half_power {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    √(1-y) ≤ 1-y*ratio 1 2-y^2*ratio 1 8-y^3*ratio 1 16 := by
  norm_num [ratio]
  apply le_of_sq_le_sq _ (by
    linarith only [hy.2,pow_le_one₀ hy.1 hy.2 (n:=2),pow_le_one₀ hy.1 hy.2 (n:=3)])
  rw [sq_sqrt (sub_nonneg.mpr hy.2)]
  linarith only [show 0 ≤ y^4*(20+4*y+y^2) by have := hy.1;positivity]

lemma fourth_upper {y : ℝ} (hy : 0 ≤ y) : exp (-(y/2)) ≤ fourth ratio y := by
  let f (x : ℝ) := fourth ratio x * exp (x/2)
  have he : f 0 ≤ f y := by
    apply onSegment hy
    intro x _
    refine ⟨_,?_,show 0 ≤ x^4/768 * exp (x/2) by positivity⟩
    have d := hasDerivAt_id' x
    have h := (hasDerivAt_const x (1:ℝ)).sub (d.mul_const (ratio 1 2))
    have p := ((h.add ((d.pow 2).mul_const (ratio 1 8))).sub
      ((d.pow 3).mul_const (ratio 1 48))).add ((d.pow 4).mul_const (ratio 1 384))
    convert p.mul ((d.div_const 2).exp) using 1
    · rfl
    norm_num [ratio,Pi.pow_apply]
    ring
  rw [show f 0 = 1 by simp [f,fourth]] at he
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact he

lemma power_envelope (k : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (√(1-y))^k ≤ envelopePower ratio k y := by
  have he : (√(1-y))^k = (1-y)^(k/2)*(√(1-y))^(k%2) := by
    conv => lhs;rw [show k = 2*(k/2)+k%2 by omega]
    rw [pow_add,pow_mul,sq_sqrt (sub_nonneg.mpr hy.2)]
  rw [he,envelopePower]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) (half_power hy) _)
    (pow_nonneg (sub_nonneg.mpr hy.2) _)

end Zolotarev.Book
