module
public import Zolotarev.Book.SkewCoin
public import Zolotarev.Direct.BasicRadial
@[expose] public section

/-! The derivative costs at most t³/6 for every signed skewness,
with no restriction on the span of either coin. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct MeasureTheory Match Phase

lemma drop_deriv (x : ℝ) : HasDerivAt sincDrop (x*sin x) x := by
  convert (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
  · rfl
  ring

lemma drop_bound {x : ℝ} (hx : 0 ≤ x) : |sincDrop x| ≤ x^3/3 := by
  have hc : ∀ a : ℝ, |a| ≤ 1 → 0 ≤ x^3/3+a*sincDrop x := by
    intro a ha
    let f (z : ℝ) := z^3/3+a*sincDrop z
    have hh : f 0 ≤ f x := by
      apply onSegment hx
      intro z hz
      have he := mul_le_mul ha (abs_sin_le_abs (x:=z)) (abs_nonneg _) zero_le_one
      rw [← abs_mul,abs_of_nonneg hz.1,one_mul] at he
      refine ⟨_,((hasDerivAt_pow 3 z).div_const 3).add ((drop_deriv z).const_mul a),?_⟩
      norm_num
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).1 hz.1]
    simpa [f,sincDrop] using hh
  exact abs_le.mpr ⟨by linarith only [hc 1 (by norm_num)],
    by linarith only [hc (-1) (by norm_num)]⟩

lemma skew_norm (t k : ℝ) : ‖skewVector t k‖ = |skewSpeed t k| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [Complex.sq_norm,skewVector,Complex.normSq_apply,sq_abs]
  linear_combination (skewSpeed t k)^2 * sin_sq_add_cos_sq (k*(t/2))

lemma skew_bound {t : ℝ} (ht : 0 ≤ t) (k : ℝ) : ‖skewVector t k‖ ≤ t^3/6 := by
  have hp := span_pos k
  rw [skew_norm,skewSpeed,abs_mul,abs_of_pos (by positivity : 0 < 4/spanOf k^3)]
  refine (mul_le_mul_of_nonneg_left (drop_bound (by positivity : 0 ≤ spanOf k*(t/2)))
    (by positivity : 0 ≤ 4/spanOf k^3)).trans ?_
  field_simp
  linarith

theorem skew_comparison {t : ℝ} (ht : 0 ≤ t) (k k₀ : ℝ) :
    ‖skewCoin t k₀-skewCoin t k‖ ≤ |k₀-k| *t^3/6 := by
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (skew_deriv t x).hasDerivWithinAt) (fun x _ => skew_bound ht x)
    (mem_univ k) (mem_univ k₀)
  rw [Real.norm_eq_abs] at he
  linarith only [he]

end Zolotarev.Book
