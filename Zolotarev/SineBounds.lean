module
public import Zolotarev.Frequency
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

/-!
Two global trigonometric estimates and a short linear minorant. All
decimal numbers below are rational bounds.
-/

noncomputable section
namespace Zolotarev.Frequency

open scoped Real

lemma cos_lower (x : ℝ) : 1 - x^2/2 ≤ Real.cos x := by
  have hh := sq_le_sq.mpr (Real.abs_sin_le_abs (x := x/2))
  linarith [one_cos x]

lemma sin_lower (x : ℝ) (hx : 0 ≤ x) : x - x^3/6 ≤ Real.sin x := by
  let f (z : ℝ) := Real.sin z - z + z^3/6
  have hd (z : ℝ) : HasDerivAt f (Real.cos z - 1 + z^2/2) z := by
    convert ((Real.hasDerivAt_sin z).sub (hasDerivAt_id' z)).add
      (((hasDerivAt_id' z).pow 3).div_const 6) using 1
    norm_num
    ring
  have h := monotone_of_deriv_nonneg (f := f) (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv]; linarith [cos_lower z])
  have he := h hx
  simp [f] at he
  linarith

lemma short_line {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π) :
    (1/2 - 0.098*x)*x^2 ≤ 1 - Real.cos x := by
  rcases le_total x 2.352 with hs|hs
  · have hp : 0 ≤ x/2 - (x/2)^3 / 6 := by
      have hh : x^2 ≤ 2.352^2 := pow_le_pow_left₀ hx hs _
      nlinarith
    have hh := pow_le_pow_left₀ hp (sin_lower (x/2) (by linarith)) 2
    rw [one_cos]
    linear_combination 2 * hh + x^3/24 * hs + 1/1152 * sq_nonneg (x^3)
  · have hp : x ≤ 3.15 := hπ.trans Real.pi_lt_d2.le
    have hu := pow_le_pow_left₀ (sub_nonneg.mpr hπ)
      (sub_le_sub_right Real.pi_lt_d2.le x) 2
    have he := cos_lower (π-x)
    rw [Real.cos_pi_sub] at he
    have hu₂ : (x-3)^2 ≤ 0.65^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ)<0.65)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hu₃ : -(0.65^3) ≤ (x-3)^3 := by
      have hh : 0 ≤ (x-3)+0.65 := by linarith
      nlinarith [mul_nonneg hh (show 0 ≤ (x-3)^2 - (x-3)*0.65 + 0.65^2 by
        nlinarith [sq_nonneg ((x-3)-0.325)])]
    linarith

theorem linear_minorant {x : ℝ} (hx : 0 ≤ x) :
    (1/2 - x/10)*x^2 ≤ 1 - Real.cos x := by
  rcases le_total x π with hs|hs
  · exact (mul_le_mul_of_nonneg_right (by linarith : 1/2 - x/10 ≤ 1/2 - 0.098*x)
      (sq_nonneg x)).trans (short_line hx hs)
  rcases le_total 5 x with ht|ht
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hl := Real.pi_gt_d2.le.trans hs
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hs)
    (sub_le_sub_left Real.pi_gt_d2.le x) 2
  have hh : 0 ≤ 1 - (x-3.14)^2 / 8 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hl)
      (sub_le_sub_right ht 3.14) 2]
  have hc : 1 - (x-3.14)^2 / 8 ≤ Real.cos ((x-π)/2) := by
    linarith [cos_lower ((x-π)/2)]
  have he₂ := pow_le_pow_left₀ hh hc 2
  have hz := Real.cos_two_mul ((x-π)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_sub_pi] at hz
  have h₀ : 2.4 ≤ x := by linarith
  have hu : (1/2-x/10)*x^2 ≤ 2*(1 - (x-3.14)^2 / 8)^2 := by
    have c0 : (0:ℝ) ≤ 0.016082805 := by norm_num
    linear_combination (0.019507 + 0.2075*(x-4)^2) * h₀ +
      0.006675 * sq_nonneg (x-4) + 1/32 * sq_nonneg ((x-4)^2) +
      c0
  linarith

lemma fourth_bounds : Real.sin 4 ≤ -0.747 ∧ Real.cos 4 ≤ -0.645 := by
  have hl : 0.858 ≤ 4-π := by linarith [Real.pi_lt_d4]
  have hu : 4-π ≤ 0.859 := by linarith [Real.pi_gt_d4]
  have hp : 0 ≤ 4-π := by linarith
  have hs := Real.sin_bound (x := 4-π) (by rw [abs_of_nonneg hp]; linarith)
  rw [abs_le,abs_of_nonneg hp,Real.sin_sub_pi] at hs
  have hh := pow_le_pow_left₀ hp hu 5
  have h₁ : Real.sin 4 ≤ -0.747 := by linarith [pow_le_pow_left₀ hp hu 3]
  have h₂ : -0.76 ≤ Real.sin 4 := by linarith [pow_le_pow_left₀ (by norm_num) hl 3]
  have hc := cos_lower (4-π)
  rw [Real.cos_sub_pi] at hc
  refine ⟨h₁,?_⟩
  have h₃ : Real.cos 4 ≤ 0 := by linarith [pow_le_pow_left₀ hp hu 2]
  nlinarith [Real.sin_sq_add_cos_sq 4]

end Zolotarev.Frequency
