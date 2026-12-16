module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Zolotarev.Rays
public import Zolotarev.Hermite
@[expose] public section

/-!
Comparison by two tangent quadratics. This avoids changing the order of
integration in the Taylor remainder and does not require bounded support.
-/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory Set

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

namespace Standard

variable (h : Standard μ)
include h

theorem compare_rays {F G f g : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x) (hG : ∀ x, HasDerivAt G (g x) x)
    (hcF : ConvexOn ℝ univ f) (hcG : ConvexOn ℝ univ g)
    (hF₀ : F 0 = 0) (hG₀ : G 0 = 0) (hs : f 0 + g 0 ≤ 0)
    (hi : Integrable (fun x => F (up x) + G (down x)) μ) :
    p μ * F (a μ) + q μ * G (b μ) ≤ ∫ x, F (up x) + G (down x) ∂μ := by
  obtain ⟨u,v,hu,hpa,hup⟩ := hermite_lower h.a_pos hF hcF hF₀
  obtain ⟨w,z,hw,hqb,hdown⟩ := hermite_lower h.b_pos hG hcG hG₀
  have hc : (u + w) * r μ ≤ (u + w) * m μ :=
    mul_le_mul_of_nonpos_left h.m_le_r ((add_le_add hu hw).trans hs)
  have h₁ : Integrable (fun x => u * up x + v * up x ^ 2) μ :=
    (h.int_up.const_mul _).add (h.int_up_sq.const_mul _)
  have h₂ : Integrable (fun x => w * down x + z * down x ^ 2) μ :=
    (h.int_down.const_mul _).add (h.int_down_sq.const_mul _)
  calc
    _ ≤ ∫ x, (u * up x + v * up x ^ 2) + (w * down x + z * down x ^ 2) ∂μ := by
      rw [hpa, hqb, integral_add h₁ h₂,
        integral_add (h.int_up.const_mul _) (h.int_up_sq.const_mul _),
        integral_add (h.int_down.const_mul _) (h.int_down_sq.const_mul _)]
      simp only [integral_const_mul, h.mean_down]
      change _ ≤ (u * m μ + v * q μ) + (w * m μ + z * p μ)
      linear_combination u*h.pa + v*h.pa_sq + w*h.qb + z*h.qb_sq + hc
    _ ≤ _ := integral_mono (h₁.add h₂) hi
      (fun x => add_le_add (hup _ (up_nonneg x)) (hdown _ (down_nonneg x)))

theorem excess_nonneg : 0 ≤ excess μ := by
  have d₁ (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3) (3*x^2) x := by
    simpa using! (hasDerivAt_id' x).pow 3
  have d₂ (x : ℝ) : HasDerivAt (fun y : ℝ => 3*y^2) (6*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_mul 3 using 1
    ring
  have d₃ (x : ℝ) : HasDerivAt (fun y : ℝ => 6*y) 6 x := by
    simpa using (hasDerivAt_id' x).const_mul 6
  have cv := convex_derivative d₂ d₃ (fun _ => by norm_num)
  have hi : Integrable (fun x => up x ^ 3 + down x ^ 3) μ := by
    simp_rw [cube_split]
    exact h.third
  have hh := h.compare_rays d₁ d₁ cv cv (by norm_num) (by norm_num) (by norm_num) hi
  simp_rw [cube_split, h.third_binary] at hh
  exact sub_nonneg.mpr hh

end Standard

private lemma convex_remainder {f g h k : ℝ → ℝ} {M : ℝ}
    (d₁ : ∀ x, HasDerivAt f (g x) x)
    (d₂ : ∀ x, HasDerivAt g (h x) x)
    (d₃ : ∀ x, HasDerivAt h (k x) x)
    (hk : ∀ x, k x ≤ M) :
    (∀ x, HasDerivAt (fun y => M / 6 * y ^ 3 + f 0 - f y)
      (M / 2 * x ^ 2 - g x) x) ∧ ConvexOn ℝ univ (fun x => M / 2 * x ^ 2 - g x) := by
  constructor
  · intro x
    convert ((((hasDerivAt_id' x).pow 3).const_mul (M/6)).add_const (f 0)).sub (d₁ x) using 1
    ring
  · apply convex_derivative (g := fun x => M*x - h x) (h := fun x => M - k x)
    · intro x
      convert (((hasDerivAt_id' x).pow 2).const_mul (M/2)).sub (d₂ x) using 1
      ring
    · intro x
      simpa using! ((hasDerivAt_id' x).const_mul M).sub (d₃ x)
    · exact fun x => sub_nonneg.mpr (hk x)

lemma ray_sum (f : ℝ → ℝ) (x : ℝ) : f (up x) + f (- down x) = f x + f 0 := by
  rcases le_total 0 x with hx | hx <;> simp [up,down,hx,add_comm]

/-- One-sided order-three Zolotarev bound with the exact factor 1/6. -/
theorem Standard.ideal (hμ : Standard μ) {f g h k : ℝ → ℝ} {M : ℝ}
    (d₁ : ∀ x, HasDerivAt f (g x) x)
    (d₂ : ∀ x, HasDerivAt g (h x) x)
    (d₃ : ∀ x, HasDerivAt h (k x) x)
    (hk : ∀ x, |k x| ≤ M) (hi : Integrable f μ) :
    (∫ x, f x ∂μ) - (p μ * f (a μ) + q μ * f (- b μ)) ≤ M / 6 * excess μ := by
  obtain ⟨dF,hF⟩ := convex_remainder d₁ d₂ d₃ (fun x => (le_abs_self _).trans (hk x))
  have dn (x : ℝ) : HasDerivAt (fun y => f (-y)) (-g (-x)) x := by
    simpa [Function.comp_def] using (d₁ (-x)).comp x (hasDerivAt_id' x).neg
  have dn₂ (x : ℝ) : HasDerivAt (fun y => -g (-y)) (h (-x)) x := by
    simpa [Function.comp_def] using! ((d₂ (-x)).comp x (hasDerivAt_id' x).neg).neg
  have dn₃ (x : ℝ) : HasDerivAt (fun y => h (-y)) (-k (-x)) x := by
    simpa [Function.comp_def] using (d₃ (-x)).comp x (hasDerivAt_id' x).neg
  obtain ⟨dG,hG⟩ := convex_remainder dn dn₂ dn₃ (fun x => (neg_le_abs _).trans (hk (-x)))
  have he (x : ℝ) :
      M/6 * up x ^ 3 + f 0 - f (up x) + (M/6 * down x ^ 3 + f (-0) - f (-down x)) =
        M/6 * |x| ^ 3 + f 0 - f x := by
    rw [neg_zero]
    linear_combination M/6 * cube_split x - ray_sum f x
  have hi' : Integrable (fun x => M/6 * up x ^ 3 + f 0 - f (up x) +
      (M/6 * down x ^ 3 + f (-0) - f (-down x))) μ := by
    simp_rw [he]
    exact ((hμ.third.const_mul _).add (integrable_const _)).sub hi
  have hh := hμ.compare_rays dF dG hF hG (by simp) (by simp) (by simp) hi'
  simp_rw [he] at hh
  have hi₂ : Integrable (fun x : ℝ => M/6 * |x|^3 + f 0) μ :=
    (hμ.third.const_mul _).add (integrable_const _)
  rw [integral_sub hi₂ hi,
    integral_add (hμ.third.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, neg_zero] at hh
  unfold excess ρ
  linear_combination hh - M/6 * hμ.third_binary - f 0 * hμ.p_add_q

end Zolotarev.Match
