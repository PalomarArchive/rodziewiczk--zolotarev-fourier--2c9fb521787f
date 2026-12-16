module
public import Zolotarev.Tangent
@[expose] public section

/-!
Applying affine trigonometric lower bounds to two independent copies.
-/

noncomputable section
namespace Zolotarev.Frequency

open MeasureTheory Match Phase Truncation Set
open scoped Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma square_pair : Eval (μ.prod μ) (fun z => (z.1-z.2)^2) 2 := by
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have he := h₂.prod (Eval.one (μ := μ))
  refine ((he.add he.swap).sub ((h₁.prod h₁).scale 2)).congr ?_ (by norm_num)
  rintro ⟨x,y⟩
  simp only [Prod.fst_swap]
  ring

include hm in
lemma int_clip {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun z : ℝ × ℝ => clip R z.1 z.2) (μ.prod μ) := by
  refine ((square_pair hm).int.const_mul R).mono' (by unfold clip; fun_prop)
    (Filter.Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  simp only [clip, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (le_min (abs_nonneg _) hR) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

lemma clipped_line {t R a b : ℝ} (ht : 0 ≤ t) (hR : a+b*(t*R) ≤ 0)
    (hL : ∀ x : ℝ, 0 ≤ x → (a+b*x)*x^2 ≤ 1 - Real.cos x) (x y : ℝ) :
    a*t^2*(x-y)^2 + b*t^3*clip R x y ≤ 1 - Real.cos (t*(x-y)) := by
  rcases le_total |x-y| R with h|h
  · have hh := hL _ (abs_nonneg (t*(x-y)))
    rw [sq_abs,Real.cos_abs,abs_mul,abs_of_nonneg ht] at hh
    rw [clip,min_eq_left h]
    linarith
  · rw [clip,min_eq_right h]
    have hh := mul_nonpos_of_nonpos_of_nonneg hR (sq_nonneg (t*(x-y)))
    linarith [Real.cos_le_one (t*(x-y))]

include hm in
theorem affine_of_clip {R D t a b : ℝ} (hr : 0 ≤ R)
    (hu : (∫ z, clip R z.1 z.2 ∂μ.prod μ)/2 ≤ D)
    (ht : 0 ≤ t) (hL : ∀ x : ℝ, 0 ≤ x → (a+b*x)*x^2 ≤ 1 - Real.cos x)
    (hs : b ≤ 0) (hz : a+b*(t*R) ≤ 0) :
    ‖charFun μ t‖^2 ≤ 1 - 2*t^2*(a+b*(t*D)) := by
  have he := ((square_pair hm).scale (a*t^2)).add
    ((Eval.given (int_clip hm hr)).scale (b*t^3))
  have hf := Eval.one.sub (mean_cos (μ := μ) t)
  have hc := integral_mono he.int hf.int (fun z => clipped_line ht hz hL z.1 z.2)
  rw [he.val,hf.val] at hc
  have hv := mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg hs
    (show 0 ≤ t^3 by positivity))
  linarith

include hm in
theorem affine_bound {R D t a b : ℝ} (hb : B μ ≤ R)
    (hR : 2*max (p μ) (q μ)/m μ ≤ R)
    (hD : period μ + (1-2*m μ/R)*excess μ ≤ D)
    (ht : 0 ≤ t) (hL : ∀ x : ℝ, 0 ≤ x → (a+b*x)*x^2 ≤ 1 - Real.cos x)
    (hs : b ≤ 0) (hz : a+b*(t*R) ≤ 0) :
    ‖charFun μ t‖^2 ≤ 1 - 2*t^2*(a+b*(t*D)) := by
  have h₁ := hm.m_pos
  have h₂ := lt_of_lt_of_le hm.p_pos (le_max_left (p μ) (q μ))
  have hr : 0 ≤ R := le_trans (by positivity) hR
  exact affine_of_clip hm hr ((truncated_distance hm hb hR).trans hD) ht hL hs hz

include hm in
theorem linear_bound {R D t : ℝ} (hb : B μ ≤ R)
    (hR : 2*max (p μ) (q μ)/m μ ≤ R)
    (hD : period μ + (1-2*m μ/R)*excess μ ≤ D)
    (ht : 0 ≤ t) (hz : 5 ≤ t*R) :
    ‖charFun μ t‖^2 ≤ 1 - t^2*(1-t*D/5) := by
  have hl (x : ℝ) (hx : 0 ≤ x) : (1/2+(-1/10)*x)*x^2 ≤ 1 - Real.cos x := by
    linarith [linear_minorant hx]
  have hh := affine_bound hm hb hR hD ht hl (by norm_num) (by linarith)
  linarith

include hm in
theorem tangent_bound {R D t y : ℝ} (hb : B μ ≤ R)
    (hR : 2*max (p μ) (q μ)/m μ ≤ R)
    (hD : period μ + (1-2*m μ/R)*excess μ ≤ D)
    (ht : 0 ≤ t) (hy : y ∈ Icc (4:ℝ) (2*π)) (hz : 2*π ≤ t*R) :
    ‖charFun μ t‖^2 ≤ 1 - 2*t^2*(kernel y + tilt y*(t*D-y)) := by
  have hp : y ∈ Icc π (2*π) := ⟨by linarith [Real.pi_lt_d2,hy.1],hy.2⟩
  have hl (x : ℝ) (hx : 0 ≤ x) :
      ((kernel y - tilt y*y) + tilt y*x)*x^2 ≤ 1 - Real.cos x := by
    linarith [tangent_minorant hx hy]
  have ht' := tilt_nonpos hp
  have he := mul_le_mul_of_nonpos_left hz ht'
  have hh := affine_bound hm hb hR hD ht hl ht' (by linarith [tangent_final hp])
  linarith

include hm in
theorem high {R D t : ℝ} (hb : B μ ≤ R)
    (hR : 2*max (p μ) (q μ)/m μ ≤ R)
    (hD : period μ + (1-2*m μ/R)*excess μ ≤ D)
    (ht : 0 ≤ t) (hy : t*D ∈ Icc (4:ℝ) (2*π)) (hz : 2*π ≤ t*R) :
    ‖charFun μ t‖ ≤ Real.sqrt (1 - 2*(1-Real.cos (t*D))/D^2) := by
  have h₀ : 0 < t*D := lt_of_lt_of_le (by norm_num) hy.1
  have h₁ : 0 < D := pos_of_mul_pos_right h₀ ht
  have h₂ : 0 < t := pos_of_mul_pos_left h₀ h₁.le
  have he := tangent_bound hm hb hR hD ht hy hz
  rw [sub_self,mul_zero,add_zero,kernel] at he
  apply Real.le_sqrt_of_sq_le
  convert he using 1
  field_simp

end Zolotarev.Frequency
