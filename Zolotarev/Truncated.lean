module
public import Zolotarev.PairMean
@[expose] public section

/-!
The truncated third moment of a difference of two independent copies.
-/

noncomputable section
namespace Zolotarev.Truncation

open MeasureTheory Match Phase

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hm : Standard μ)

omit [IsProbabilityMeasure μ] in
lemma int_tail {f : ℝ → ℝ} (hR : 0 ≤ R) (hf : Measurable f)
    (hu : ∀ x, f x ≤ |x|) (h₃ : Integrable (fun x : ℝ => |x|^3) μ) :
    Integrable (fun x => tailPay R (f x)) μ := by
  refine h₃.mono' (by unfold tailPay; fun_prop) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (tailPay_nonneg _ _)]
  rcases le_total (f x) 0 with hx|hx
  · rw [tailPay,max_eq_right (sub_nonpos.mpr (hx.trans hR)),zero_mul]
    positivity
  · rw [tailPay,pow_succ' |x| 2]
    apply mul_le_mul (max_le ((sub_le_self _ hR).trans (hu _)) (abs_nonneg _))
      _ (by positivity) (abs_nonneg _)
    exact pow_le_pow_left₀ hx (hu _) _

lemma rate_nonneg {f g : ℝ → ℝ} {a s : ℝ} (ha : 0 < a)
    (hf : Eval μ f a) (hg : Eval μ g a) (hg₀ : 0 ≤ g) (mg : Measurable g)
    (hs : 0 < s) (hg₂ : Eval μ (fun x => g x^2) s) (hR : 2*s/a ≤ R) :
    ∃ c : ℝ, 0 ≤ c ∧ Eval μ (fun x => rate R (f x) (g x)) c := by
  have ht : Integrable (fun x => flag (g x)) μ := by
    refine (integrable_const 1).mono' ?_ (Filter.Eventually.of_forall ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const mg)
        measurable_const measurable_const).aestronglyMeasurable
    intro x
    unfold flag
    split <;> simp
  have h₀ (x : ℝ) : 0 ≤ flag (g x) := by unfold flag; split <;> norm_num
  have hc : a^2 ≤ s*(∫ x, flag (g x) ∂μ) := by
    rw [← hg.val]
    refine square_expectation hg.int ht hg₂.int h₀ (fun _ => sq_nonneg _) ?_ hs hg₂.val.le
    intro x
    rcases (hg₀ x).eq_or_lt with h|h
    · simp [← h]
    · change 0 < g x at h
      simp [flag,h]
  refine ⟨_,?_,((Eval.given ht).scale R).sub (hf.scale 2)⟩
  have hp : 0 ≤ ∫ x, flag (g x) ∂μ := integral_nonneg h₀
  rw [sub_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hR hp)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

include hm in
lemma charge_nonneg (hR : 2*max (p μ) (q μ)/m μ ≤ R) :
    ∃ c : ℝ, 0 ≤ c ∧ Eval (μ.prod μ) (fun z => charge R z.1 z.2) c := by
  have h₁ : 2*p μ/m μ ≤ R := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hm.m_pos.le).trans hR
  have h₂ : 2*q μ/m μ ≤ R := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hm.m_pos.le).trans hR
  have hr := hm.m_pos
  have hs := hm.p_pos
  have hu : 0 ≤ R := le_trans (by positivity) h₁
  have hp : Eval μ up (m μ) := Eval.given hm.int_up
  have hn : Eval μ down (m μ) := ⟨hm.int_down,hm.mean_down⟩
  have mup : Measurable up := measurable_id.sup measurable_const
  have mdn : Measurable down := measurable_id.neg.sup measurable_const
  obtain ⟨a,ha,ha'⟩ := rate_nonneg hm.m_pos hp hn down_nonneg mdn hm.p_pos
    (Eval.given hm.int_down_sq) h₁
  obtain ⟨b,hb,hb'⟩ := rate_nonneg hm.m_pos hn hp up_nonneg mup hm.q_pos
    (Eval.given hm.int_up_sq) h₂
  have hi := int_tail hu mup (fun x => max_le (le_abs_self _) (abs_nonneg _)) hm.third
  have hj := int_tail hu mdn (fun x => max_le (neg_le_abs _) (abs_nonneg _)) hm.third
  refine ⟨_,?_,((Eval.given hi).prod ha').add ((Eval.given hj).prod hb')⟩
  exact add_nonneg (mul_nonneg (integral_nonneg (fun _ => tailPay_nonneg _ _)) ha)
    (mul_nonneg (integral_nonneg (fun _ => tailPay_nonneg _ _)) hb)

include hm in
lemma truncation_arithmetic (hR : 0 < R) (hb : B μ ≤ R) :
    R*(2*ρ μ + 4*m μ) - 2*(2*m μ*ρ μ - 2*(p μ^2+q μ^2)) ≤
      2*R*(period μ + (1 - 2*m μ/R)*excess μ) := by
  have h₁ : r μ*B μ = p μ^2 + q μ^2 := by
    unfold B
    rw [mul_div_cancel₀ _ hm.r_pos.ne']
    nlinarith only [congrArg (fun x : ℝ => x^2) hm.p_add_q]
  have h₂ : period μ = B μ + 2*r μ := by
    unfold B period
    have hr := hm.r_pos
    field_simp
    linarith [hm.r_sq]
  have hc := mul_nonneg (sub_nonneg.mpr hm.m_le_r) (sub_nonneg.mpr hb)
  rw [h₂,← h₁,excess]
  field_simp
  linarith

include hm in
theorem truncated_raw (hR : 2*max (p μ) (q μ)/m μ ≤ R) :
    (∫ z, min |z.1-z.2| R * (z.1-z.2)^2 ∂μ.prod μ) / 2 ≤
      ρ μ + 2*m μ - (2*m μ*ρ μ - 2*(p μ^2+q μ^2))/R := by
  have ht := hm.m_pos
  have hs := lt_of_lt_of_le hm.p_pos (le_max_left (p μ) (q μ))
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨c,hc,hc'⟩ := charge_nonneg hm hR
  have he := (((mean_absolute_square hm).scale R).sub
    ((mean_like_square hm).scale 2)).sub (hc'.add hc'.swap)
  have hi : Integrable (fun z : ℝ × ℝ => R * clip R z.1 z.2) (μ.prod μ) := by
    refine he.int.mono' (by unfold clip; fun_prop) (Filter.Eventually.of_forall ?_)
    rintro ⟨x,y⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R * clip R x y from
      mul_nonneg hr.le (mul_nonneg (le_min (abs_nonneg _) hr.le) (sq_nonneg _)))]
    simp only [Prod.fst_swap,Prod.snd_swap]
    linarith [pointwise hr x y]
  have hl := integral_mono hi he.int (by
    rintro ⟨x,y⟩
    simp only [Prod.fst_swap,Prod.snd_swap]
    linarith [pointwise hr x y])
  rw [integral_const_mul,he.val] at hl
  change (∫ z, clip R z.1 z.2 ∂μ.prod μ) / 2 ≤ _
  apply le_of_mul_le_mul_left _ hr
  field_simp
  linarith

include hm in
theorem truncated_distance (hb : B μ ≤ R) (hR : 2*max (p μ) (q μ)/m μ ≤ R) :
    (∫ z, min |z.1-z.2| R * (z.1-z.2)^2 ∂μ.prod μ) / 2 ≤
      period μ + (1 - 2*m μ/R)*excess μ := by
  have ht := hm.m_pos
  have hs := lt_of_lt_of_le hm.p_pos (le_max_left (p μ) (q μ))
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hu := truncated_raw hm hR
  apply hu.trans
  have hh := truncation_arithmetic hm hr hb
  field_simp at hh ⊢
  linarith only [hh]

end Zolotarev.Truncation
