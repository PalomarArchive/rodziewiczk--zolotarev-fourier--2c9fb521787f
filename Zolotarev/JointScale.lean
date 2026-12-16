module
public import Zolotarev.Scale
@[expose] public section

/-! A common scale in the two halves of the Fourier band. -/

noncomputable section
namespace Zolotarev.Joint

open MeasureTheory Match Phase Frequency Truncation Set Real

variable (μ : Measure ℝ)

def natural := period μ + excess μ
def weight := max (4/5:ℝ) (max (p μ) (q μ))
def radius := 2*weight μ*natural μ
def rate := 1-1/(weight μ*(natural μ)^2)
def scale := period μ+rate μ*excess μ

variable {μ} [IsProbabilityMeasure μ] (h : Standard μ)

lemma weight_ge (μ : Measure ℝ) : 4/5 ≤ weight μ := le_max_left _ _
lemma weight_pos (μ : Measure ℝ) : 0 < weight μ := lt_of_lt_of_le (by norm_num) (weight_ge μ)

include h

lemma period_ge : 2 ≤ period μ := by
  rw [period,le_div_iff₀ h.r_pos]
  linarith [radius_le h]

lemma natural_eq : natural μ = ρ μ+2*r μ := by
  rw [natural,binary_period h,excess]
  ring

lemma natural_ge : 2+excess μ ≤ natural μ := by
  unfold natural
  linarith only [period_ge h]

lemma natural_pos : 0 < natural μ := by linarith [natural_ge h,h.excess_nonneg]

lemma rate_mem : rate μ ∈ Ico (0:ℝ) 1 := by
  have hw := weight_pos μ
  have hl := natural_pos h
  have hu : 4 ≤ (natural μ)^2 := by nlinarith [natural_ge h,h.excess_nonneg]
  have hh := mul_le_mul (weight_ge μ) hu (by norm_num) hw.le
  rw [rate]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

lemma scale_mem : scale μ ∈ Icc (period μ) (natural μ) := by
  obtain ⟨hl,hu⟩ := rate_mem h
  unfold scale natural
  exact ⟨le_add_of_nonneg_right (mul_nonneg hl h.excess_nonneg),
    add_le_add le_rfl (mul_le_of_le_one_left h.excess_nonneg hu.le)⟩

lemma scale_pos : 0 < scale μ :=
  lt_of_lt_of_le (by norm_num) ((period_ge h).trans (scale_mem h).1)

lemma radius_ge : 8/5*natural μ ≤ radius μ := by
  rw [radius]
  exact mul_le_mul_of_nonneg_right (by linarith [weight_ge μ]) (natural_pos h).le

lemma rate_lt (hp : p μ ∈ Icc (0.14:ℝ) 0.86) (hρ : ρ μ ≤ 2.13) : rate μ < 0.89 := by
  have hw : weight μ ≤ 0.86 := max_le (by norm_num) (max_le hp.2 (by linarith [hp.1,h.p_add_q]))
  have hl := natural_pos h
  have hh : natural μ ≤ 3.13 := by linarith [natural_eq h,radius_le h]
  have hi := mul_le_mul hw (pow_le_pow_left₀ hl.le hh 2) (sq_nonneg _) (by norm_num)
  have := weight_pos μ
  rw [rate,sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith

lemma natural_ratio : natural μ ≤ 108/103*scale μ := by
  have hd := h.excess_nonneg
  have hl := natural_pos h
  have hw := weight_pos μ
  have ht : 27*excess μ ≤ (natural μ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (natural_ge h) 3)
    linarith only [mul_nonneg (sq_nonneg (excess μ-1)) (show 0 ≤ excess μ+8 by linarith)]
  have he : natural μ-scale μ = excess μ/(weight μ*(natural μ)^2) := by
    rw [scale,rate]
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    unfold natural
    ring
  have hi : natural μ-scale μ ≤ 5/108*natural μ := by
    rw [he,div_le_iff₀ (by positivity)]
    linarith only [ht,mul_le_mul_of_nonneg_right (weight_ge μ)
      (show 0 ≤ (natural μ)^3 by positivity)]
  linarith


lemma radius_pos : 0 < radius μ :=
  lt_of_lt_of_le (mul_pos (by norm_num) (natural_pos h)) (radius_ge h)

omit [IsProbabilityMeasure μ] h in
lemma scale_eq (μ : Measure ℝ) : scale μ = natural μ-excess μ/(weight μ*(natural μ)^2) := by
  rw [scale,rate,sub_mul,one_mul,one_div,inv_mul_eq_div,natural]
  ring

lemma small_mean (hm : m μ*natural μ ≤ 1) : ρ μ+2*m μ ≤ scale μ := by
  have hl := natural_pos h
  have hw := weight_pos μ
  have he : natural μ*r μ = 1+excess μ*r μ := by
    rw [natural,add_mul,period,div_mul_cancel₀ _ h.r_pos.ne']
  have hp : 1 ≤ 2*weight μ*(natural μ*r μ) := by
    have hh := mul_le_mul_of_nonneg_left
      (show 1 ≤ natural μ*r μ by linarith [mul_nonneg h.excess_nonneg h.r_pos.le]) hw.le
    linarith [weight_ge μ]
  have hi : excess μ/(weight μ*(natural μ)^2) ≤ 2*(r μ-m μ) := by
    rw [div_le_iff₀ (by positivity)]
    have hh : excess μ*r μ ≤ (r μ-m μ)*natural μ := by linarith
    linarith only [mul_le_mul_of_nonneg_right hp h.excess_nonneg,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ weight μ*natural μ by positivity)]
  linarith only [scale_eq μ,natural_eq h,hi]

lemma clip_simple {R : ℝ} (hr : 0 ≤ R) :
    (∫ z, clip R z.1 z.2 ∂μ.prod μ)/2 ≤ ρ μ+2*m μ := by
  have hu := mean_absolute_square h
  have he := integral_mono (int_clip h hr) hu.int
    (fun z => mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (abs_sub _ _)) (sq_nonneg _))
  rw [hu.val] at he
  linarith

theorem clip_at_scale :
    (∫ z, clip (radius μ) z.1 z.2 ∂μ.prod μ)/2 ≤ scale μ := by
  rcases le_total (m μ*natural μ) 1 with hm|hm
  · exact (clip_simple h (radius_pos h).le).trans (small_mean h hm)
  have hl := natural_pos h
  have hw := weight_pos μ
  have hb : B μ ≤ radius μ := by
    linarith [radius_ge h,natural_pos h,natural_eq h,sub_nonneg.mp h.excess_nonneg,h.r_pos]
  have hc : 2*max (p μ) (q μ)/m μ ≤ radius μ := by
    rw [div_le_iff₀ h.m_pos,radius]
    have he : max (p μ) (q μ) ≤ weight μ := le_max_right _ _
    linarith only [he,mul_le_mul_of_nonneg_left hm hw.le]
  refine (truncated_distance h hb hc).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) h.excess_nonneg))
  rw [radius,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ weight μ*natural μ by positivity)]

end Zolotarev.Joint
