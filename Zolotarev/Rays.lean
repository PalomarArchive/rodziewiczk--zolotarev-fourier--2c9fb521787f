module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
Moment matching for a standardized Borel law. The Bernoulli parameter is
the second moment on the negative ray, not the mass of either ray.
-/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory

structure Standard (μ : Measure ℝ) : Prop where
  third : Integrable (fun x : ℝ => |x| ^ 3) μ
  mean : (∫ x, x ∂μ) = 0
  second : (∫ x, x ^ 2 ∂μ) = 1

def up (x : ℝ) := max x 0
def down (x : ℝ) := max (-x) 0

def p (μ : Measure ℝ) := ∫ x, down x ^ 2 ∂μ
def q (μ : Measure ℝ) := ∫ x, up x ^ 2 ∂μ
def m (μ : Measure ℝ) := ∫ x, up x ∂μ
def ρ (μ : Measure ℝ) := ∫ x, |x| ^ 3 ∂μ
def r (μ : Measure ℝ) := Real.sqrt (p μ * q μ)
def a (μ : Measure ℝ) := q μ / r μ
def b (μ : Measure ℝ) := p μ / r μ
def B (μ : Measure ℝ) := (1 - 2 * p μ * q μ) / r μ
def excess (μ : Measure ℝ) := ρ μ - B μ

lemma up_nonneg : 0 ≤ up := fun _ => le_max_right _ _
lemma down_nonneg : 0 ≤ down := fun _ => le_max_right _ _

lemma up_sub_down (x : ℝ) : up x - down x = x := by
  rcases le_total 0 x with hx | hx <;>
    simp [up,down,hx]

lemma sq_split (x : ℝ) : up x ^ 2 + down x ^ 2 = x ^ 2 := by
  rcases le_total 0 x with hx | hx <;>
    simp [up,down,hx]

lemma cube_split (x : ℝ) : up x ^ 3 + down x ^ 3 = |x| ^ 3 := by
  rcases le_total 0 x with hx | hx
  · simp [up,down,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]
  · simp [up,down,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx]

lemma up_mul_down (x : ℝ) : up x * down x = 0 := by
  rcases le_total 0 x with hx | hx
  · simp [down,max_eq_right (neg_nonpos.mpr hx)]
  · simp [up,max_eq_right hx]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

namespace Standard

variable (h : Standard μ)
include h

lemma int_sq : Integrable (fun x : ℝ => x ^ 2) μ := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 3) μ := by
    simpa [Real.norm_eq_abs] using h.third
  simpa [Real.norm_eq_abs] using integrable_norm_pow_of_le
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => x) μ)
    (show 2 ≤ 3 by decide) hc

lemma int_id : Integrable (fun x : ℝ => x) μ :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h.int_sq).integrable
    (by norm_num)

lemma int_up : Integrable up μ := h.int_id.pos_part
lemma int_down : Integrable down μ := h.int_id.neg_part

lemma int_up_sq : Integrable (fun x => up x ^ 2) μ := by
  refine h.int_sq.mono' ((measurable_id.sup measurable_const).pow_const 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith [sq_split x, sq_nonneg (down x)]

lemma int_down_sq : Integrable (fun x => down x ^ 2) μ := by
  refine h.int_sq.mono' ((measurable_id.neg.sup measurable_const).pow_const 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith [sq_split x, sq_nonneg (up x)]

lemma mean_down : (∫ x, down x ∂μ) = m μ := by
  have e := h.mean
  conv_lhs at e => arg 2; ext x; rw [← up_sub_down x]
  rw [integral_sub h.int_up h.int_down, sub_eq_zero] at e
  exact e.symm

lemma p_add_q : p μ + q μ = 1 := by
  unfold p q
  rw [add_comm, ← integral_add h.int_up_sq h.int_down_sq]
  simp_rw [sq_split]
  exact h.second

lemma m_pos : 0 < m μ := by
  by_contra! hle
  have he : m μ = 0 := le_antisymm hle (integral_nonneg up_nonneg)
  have hu := (integral_eq_zero_iff_of_nonneg up_nonneg h.int_up).mp he
  have hd := (integral_eq_zero_iff_of_nonneg down_nonneg h.int_down).mp (h.mean_down.trans he)
  have hz : (∫ x, x ^ 2 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu,hd] with x hx hy
    change up x = 0 at hx
    change down x = 0 at hy
    rw [← sq_split, hx, hy]
    simp
  linarith [h.second]

lemma m_sq_le : m μ ^ 2 ≤ p μ * q μ := by
  let f (x : ℝ) := p μ * up x + q μ * down x
  have hi : Integrable f μ := (h.int_up.const_mul _).add (h.int_down.const_mul _)
  have hm : (∫ x, f x ∂μ) = m μ := by
    unfold f
    rw [integral_add (h.int_up.const_mul _) (h.int_down.const_mul _), integral_const_mul,
      integral_const_mul, h.mean_down]
    change p μ * m μ + q μ * m μ = m μ
    rw [← add_mul, h.p_add_q, one_mul]
  have hi₂ : Integrable (fun x => p μ ^ 2 * up x ^ 2 + q μ ^ 2 * down x ^ 2) μ :=
    (h.int_up_sq.const_mul _).add (h.int_down_sq.const_mul _)
  have he : (∫ x, p μ ^ 2 * up x ^ 2 + q μ ^ 2 * down x ^ 2 ∂μ) = p μ * q μ := by
    rw [integral_add (h.int_up_sq.const_mul _) (h.int_down_sq.const_mul _),
      integral_const_mul, integral_const_mul]
    change p μ ^ 2 * q μ + q μ ^ 2 * p μ = _
    linear_combination p μ * q μ * h.p_add_q
  have hh : (∫ x, 2 * m μ * f x ∂μ) ≤
      ∫ x, (p μ ^ 2 * up x ^ 2 + q μ ^ 2 * down x ^ 2) + m μ ^ 2 ∂μ := by
    apply integral_mono (hi.const_mul _) (hi₂.add (integrable_const _))
    intro x
    dsimp [f]
    nlinarith only [sq_nonneg (p μ * up x + q μ * down x - m μ),
      congrArg (fun y => (2 * p μ * q μ) * y) (up_mul_down x)]
  rw [integral_const_mul, hm, integral_add hi₂ (integrable_const _),
    integral_const, probReal_univ, one_smul, he] at hh
  linarith

lemma p_pos : 0 < p μ := by
  have hq : 0 ≤ q μ := integral_nonneg (fun _ => sq_nonneg _)
  exact pos_of_mul_pos_left ((sq_pos_of_pos h.m_pos).trans_le h.m_sq_le) hq

lemma q_pos : 0 < q μ :=
  pos_of_mul_pos_right ((sq_pos_of_pos h.m_pos).trans_le h.m_sq_le) h.p_pos.le

lemma r_pos : 0 < r μ := Real.sqrt_pos.mpr (mul_pos h.p_pos h.q_pos)

lemma m_le_r : m μ ≤ r μ := Real.le_sqrt_of_sq_le h.m_sq_le
lemma r_sq : r μ ^ 2 = p μ * q μ := Real.sq_sqrt (mul_pos h.p_pos h.q_pos).le
lemma a_pos : 0 < a μ := div_pos h.q_pos h.r_pos
lemma b_pos : 0 < b μ := div_pos h.p_pos h.r_pos

lemma pa : p μ * a μ = r μ := by
  unfold a
  rw [← mul_div_assoc, ← h.r_sq, sq, mul_div_cancel_right₀ _ h.r_pos.ne']

lemma qb : q μ * b μ = r μ := by
  unfold b
  rw [← mul_div_assoc, mul_comm, ← h.r_sq, sq, mul_div_cancel_right₀ _ h.r_pos.ne']

lemma pa_sq : p μ * a μ ^ 2 = q μ := by
  rw [sq, ← mul_assoc, h.pa]
  exact mul_div_cancel₀ _ h.r_pos.ne'

lemma qb_sq : q μ * b μ ^ 2 = p μ := by
  rw [sq, ← mul_assoc, h.qb]
  exact mul_div_cancel₀ _ h.r_pos.ne'

lemma third_binary : p μ * a μ ^ 3 + q μ * b μ ^ 3 = B μ := by
  rw [pow_succ, pow_succ (b μ), ← mul_assoc, ← mul_assoc, h.pa_sq, h.qb_sq]
  unfold a b B
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  nlinarith only [congrArg (fun x : ℝ => x ^ 2) h.p_add_q]

end Standard
end Zolotarev.Match
