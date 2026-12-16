module
public import Zolotarev.Book.AffinePair
@[expose] public section

/-! A quantitative reflected-band comparison. The saving is positive
for v < π unless the radius is constant on both rays. -/
noncomputable section
namespace Zolotarev.Book
open Set Real MeasureTheory Match Phase Truncation Direct.Geometry
open Joint (natural natural_pos natural_eq)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}

def lawSlack (h : Standard μ) (hs : natural μ^2 ≤ 81/8) :
    PairSlack (a μ+b μ) (natural μ) := by
  apply pairSlack _ _ hs
  · rw [add_atoms h];exact Joint.period_ge h
  · rw [add_atoms h,natural]; exact le_add_of_nonneg_right h.excess_nonneg

lemma weight_covers (h : Standard μ) (p : PairSlack (a μ+b μ) (natural μ)) (x y : ℝ) :
    (x-y)^2*((|x|+|y|)/natural μ+correction ((|x|+|y|)/natural μ)) ≤
      pairWeight μ (p.C/84) (x,y)/natural μ := by
  have hd := natural_pos h
  have he := pair_cost p (mul_atoms h) x y
  have hh := mul_le_mul_of_nonneg_left he h.r_pos.le
  have ha : r μ*(a μ+b μ) = 1 := by rw [add_atoms h,mul_comm,period_mul h]
  conv at hh =>
    lhs
    rw [mul_comm (natural μ) (a μ+b μ),← mul_assoc,← mul_assoc,← mul_assoc,ha,one_mul]
  rw [le_div_iff₀ hd,mul_add,add_mul,mul_assoc _ (_ / _) (natural μ),
    div_mul_cancel₀ _ hd.ne',pairWeight]
  linarith only [hh]

theorem pair_saving (h : Standard μ) (p : PairSlack (a μ+b μ) (natural μ))
    (hv : v ∈ Icc (π/2) π) :
    sin v^2+2*v^3*fall v/natural μ*(1-p.C/84)*(r μ-Match.m μ) ≤ pairLoss μ v := by
  have hd := natural_pos h
  have hp := middle_mem.1.trans_le hv.1
  have hf := mul_nonneg hp.le (fall_nonneg ⟨hp,hv.2⟩)
  refine le_trans (le_of_eq ?_) (average_line h v (shape v+v*fall v) (v*fall v/natural μ)
    (p.C/84) ?_)
  · rw [sine_shape]
    field_simp
    ring
  intro x y
  have he := corrected_tangent hv (div_nonneg (abs_nonneg _) hd.le)
    (div_le_div_of_nonneg_right (pair_domination x y) hd.le)
  have hc := mul_le_mul_of_nonneg_left (weight_covers h p x y) hf
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hc,mul_le_mul_of_nonneg_left he (sq_nonneg (x-y))]

theorem pair_near (h : Standard μ) (hs : natural μ^2 ≤ 81/8) (hv : v ∈ Icc (π/2) π) :
    sin v^2 ≤ pairLoss μ v := by
  let p := lawSlack h hs
  have hp := middle_mem.1.trans_le hv.1
  have hf := fall_nonneg (v:=v) ⟨hp,hv.2⟩
  have hh : 0 ≤ 1-p.C/84 := by linarith only [p.margin]
  have hm := sub_nonneg.mpr h.m_le_r
  have hd := natural_pos h
  exact le_trans (le_add_of_nonneg_right (by positivity)) (pair_saving h p hv)

end Zolotarev.Book
